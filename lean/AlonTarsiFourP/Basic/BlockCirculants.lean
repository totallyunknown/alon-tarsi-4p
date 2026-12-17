/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.PhiBlockRow
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Circulants and block circulants over the group algebra

* `circR x`: the circulant `C(x)_ij = x_(j-i)` of a seed `x` in the group algebra `R[ℤ/p]`; a ring homomorphism.
* `blockM b`: the block circulant matrix `(C(b_uv))_(u,v)` of a matrix `b` over the group algebra.
* `det_blockM`: `det (C(b_uv)) = det C(det_A b)` (Silvester's theorem `Matrix.det_det`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section Circ

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]

/-- The group algebra `R[ℤ/p]`, with `ℤ/p = Fin p`. -/
abbrev SA (R : Type*) [CommRing R] (p : ℕ) := AddMonoidAlgebra R (Fin p)

/-- The circulant `C(x)_ij = x_(j-i)`. -/
noncomputable def circR : SA R p →+* Matrix (Fin p) (Fin p) R where
  toFun x := Matrix.of fun i j => x.coeff (j - i)
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Matrix.one_apply,
      Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h (sub_eq_zero.1 h'.symm).symm), if_neg h]
  map_mul' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    refine (Fintype.sum_equiv (Equiv.subRight i) _ _ (fun l => ?_)).symm
    simp only [Equiv.subRight_apply]
    congr 2; abel
  map_zero' := by ext i j; simp
  map_add' x y := by ext i j; simp

lemma circR_apply (x : SA R p) (i j : Fin p) : circR x i j = x.coeff (j - i) := rfl

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- The block circulant `(C(b_uv))_(u,v)`. -/
noncomputable def blockM (b : Matrix κ κ' (SA R p)) : Matrix (κ × Fin p) (κ' × Fin p) R :=
  Matrix.comp κ κ' (Fin p) (Fin p) R (b.map circR)

lemma blockM_apply (b : Matrix κ κ' (SA R p)) (u : κ) (i : Fin p) (v : κ') (j : Fin p) :
    blockM b (u, i) (v, j) = (b u v).coeff (j - i) := rfl

lemma blockM_mul {κ'' : Type*} [Fintype κ''] [DecidableEq κ''] (b : Matrix κ κ' (SA R p)) (b' : Matrix κ' κ'' (SA R p)) :
    blockM (b * b') = blockM b * blockM b' := by
  ext ⟨u, i⟩ ⟨w, k⟩
  rw [blockM_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [← circR_apply, map_mul, Matrix.mul_apply]
  rfl

lemma blockM_add (b b' : Matrix κ κ' (SA R p)) : blockM (b + b') = blockM b + blockM b' := by
  ext ⟨u, i⟩ ⟨v, j⟩; simp [blockM_apply]

lemma blockM_neg (b : Matrix κ κ' (SA R p)) : blockM (-b) = -blockM b := by
  ext ⟨u, i⟩ ⟨v, j⟩; simp [blockM_apply]

lemma blockM_zero : blockM (0 : Matrix κ κ' (SA R p)) = 0 := by
  ext ⟨u, i⟩ ⟨v, j⟩; simp [blockM_apply]

/-- **Silvester**: `det (C(b_uv)) = det C(det_A b)`. -/
lemma det_blockM (b : Matrix κ κ (SA R p)) : (blockM b).det = (circR b.det).det :=
  (Matrix.det_det b circR).symm

end Circ

section Schur

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R]
variable {κ' : Type*} [Fintype κ'] [DecidableEq κ']

lemma det_smul_one_SA (Δ : SA R p) : (Δ • (1 : Matrix κ' κ' (SA R p))).det = Δ ^ Fintype.card κ' := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

/-- **The Schur complement for an upper part of block circulants**: if `B = (C(b_uv))`, `C₀ = (C(c_u))` and
`Δ = det_A b` with `det C(Δ) ≠ 0`, then `det (B C₀; Y₁ Y₂) = det(Y₁ (C(-(adj b · c)_u)) + Y₂ C(Δ))`. -/
theorem det_schur_block (b : Matrix κ' κ' (SA R p)) (c : Matrix κ' Unit (SA R p))
    (Y₁ : Matrix (Unit × Fin p) (κ' × Fin p) R) (Y₂ : Matrix (Unit × Fin p) (Unit × Fin p) R)
    (hd : (circR b.det).det ≠ 0) :
    (Matrix.fromBlocks (blockM b) (blockM c) Y₁ Y₂).det =
      (Y₁ * blockM (-(b.adjugate * c)) + Y₂ * blockM (Matrix.of fun _ _ : Unit => b.det)).det := by
  classical
  set Δ := b.det with hΔ
  set lam : Matrix Unit Unit (SA R p) := Matrix.of fun _ _ => Δ with hlam
  set Q := Matrix.fromBlocks (blockM b.adjugate) (blockM (-(b.adjugate * c))) 0 (blockM lam) with hQ
  have hc : c * lam = Δ • c := by
    ext u v
    simp [Matrix.mul_apply, hlam, mul_comm]
  have hZQ : Matrix.fromBlocks (blockM b) (blockM c) Y₁ Y₂ * Q =
      Matrix.fromBlocks (blockM (Δ • (1 : Matrix κ' κ' (SA R p)))) 0 (Y₁ * blockM b.adjugate)
        (Y₁ * blockM (-(b.adjugate * c)) + Y₂ * blockM lam) := by
    rw [hQ, Matrix.fromBlocks_multiply]
    congr 1
    · rw [← blockM_mul, Matrix.mul_adjugate, Matrix.mul_zero, add_zero]
    · rw [← blockM_mul, ← blockM_mul, ← blockM_add, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate, hc,
        Matrix.smul_mul, Matrix.one_mul, neg_add_cancel, blockM_zero]
    · rw [Matrix.mul_zero, add_zero]
  have hdet := congrArg Matrix.det hZQ
  rw [Matrix.det_mul, hQ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, det_blockM, det_blockM,
    det_blockM, det_smul_one_SA, Matrix.det_adjugate, map_pow, map_pow, Matrix.det_pow, Matrix.det_pow] at hdet
  have hlamdet : lam.det = Δ := by rw [hlam, Matrix.det_unique]; rfl
  rw [hlamdet] at hdet
  set d := (circR Δ).det
  by_cases hk : Fintype.card κ' = 0
  · have : IsEmpty κ' := Fintype.card_eq_zero_iff.1 hk
    have hΔ1 : Δ = 1 := by rw [hΔ, Matrix.det_isEmpty]
    have hd1 : d = 1 := by simp [d, hΔ1, map_one]
    rw [hk, hd1] at hdet
    simpa using hdet
  · have h1 : d ^ (Fintype.card κ' - 1) * d = d ^ Fintype.card κ' := by
      rw [← pow_succ]; congr 1; omega
    rw [h1, mul_comm] at hdet
    exact mul_left_cancel₀ (pow_ne_zero _ hd) hdet

end Schur

end AlonTarsiFourP
