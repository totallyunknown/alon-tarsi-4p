/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.LowerBlockA

/-!
# Lemma 4.1 (b), without denominators

Split the generic `N × N` matrix (rows and columns indexed by `U ⊕ Fin k`) into the upper rows `X = [B | C_0]` and
the lower rows `Y`. With `L̃ = (-adj(B) C_0 ; det(B) I)`,
`det(Y L̃) = det(B)^(k-1) det(X ; Y)` (`det_YL_eq`),
so `[Y^J] det(X;Y)^N` times `det(B)^(N(k-1))` is `U(a(L̃))` (`coeff_lower_eq`). This is Lemma 4.1 (b) multiplied by
the power of `det B` that clears the denominators of `L = L̃/det(B)` on the upper rows.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}

/-- The column index type `U ⊕ Fin k`. -/
abbrev Idx (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) := U ⊕ Fin k

/-- The ring of the upper variables `x_(i c)`, `i ∈ U`. -/
abbrev Rup (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) := MvPolynomial (U × Idx U k) ℤ

/-- The ring of the lower variables `y_(i c)` over the upper ring. -/
abbrev Slow (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) := MvPolynomial (Fin k × Idx U k) (Rup U k)

/-- The generic matrix `(X ; Y)`. -/
noncomputable def Zmat (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (Idx U k) (Idx U k) (Slow U k) :=
  fun r c => Sum.elim (fun i => C (X (i, c))) (fun i => X (i, c)) r

/-- The block `B` of the upper rows. -/
noncomputable def Bmat (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (U) (U) (Rup U k) := fun i j => X (i, Sum.inl j)

/-- The block `C_0` of the upper rows. -/
noncomputable def C0mat (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (U) (Fin k) (Rup U k) := fun i j => X (i, Sum.inr j)

/-- `L̃ = (-adj(B) C_0 ; det(B) I)`. -/
noncomputable def Ltil (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Idx U k → Fin k → Rup U k :=
  fun c j => Sum.elim (fun i => -(adjugate (Bmat U k) * C0mat U k) i j)
    (fun i => if i = j then (Bmat U k).det else 0) c

/-- The block `Y_1` of the lower rows. -/
noncomputable def Y1mat (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (Fin k) (U) (Slow U k) := Matrix.of fun i j => X (i, Sum.inl j)

/-- The block `Y_2` of the lower rows. -/
noncomputable def Y2mat (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (Fin k) (Fin k) (Slow U k) := Matrix.of fun i j => X (i, Sum.inr j)

lemma Zmat_eq : Zmat U k = fromBlocks ((Bmat U k).map C) ((C0mat U k).map C) (Y1mat U k) (Y2mat U k) := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> rfl

lemma YL_Ltil : YL (Ltil U k) = Y1mat U k * (-(adjugate (Bmat U k) * C0mat U k)).map C +
    (C ((Bmat U k).det) : Slow U k) • Y2mat U k := by
  refine Matrix.ext fun i j => ?_
  simp only [YL, of_apply, Fintype.sum_sum_type, Ltil, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
    Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Y1mat, Y2mat]
  rw [Finset.sum_eq_single (s := univ) (f := fun a₂ : Fin k => C (if a₂ = j then (Bmat U k).det else 0) *
    (X (i, Sum.inr a₂) : Slow U k)) j (fun b _ hb => by rw [if_neg hb, C_0, zero_mul]) (by simp), if_pos rfl]
  rw [add_left_inj]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  change _ = X (i, Sum.inl c) * C (-((Bmat U k).adjugate * C0mat U k) c j)
  rfl

lemma det_Bmat_ne_zero : (Bmat U k).det ≠ 0 := by
  classical
  intro h
  have := congrArg (eval fun v : U × Idx U k => Sum.elim (fun j => if v.1 = j then (1 : ℤ) else 0)
    (fun _ => 0) v.2) h
  rw [RingHom.map_det, map_zero] at this
  have hone : (eval fun v : U × Idx U k => Sum.elim (fun j => if v.1 = j then (1 : ℤ) else 0)
      (fun _ => 0) v.2).mapMatrix (Bmat U k) = 1 := by
    ext i j
    simp [Bmat, Matrix.one_apply]
  rw [hone, det_one] at this
  exact one_ne_zero this

/-- **Lemma 4.1 (b), polynomial form.** `det(Y L̃) = det(B)^(k-1) det(X ; Y)`. -/
theorem det_YL_eq (ha : 1 ≤ Fintype.card U) (hk : 1 ≤ k) :
    (YL (Ltil U k)).det = C ((Bmat U k).det) ^ (k - 1) * (Zmat U k).det := by
  classical
  set B := Bmat U k
  set C0 := C0mat U k
  set cB : Slow U k := C B.det
  set W : Matrix (Idx U k) (Idx U k) (Slow U k) :=
    fromBlocks ((adjugate B).map C) ((-(adjugate B * C0)).map C) 0 (cB • (1 : Matrix (Fin k) (Fin k) (Slow U k)))
  have hBadj : B.map C * (adjugate B).map C = cB • (1 : Matrix (U) (U) (Slow U k)) := by
    rw [← Matrix.map_mul, mul_adjugate]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, cB]
    split_ifs <;> simp
  have hZW : Zmat U k * W = fromBlocks (cB • (1 : Matrix (U) (U) (Slow U k))) 0
      (Y1mat U k * (adjugate B).map C) (YL (Ltil U k)) := by
    rw [Zmat_eq, fromBlocks_multiply, YL_Ltil]
    congr 1
    · rw [Matrix.mul_zero, add_zero, hBadj]
    · rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.map_mul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, map_neg, map_mul, cB, B, C0]
      rw [Matrix.zero_apply]
      ring
    · rw [Matrix.mul_zero, add_zero]; rfl
    · rw [Matrix.mul_smul, Matrix.mul_one]; rfl
  have h1 := congrArg Matrix.det hZW
  have hW : W.det = C (B.det ^ (Fintype.card U - 1)) * cB ^ k := by
    simp only [W]
    rw [det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, Fintype.card_fin]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_adjugate]
  rw [det_mul, det_fromBlocks_zero₁₂, hW, det_smul, det_one, mul_one] at h1
  have hcB : cB ≠ 0 := by
    simp only [cB, Ne, C_eq_zero]; exact det_Bmat_ne_zero
  have hsplit : (C (B.det ^ (Fintype.card U - 1)) : Slow U k) * cB ^ k = cB ^ Fintype.card U * cB ^ (k - 1) := by
    rw [map_pow, ← pow_add, ← pow_add]; congr 1; omega
  rw [hsplit, ← mul_assoc, mul_comm (Zmat U k).det, mul_assoc] at h1
  rw [mul_comm]
  exact (mul_left_cancel₀ (pow_ne_zero _ hcB) h1).symm

end AlonTarsiFourP
