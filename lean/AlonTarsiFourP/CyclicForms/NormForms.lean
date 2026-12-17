/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.LongCycles

/-!
# The norm forms `Ψ_j` (Prop. 3.10)

* `ST p R`: the twisted cyclic shift of `ℤ/p` over `R[T]`, with the entry `T` at the step from `p - 1` to `0`; its
  powers (`ST_pow`) and `ST^p = T` (`ST_pow_p`).
* `Mrep p R = aeval (ST p R) : R[u] → Mat_p(R[T])`, the regular representation of `R[T][u]/(u^p - T)`; on a seed
  `∑_k x_k u^k`, `k ≤ d < p`, it is the twisted cyclic matrix with row independent seeds (`Mrep_seedPoly`).
* `Psi d j = [T^j] det Mrep(∑_k x_k u^k) ∈ ℤ[x_0, …, x_d]`, the norm forms: `∏_ω f_x(ω t) = ∑_j Ψ_j(x) t^(pj)`.
* `Psi_modp`: `Ψ_j ≡ x_j^p (mod p)` (the norm of `f` is `f^p` in characteristic `p`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section ST

variable (p) (R : Type*) [CommRing R]

/-- The twisted cyclic shift. -/
noncomputable def ST : Matrix (Fin p) (Fin p) (Polynomial R) := fun a b =>
  if b = a + 1 then Polynomial.X ^ lastI a else 0

variable {p R}

/-- The winding of `k` steps from `a`. -/
def wrapP (a : Fin p) (k : ℕ) : ℕ := if p ≤ a.val + k then 1 else 0

lemma one_mod_p : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt

lemma wrapP_succ (a : Fin p) (k : ℕ) (hk : k + 1 < p) :
    wrapP a k + lastI (a + ⟨k, by omega⟩) = wrapP a (k + 1) := by
  have ha := a.isLt
  have hv : (a + (⟨k, by omega⟩ : Fin p)).val = (a.val + k) % p := Fin.val_add _ _
  simp only [wrapP, lastI, hv]
  by_cases hak : a.val + k < p
  · have hm : (a.val + k) % p = a.val + k := Nat.mod_eq_of_lt hak
    simp only [hm]; split_ifs <;> omega
  · have hm : (a.val + k) % p = a.val + k - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hm]; split_ifs <;> omega

lemma ST_pow (k : ℕ) (hk : k < p) (a b : Fin p) :
    (ST p R ^ k) a b = if b = a + ⟨k, hk⟩ then Polynomial.X ^ wrapP a k else 0 := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have : a + (⟨0, hk⟩ : Fin p) = a := by rw [show (⟨0, hk⟩ : Fin p) = 0 from rfl, add_zero]
    rw [this]
    simp only [wrapP, add_zero, show ¬ p ≤ a.val from not_le.2 a.isLt, if_false, pow_zero, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single (a + ⟨k, by omega⟩)]
    · rw [ih (by omega), if_pos rfl, ST]
      have e1 : a + (⟨k, by omega⟩ : Fin p) + 1 = a + ⟨k + 1, hk⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext
        rw [Fin.val_add, Fin.val_one', one_mod_p]; exact Nat.mod_eq_of_lt hk
      rw [e1]
      split_ifs with h
      · rw [← pow_add, wrapP_succ a k hk]
      · rw [mul_zero]
    · intro c hc
      rw [ih (by omega), if_neg hc, zero_mul]

/-- `ST^p = T`. -/
lemma ST_pow_p : ST p R ^ p = Matrix.diagonal fun _ => Polynomial.X := by
  have hp1 := hp.out.one_lt
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  refine Matrix.ext fun a b => ?_
  rw [show ST p R ^ p = ST p R ^ k * ST p R by rw [← pow_succ, ← hk], Matrix.mul_apply,
    Fintype.sum_eq_single (a + ⟨k, by omega⟩), ST_pow k (by omega), if_pos rfl, ST, Matrix.diagonal_apply]
  · have ha := a.isLt
    have hv : (a + (⟨k, by omega⟩ : Fin p)).val = (a.val + k) % p := Fin.val_add _ _
    have hm : (a.val + k) % p = if a.val = 0 then k else a.val - 1 := by
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have e1 : a + (⟨k, by omega⟩ : Fin p) + 1 = a := by
      apply Fin.ext
      rw [Fin.val_add, hv, Fin.val_one', one_mod_p, hm]
      split_ifs with h0
      · rw [show k + 1 = p by omega, Nat.mod_self, h0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e1]
    split_ifs with h1 h2 h2
    · have he : wrapP a k + lastI (a + ⟨k, by omega⟩) = 1 := by
        simp only [wrapP, lastI, hv, hm]; split_ifs <;> omega
      rw [← pow_add, he, pow_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  · intro c hc
    rw [ST_pow k (by omega), if_neg hc, zero_mul]

variable (p R)

/-- The regular representation `R[u] → Mat_p(R[T])`, `u ↦ ST`. -/
noncomputable def Mrep : Polynomial R →ₐ[R] Matrix (Fin p) (Fin p) (Polynomial R) := Polynomial.aeval (ST p R)

variable {p R}

/-- The seed polynomial `∑_k x_k u^k`. -/
noncomputable def seedPoly {d : ℕ} (x : Fin (d + 1) → R) : Polynomial R :=
  ∑ k, Polynomial.C (x k) * Polynomial.X ^ k.val

lemma Mrep_C_mul_X_pow (r : R) (k : ℕ) (a b : Fin p) :
    Mrep p R (Polynomial.C r * Polynomial.X ^ k) a b = Polynomial.C r * (ST p R ^ k) a b := by
  rw [Mrep, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_mul]
  rfl

/-- **`Mrep` of a seed** is the twisted cyclic matrix with row independent seeds. -/
lemma Mrep_seedPoly {d : ℕ} (hd : d < p) (x : Fin (d + 1) → R) :
    Mrep p R (seedPoly x) =
      (Zt p d).map (Polynomial.mapRingHom (aeval fun v : Fin p × Fin (d + 1) => x v.2).toRingHom) := by
  refine Matrix.ext fun a b => ?_
  rw [seedPoly, map_sum, Matrix.sum_apply, Matrix.map_apply, Zt, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Mrep_C_mul_X_pow, ST_pow k.val (by omega)]
  have hs : (stp (n := p) k) = ⟨k.val, by omega⟩ := Fin.ext (val_stp hd k)
  rw [hs]
  by_cases h : b = a + ⟨k.val, by omega⟩
  · rw [if_pos h, if_pos h, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  · rw [if_neg h, if_neg h, mul_zero, map_zero]

end ST

/-- **The norm forms** `Ψ_j = [T^j] det Mrep(∑_k x_k u^k)`. -/
noncomputable def Psi (p d : ℕ) [Fact p.Prime] (j : ℕ) : MvPolynomial (Fin (d + 1)) ℤ :=
  rename Prod.snd (((Zt p d).det).coeff j)

lemma det_Mrep_seedPoly {R : Type*} [CommRing R] {d : ℕ} (hd : d < p) (x : Fin (d + 1) → R) (j : ℕ) :
    ((Mrep p R (seedPoly x)).det).coeff j = eval₂Hom (Int.castRingHom R) x (Psi p d j) := by
  rw [Mrep_seedPoly hd, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, Psi, coe_eval₂Hom, eval₂_rename, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def,
    algebraMap_int_eq]
  rfl

end AlonTarsiFourP
