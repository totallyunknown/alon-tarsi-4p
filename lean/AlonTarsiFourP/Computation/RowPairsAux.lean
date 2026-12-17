/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsZeroRow

/-!
# Lemma 7.3: auxiliary facts on `W̄`
-/

namespace AlonTarsiFourP

open Finset Matrix
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

lemma rsum_eq_zero_iff (x : Fin 4 → ZMod p) : rsum x = 0 ↔ x = 0 := by
  rw [rsum, Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext j; exact (ZMod.val_eq_zero _).mp (h j (Finset.mem_univ _))
  · rintro rfl j _; simp

lemma rsum_wbar (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (a : Fin 4) : ∑ b, wbar W a b = rsum (W a) := rfl

lemma p_dvd_rsum (x : Fin 4 → ZMod p) (hx : ∑ j, x j = 0) : p ∣ rsum x := by
  rw [← ZMod.natCast_eq_zero_iff, rsum, Nat.cast_sum]
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  exact hx

lemma p_dvd_csum (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hc : ∀ b, ∑ a, W a b = 0) (b : Fin 4) :
    p ∣ ∑ a, wbar W a b := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [wbar, Matrix.of_apply, ZMod.natCast_val, ZMod.cast_id', id]
  exact hc b

lemma adm_cases {x : Fin 4 → ZMod p} (h : adm x) : x = 0 ∨ (x ≠ 0 ∧ rsum x = p) := by
  rcases h with h | h
  · exact Or.inl h
  · by_cases h0 : x = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h⟩

lemma prod_rW (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (h : ∀ a, adm (W a)) :
    rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3) = ((tableFactorial (wbar W) : ℕ) : ZMod p)⁻¹ := by
  have e : ∀ a, rW (W a) = (∏ j, (((W a j).val)! : ZMod p))⁻¹ := fun a => by simp [rW, h a]
  rw [e, e, e, e, ← mul_inv, ← mul_inv, ← mul_inv]
  congr 1
  rw [tableFactorial, Nat.cast_prod]
  conv_rhs => rw [Fin.prod_univ_four]
  simp only [wbar, Matrix.of_apply, Nat.cast_prod]

lemma tableFactorial_zero_rowcol (W : Matrix (Fin 4) (Fin 4) (ZMod p)) {i j : Fin 4} (hi : W i = 0)
    (hj : ∀ a, W a j = 0) : tableFactorial (wbar W) = tableFactorial ((wbar W).submatrix i.succAbove j.succAbove) := by
  rw [tableFactorial, tableFactorial, Fin.prod_univ_succAbove _ i]
  have h1 : ∏ b, (wbar W i b)! = 1 := Finset.prod_eq_one fun b _ => by simp [wbar, hi]
  rw [h1, one_mul]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succAbove _ j]
  simp [wbar, hj]

lemma cof33_eq_det3 (W : Matrix (Fin 4) (Fin 4) (ZMod p)) : cof W 3 3 = det3c (W 0) (W 1) (W 2) := by
  rw [cof, ← det4_e3]
  congr 1
  refine Matrix.ext fun r t => ?_
  fin_cases r <;> simp [mat4]

lemma det3_zero_of_zero_col {K : Type*} [Field K] {x y z : Fin 4 → K} (hx : ∑ t, x t = 0) (hy : ∑ t, y t = 0)
    (hz : ∑ t, z t = 0) {j : Fin 4} (hxj : x j = 0) (hyj : y j = 0) (hzj : z j = 0) : det3c x y z = 0 := by
  rw [det3_restrict hx hy hz j hxj hzj, det_zero_of_rowSum, mul_zero]
  intro r
  have key : ∀ u : Fin 4 → K, ∑ t, u t = 0 → u j = 0 → ∑ c, restr j u c = 0 := by
    intro u hu huj
    have := Fin.sum_univ_succAbove (fun c => u c) j
    rw [hu, huj, zero_add] at this
    exact this.symm
  fin_cases r
  · simpa using key x hx hxj
  · simpa using key y hy hyj
  · simpa using key z hz hzj

lemma cof_zero_of_zero_col {K : Type*} [Field K] (N : Matrix (Fin 3) (Fin 3) K) (hr : ∀ r, ∑ c, N r c = 0)
    (hc : ∀ c, ∑ r, N r c = 0) {z : Fin 3} (hz : ∀ r, N r z = 0) : cof N 0 0 = 0 := by
  obtain ⟨z', hz'⟩ : ∃ z' : Fin 3, z' ≠ z := ⟨z + 1, by simp⟩
  rw [cof_eq N hr hc 0 0 0 z', cof]
  refine det_eq_zero_of_column_eq_zero z fun r => ?_
  by_cases h : r = 0
  · subst h; simp [Pi.single_apply, Ne.symm hz']
  · rw [updateRow_ne h, hz]

lemma csum_total (W : Matrix (Fin 4) (Fin 4) (ZMod p)) :
    ∑ b, ∑ a, wbar W a b = ∑ a, rsum (W a) := by
  rw [Finset.sum_comm]; rfl

end AlonTarsiFourP
