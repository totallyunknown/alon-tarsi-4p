/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsDeterminant

/-!
# Lemma 7.3: one zero row and one zero column

Let `W` have zero row and column sums, a zero row `i` and a zero column `j`, and let `v` have coordinate sum zero
with `v_j = -1`. With `N = W` without row `i` and column `j` and `s = W_0 + W_1`, the determinant of the first three
coordinates of `(s, a, b)` in Lemma 7.3 is `(-1)^(i+j) C(N)` (`det3_zero_row`).
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {K : Type*} [Field K]

lemma det_swap01 (a b c : Fin 3 → K) : (Matrix.of ![a, b, c]).det = -(Matrix.of ![b, a, c]).det := by
  rw [det_fin_three, det_fin_three]; simp; ring

lemma pow_three_add (j : ℕ) : ((-1 : K) ^ (3 + j)) = -(-1) ^ j := by
  rw [pow_add]; norm_num

section ZeroRow

variable (W : Matrix (Fin 4) (Fin 4) K) (hr : ∀ a, ∑ c, W a c = 0) (hc : ∀ c, ∑ a, W a c = 0)
  {i j : Fin 4} (hi : W i = 0) (hj : ∀ a, W a j = 0) {v : Fin 4 → K} (hv : ∑ t, v t = 0) (hvj : v j = -1)

include hr hc hi hj hv hvj

lemma zero_row_data :
    (W.submatrix i.succAbove j.succAbove = Matrix.of ![restr j (W (i.succAbove 0)), restr j (W (i.succAbove 1)),
      restr j (W (i.succAbove 2))]) ∧
    (∀ k : Fin 3, ∑ c, restr j (W (i.succAbove k)) c = 0) ∧
    (restr j (W (i.succAbove 0)) + restr j (W (i.succAbove 1)) + restr j (W (i.succAbove 2)) = 0) ∧
    ∑ c, restr j v c = 1 := by
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · refine Matrix.ext fun r t => ?_
    fin_cases r <;> rfl
  · have := Fin.sum_univ_succAbove (fun c => W (i.succAbove k) c) j
    rw [hr, hj, zero_add] at this
    exact this.symm
  · funext c
    have := Fin.sum_univ_succAbove (fun a => W a (j.succAbove c)) i
    rw [hc, hi, Pi.zero_apply, zero_add, Fin.sum_univ_three] at this
    simp only [restr, Pi.add_apply, Pi.zero_apply]
    exact this.symm
  · have := Fin.sum_univ_succAbove (fun c => v c) j
    rw [hv, hvj] at this
    simp only [restr]
    linear_combination -this

lemma det3_zero_row0 (h0 : i = 0) : det3c (W 1) v (W 2) = (-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0 := by
  subst h0
  obtain ⟨hN, hs, hsum, hu⟩ := zero_row_data W hr hc hi hj hv hvj
  have hc3 := (cof3_u _ _ _ _ (hs 0) (hs 1) (hs 2) hsum hu).1
  rw [hN, ← hc3]
  rw [det3_restrict (hr 1) hv (hr 2) j (hj 1) (hj 2), det_swap01]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [pow_three_add]; simp <;> ring

lemma det3_zero_row1 (h1 : i = 1) :
    det3c (W 0) (W 0 - v) (W 2) = (-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0 := by
  subst h1
  obtain ⟨hN, hs, hsum, hu⟩ := zero_row_data W hr hc hi hj hv hvj
  have hc3 := (cof3_u _ _ _ _ (hs 0) (hs 1) (hs 2) hsum hu).1
  rw [hN, ← hc3]
  have hlin : det3c (W 0) (W 0 - v) (W 2) = -det3c (W 0) v (W 2) := by
    rw [det3_expand, det3_expand]; simp; ring
  rw [hlin, det3_restrict (hr 0) hv (hr 2) j (hj 0) (hj 2), det_swap01]
  have e0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  rw [e0, e1, pow_three_add]; simp; ring

lemma det3_zero_row2 (h2 : i = 2) :
    det3c (W 0 + W 1) (W 0) v = (-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0 := by
  subst h2
  obtain ⟨hN, hs, hsum, hu⟩ := zero_row_data W hr hc hi hj hv hvj
  have hc3 := (cof3_u _ _ _ _ (hs 0) (hs 1) (hs 2) hsum hu).2
  rw [hN, ← hc3]
  have h01 : W 0 + W 1 = -W 3 := by
    funext c
    have := hc c
    rw [Fin.sum_univ_four, show W 2 c = 0 by rw [hi]; rfl] at this
    simp only [Pi.add_apply, Pi.neg_apply]
    linear_combination this
  have hlin : det3c (W 0 + W 1) (W 0) v = det3c (W 3) v (W 0) := by
    rw [h01, det3_expand, det3_expand]; simp; ring
  rw [hlin, det3_restrict (hr 3) hv (hr 0) j (hj 3) (hj 0), det_swap01]
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [e0, e2, pow_three_add, show ((2 : Fin 4) : ℕ) = 2 from rfl, pow_add]
  norm_num

lemma det3_zero_row3 (h3 : i = 3) :
    det3c (W 0 + W 1) (W 0) (W 2 - v) = (-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0 := by
  subst h3
  obtain ⟨hN, hs, hsum, hu⟩ := zero_row_data W hr hc hi hj hv hvj
  have hc3 := (cof3_u _ _ _ _ (hs 0) (hs 1) (hs 2) hsum hu).2
  rw [hN, ← hc3]
  have h01 : W 0 + W 1 = -W 2 := by
    funext c
    have := hc c
    rw [Fin.sum_univ_four, show W 3 c = 0 by rw [hi]; rfl] at this
    simp only [Pi.add_apply, Pi.neg_apply]
    linear_combination this
  have hlin : det3c (W 0 + W 1) (W 0) (W 2 - v) = -det3c (W 2) v (W 0) := by
    rw [h01, det3_expand, det3_expand]; simp; ring
  rw [hlin, det3_restrict (hr 2) hv (hr 0) j (hj 2) (hj 0), det_swap01]
  have e0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have e2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [e0, e2]
  have : ((-1 : K) ^ ((3 : ℕ) + (j : ℕ))) = (-1) ^ (((3 : Fin 4) : ℕ) + j) := rfl
  rw [← this]; simp

end ZeroRow

end AlonTarsiFourP
