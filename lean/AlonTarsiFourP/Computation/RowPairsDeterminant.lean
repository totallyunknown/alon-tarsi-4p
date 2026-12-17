/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsDefs

/-!
# Lemma 7.3: the determinant of the first three coordinates

For vectors with coordinate sum zero:

* `det3_eq_det4`: `det3c(a, b, c) = det(a; b; c; e_j)` for every `j`.
* `det3_restrict`: if `a_j = c_j = 0`, then `det3c(a, b, c) = (-1)^(3+j) det(a'; b'; c')` for the restrictions to the
  coordinates other than `j`.
* `cof3_u`: for a `3 × 3` matrix `N` with zero row and column sums and `u` with coordinate sum `1`,
  `det(u; n_0; n_1) = det(u; n_2; n_0) = C(N)`, the common cofactor.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {K : Type*} [Field K]

lemma det_zero_of_rowSum {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (h : ∀ r, ∑ c, M r c = 0) :
    M.det = 0 := by
  refine (exists_mulVec_eq_zero_iff).mp ⟨fun _ => 1, fun h' => one_ne_zero (congrFun h' 0), ?_⟩
  funext r; simp [mulVec, dotProduct, h r]

/-- The matrix with rows `a, b, c, d`. -/
def mat4 (a b c d : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K := Matrix.of ![a, b, c, d]

lemma det4_e3 (a b c : Fin 4 → K) : (mat4 a b c (Pi.single 3 1)).det = det3c a b c := by
  rw [mat4, det_succ_row _ 3, Fin.sum_univ_four]
  simp
  rw [det3c, det_fin_three, det_fin_three]
  simp [Fin.succAbove]
  ring

lemma det3_eq_det4 {a b c : Fin 4 → K} (ha : ∑ t, a t = 0) (hb : ∑ t, b t = 0) (hc : ∑ t, c t = 0) (j : Fin 4) :
    det3c a b c = (mat4 a b c (Pi.single j 1)).det := by
  rw [← det4_e3, ← sub_eq_zero]
  have e : (mat4 a b c (Pi.single j 1)).det - (mat4 a b c (Pi.single 3 1)).det =
      (mat4 a b c (Pi.single j 1 - Pi.single 3 1)).det := by
    have h1 : mat4 a b c (Pi.single j 1 - Pi.single 3 1) =
        (mat4 a b c (Pi.single j 1)).updateRow 3 (Pi.single j 1 + (-1 : K) • Pi.single 3 1) := by
      ext r t; fin_cases r <;> simp [mat4, sub_eq_add_neg]
    have h2 : mat4 a b c (Pi.single 3 1) = (mat4 a b c (Pi.single j 1)).updateRow 3 (Pi.single 3 1) := by
      ext r t; fin_cases r <;> simp [mat4]
    have h3 : mat4 a b c (Pi.single j 1) = (mat4 a b c (Pi.single j 1)).updateRow 3 (Pi.single j 1) := by
      ext r t; fin_cases r <;> simp [mat4]
    rw [h1, det_updateRow_add, det_updateRow_smul, ← h2, ← h3]; ring
  rw [show (mat4 a b c (Pi.single 3 1)).det - (mat4 a b c (Pi.single j 1)).det =
    -((mat4 a b c (Pi.single j 1)).det - (mat4 a b c (Pi.single 3 1)).det) by ring, e, neg_eq_zero]
  refine det_zero_of_rowSum _ fun r => ?_
  fin_cases r
  · simpa [mat4] using ha
  · simpa [mat4] using hb
  · simpa [mat4] using hc
  · simp [mat4, Finset.sum_sub_distrib]

/-- The restriction to the coordinates other than `j`. -/
def restr (j : Fin 4) (u : Fin 4 → K) : Fin 3 → K := fun c => u (j.succAbove c)

lemma det3_restrict {a b c : Fin 4 → K} (ha : ∑ t, a t = 0) (hb : ∑ t, b t = 0) (hc : ∑ t, c t = 0) (j : Fin 4)
    (haj : a j = 0) (hcj : c j = 0) :
    det3c a b c = (-1) ^ ((3 : ℕ) + j) * (Matrix.of ![restr j a, restr j b, restr j c]).det := by
  rw [det3_eq_det4 ha hb hc j]
  have hrow : (mat4 a b c (Pi.single j 1)).det =
      (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)).det := by
    have : mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1) =
        (mat4 a b c (Pi.single j 1)).updateRow 1 ((mat4 a b c (Pi.single j 1)) 1 +
          (-(b j)) • (mat4 a b c (Pi.single j 1)) 3) := by
      ext r t; fin_cases r <;> simp [mat4]
    rw [this, det_updateRow_add_smul_self _ (by decide : (1 : Fin 4) ≠ 3)]
  have hsub : (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)).submatrix (Fin.succAbove 3) j.succAbove =
      Matrix.of ![restr j a, restr j b, restr j c] := by
    refine Matrix.ext fun r t => ?_
    fin_cases r
    · rfl
    · simp [mat4, restr, Pi.single_apply, Fin.succAbove_ne j t]
      rfl
    · rfl
  rw [hrow, det_succ_column _ j, Fin.sum_univ_four]
  have e0 : (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)) 0 j = 0 := haj
  have e1 : (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)) 1 j = 0 := by simp [mat4]
  have e2 : (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)) 2 j = 0 := hcj
  have e3 : (mat4 a (b + (-(b j)) • Pi.single j 1) c (Pi.single j 1)) 3 j = 1 := by simp [mat4]
  rw [e0, e1, e2, e3, hsub]
  simp

lemma cof3_u (n0 n1 n2 u : Fin 3 → K) (h0 : ∑ c, n0 c = 0) (h1 : ∑ c, n1 c = 0) (h2 : ∑ c, n2 c = 0)
    (hs : n0 + n1 + n2 = 0) (hu : ∑ c, u c = 1) :
    (Matrix.of ![u, n0, n1]).det = cof (Matrix.of ![n0, n1, n2]) 0 0 ∧
      (Matrix.of ![u, n2, n0]).det = cof (Matrix.of ![n0, n1, n2]) 0 0 := by
  have hc : cof (Matrix.of ![n0, n1, n2]) 0 0 = (Matrix.of ![u, n1, n2]).det := by
    rw [cof, ← sub_eq_zero]
    have e : (Matrix.of ![u, n1, n2]).det - ((Matrix.of ![n0, n1, n2]).updateRow 0 (Pi.single 0 1)).det =
        (Matrix.of ![u - Pi.single 0 1, n1, n2]).det := by
      rw [det_fin_three, det_fin_three, det_fin_three]
      simp [Pi.single_apply]; ring
    rw [← neg_sub, e, neg_eq_zero]
    refine det_zero_of_rowSum _ fun r => ?_
    fin_cases r
    · simp [Finset.sum_sub_distrib, hu]
    · simpa using h1
    · simpa using h2
  have hn0 : n0 = -n1 - n2 := by rw [← sub_eq_zero]; rw [← hs]; ring
  rw [hc]
  subst hn0
  constructor
  · rw [det_fin_three, det_fin_three]; simp; ring
  · rw [det_fin_three, det_fin_three]; simp; ring

end AlonTarsiFourP
