/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.DetPowerB

/-!
# Cofactors of matrices with zero row and column sums

`cof M i j = det(M with row i replaced by e_j)` is the signed cofactor `C_ij(M)`. Over a field, if all row and column
sums of `M` vanish, all cofactors of `M` agree (`cof_eq`): `C_ij - C_ij'` is the determinant of a matrix that
annihilates the vector of ones, and the column version follows by transposition.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The signed cofactor `C_ij(M)`. -/
noncomputable def cof (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) : K := (M.updateRow i (Pi.single j 1)).det

lemma cof_eq_adjugate (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) : cof M i j = adjugate M j i := by
  rw [cof, adjugate_apply]

lemma cof_transpose (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) : cof Mᵀ j i = cof M i j := by
  rw [cof_eq_adjugate, cof_eq_adjugate, ← adjugate_transpose, transpose_apply]

lemma cof_row_eq (M : Matrix (Fin n) (Fin n) K) (hrow : ∀ r, ∑ c, M r c = 0) (i j j' : Fin n) :
    cof M i j = cof M i j' := by
  classical
  rw [← sub_eq_zero, cof, cof]
  have hsub : (M.updateRow i (Pi.single j 1)).det - (M.updateRow i (Pi.single j' 1)).det =
      (M.updateRow i (Pi.single j 1 - Pi.single j' 1)).det := by
    have e : (Pi.single j (1 : K) - Pi.single j' 1 : Fin n → K) = Pi.single j 1 + (-1 : K) • Pi.single j' 1 := by
      simp [sub_eq_add_neg]
    rw [e, det_updateRow_add, det_updateRow_smul]
    ring
  rw [hsub]
  refine (exists_mulVec_eq_zero_iff).mp ⟨fun _ => 1, fun h => one_ne_zero (congrFun h i), ?_⟩
  funext r
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply]
  by_cases hr : r = i
  · subst hr
    rw [Finset.sum_congr rfl fun c _ => by rw [updateRow_self]]
    simp [Finset.sum_sub_distrib, Pi.single_apply]
  · rw [Finset.sum_congr rfl fun c _ => by rw [updateRow_ne hr]]
    exact hrow r

lemma cof_eq (M : Matrix (Fin n) (Fin n) K) (hrow : ∀ r, ∑ c, M r c = 0) (hcol : ∀ c, ∑ r, M r c = 0)
    (i j i' j' : Fin n) : cof M i j = cof M i' j' := by
  rw [cof_row_eq M hrow i j j', ← cof_transpose M i j', ← cof_transpose M i' j',
    cof_row_eq Mᵀ (fun c => by simpa [transpose_apply] using hcol c) j' i i']

lemma cof_expand (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    M i j * cof M i j = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i),
      ((Equiv.Perm.sign σ : ℤ) : K) * ∏ l, M (σ l) l := by
  classical
  rw [cof, det_apply, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  split_ifs with hσ'
  · rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase univ (fun l => M (σ l) l) (Finset.mem_univ j)]
    rw [hσ', updateRow_self, Pi.single_eq_same, one_mul]
    have : ∏ l ∈ univ.erase j, (M.updateRow i (Pi.single j 1)) (σ l) l = ∏ l ∈ univ.erase j, M (σ l) l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have : σ l ≠ i := by
        intro h; apply Finset.ne_of_mem_erase hl; exact σ.injective (h.trans hσ'.symm)
      rw [updateRow_ne this]
    rw [this]; ring
  · have : ∏ l, (M.updateRow i (Pi.single j 1)) (σ l) l = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
      rw [Equiv.apply_symm_apply, updateRow_self, Pi.single_apply, if_neg]
      intro h; apply hσ'; rw [← h]; simp
    rw [this, mul_zero, mul_zero]

end AlonTarsiFourP
