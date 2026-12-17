/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsAux

/-!
# Corollary 7.2 (a): `A(W) ≠ 0` if and only if `W` has rank `3`

* `det3c_ne_zero_iff`: for `x, y, z` with coordinate sum zero, the determinant of the first three coordinates is
  nonzero if and only if `x, y, z` are linearly independent (the projection to the first three coordinates is injective
  on `L`).
* `rank_eq_three_iff`: a `4 × 4` matrix with zero row and column sums has rank `3` if and only if `C_44 ≠ 0`.
* `cor72a_rank`: in case (a) of Corollary 7.2, `A(W) ≠ 0` if and only if `W` has rank `3`.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {K : Type*} [Field K]

/-- The projection to the first three coordinates. -/
def proj3 : (Fin 4 → K) →ₗ[K] (Fin 3 → K) := LinearMap.funLeft K K Fin.castSucc

lemma ker_proj3_disjoint : Disjoint (Submodule.span K {u : Fin 4 → K | ∑ t, u t = 0}) (LinearMap.ker (proj3 (K := K))) := by
  have hL : Submodule.span K {u : Fin 4 → K | ∑ t, u t = 0} ≤
      LinearMap.ker (Fintype.linearCombination K (fun _ : Fin 4 => (1 : K))) := by
    rw [Submodule.span_le]
    intro u hu
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul, mul_one]
    exact hu
  rw [Submodule.disjoint_def]
  intro u hu hk
  have h1 := hL hu
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul, mul_one, Fin.sum_univ_four] at h1
  have hk' : ∀ i : Fin 3, u (Fin.castSucc i) = 0 := fun i => congrFun (LinearMap.mem_ker.mp hk) i
  have h0 := hk' 0
  have h1' := hk' 1
  have h2 := hk' 2
  simp only [Fin.castSucc_zero] at h0
  have e1 : (Fin.castSucc 1 : Fin 4) = 1 := rfl
  have e2 : (Fin.castSucc 2 : Fin 4) = 2 := rfl
  rw [e1] at h1'
  rw [e2] at h2
  funext t
  fin_cases t
  · exact h0
  · exact h1'
  · exact h2
  · show u 3 = 0
    rw [h0, h1', h2] at h1
    simpa using h1

lemma det3c_eq_det_proj (x y z : Fin 4 → K) :
    det3c x y z = (Matrix.of ![proj3 x, proj3 y, proj3 z]).det := by
  rw [det3c]
  congr 1
  refine Matrix.ext fun r t => ?_
  fin_cases r <;> fin_cases t <;> rfl

lemma det3c_ne_zero_iff {x y z : Fin 4 → K} (hx : ∑ t, x t = 0) (hy : ∑ t, y t = 0) (hz : ∑ t, z t = 0) :
    det3c x y z ≠ 0 ↔ LinearIndependent K ![x, y, z] := by
  rw [det3c_eq_det_proj, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  have e : (Matrix.of ![proj3 x, proj3 y, proj3 z]).row = proj3 ∘ ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  constructor
  · exact fun h => h.of_comp _
  · intro h
    refine h.map (Disjoint.mono_left (Submodule.span_mono ?_) ker_proj3_disjoint)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

variable {p : ℕ} [hp : Fact p.Prime]

lemma span_rows_eq (W : Matrix (Fin 4) (Fin 4) K) (hc : ∀ c, ∑ a, W a c = 0) :
    Submodule.span K (Set.range W.row) = Submodule.span K (Set.range ![W 0, W 1, W 2]) := by
  have h3 : W 3 = -(W 0 + W 1 + W 2) := by
    funext c
    have := hc c
    rw [Fin.sum_univ_four] at this
    simp only [Pi.neg_apply, Pi.add_apply]
    linear_combination this
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · show W 3 ∈ _
      rw [h3]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma cof33_eq_det3c (W : Matrix (Fin 4) (Fin 4) K) : cof W 3 3 = det3c (W 0) (W 1) (W 2) := by
  rw [cof, ← det4_e3]
  congr 1
  refine Matrix.ext fun r t => ?_
  fin_cases r <;> simp [mat4]

/-- A matrix with zero row and column sums has rank `3` if and only if `C_44 ≠ 0`. -/
theorem rank_eq_three_iff (W : Matrix (Fin 4) (Fin 4) K) (hr : ∀ a, ∑ c, W a c = 0) (hc : ∀ c, ∑ a, W a c = 0) :
    W.rank = 3 ↔ cof W 3 3 ≠ 0 := by
  rw [cof33_eq_det3c, det3c_ne_zero_iff (hr 0) (hr 1) (hr 2),
    linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row, span_rows_eq W hc, Set.finrank]
  simp only [Fintype.card_fin]
  exact eq_comm

/-- **Corollary 7.2 (a), rank part**: if all row and column sums of `W̄` are `p`, then `A(W) ≠ 0` if and only if
`W` has rank `3`. -/
theorem cor72a_rank (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hV : InV p W)
    (hrow : ∀ a, ∑ b, wbar W a b = p) (hcol : ∀ b, ∑ a, wbar W a b = p) :
    resWeight p W ≠ 0 ↔ W.rank = 3 := by
  rw [cor72a hpo W hrow hcol, rank_eq_three_iff W hV.1 hV.2]
  have := tableFactorial_ne_zero (p := p) (wbar_lt W)
  constructor
  · intro h h0; exact h (by rw [h0, zero_mul])
  · intro h h0; exact h ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero this))

end AlonTarsiFourP
