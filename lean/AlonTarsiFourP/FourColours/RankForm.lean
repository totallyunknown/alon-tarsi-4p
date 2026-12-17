/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSymmetry

/-!
# The rank form of `c_p` (Section 6.4)

For a quadruple with `∑_i W_i = 0` the equation `a W_1 + c W_2 + d W_3 = 0` has `p^(3 - ρ)` solutions, where `ρ` is
the dimension of the span of `W_0, …, W_3` (`card_solutions`). Exchanging the summations in (1.1) gives

* `cp_rank`: `c_p = ∑ ∏_i A(W_i)`, the sum over `W_0 + ⋯ + W_3 = 0` with `dim ⟨W_0, …, W_3⟩ = 3`;
* `cp_rank_low`: `c_p = -∑ ∏_i A(W_i)`, the sum over `W_0 + ⋯ + W_3 = 0` with `dim ⟨W_0, …, W_3⟩ ≤ 2`, from Lemma 6.1.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

local notation "Mat" => Matrix (Fin 4) (Fin 4) (ZMod p)

/-- The dimension of the span of `W_0, …, W_3`. -/
noncomputable def spanDim (W : Fin 4 → Mat) : ℕ := Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range W))

/-- The linear map `(a, c, d) ↦ a W_1 + c W_2 + d W_3`. -/
noncomputable def solMap (W : Fin 4 → Mat) : (Fin 3 → ZMod p) →ₗ[ZMod p] Mat :=
  Fintype.linearCombination (ZMod p) fun k : Fin 3 => W k.succ

lemma solMap_apply (W : Fin 4 → Mat) (c : Fin 3 → ZMod p) :
    solMap W c = c 0 • W 1 + c 1 • W 2 + c 2 • W 3 := by
  rw [solMap, Fintype.linearCombination_apply, Fin.sum_univ_three]
  rfl

lemma span_eq (W : Fin 4 → Mat) (hW : ∑ i, W i = 0) :
    Submodule.span (ZMod p) (Set.range W) = Submodule.span (ZMod p) (Set.range fun k : Fin 3 => W k.succ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      have h0 : W 0 = -(W 1 + W 2 + W 3) := by
        rw [Fin.sum_univ_four] at hW
        rw [eq_neg_iff_add_eq_zero, ← hW]; abel
      rw [h0]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact Submodule.subset_span ⟨k, rfl⟩
  · apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, rfl⟩

lemma spanDim_eq (W : Fin 4 → Mat) (hW : ∑ i, W i = 0) :
    spanDim W = Module.finrank (ZMod p) (LinearMap.range (solMap W)) := by
  rw [spanDim, span_eq W hW, solMap, Fintype.range_linearCombination]

lemma spanDim_le (W : Fin 4 → Mat) (hW : ∑ i, W i = 0) : spanDim W ≤ 3 := by
  rw [spanDim_eq W hW]
  have := LinearMap.finrank_range_add_finrank_ker (solMap W)
  rw [Module.finrank_fin_fun] at this
  omega

/-- The number of solutions `(a, c, d)` of `a W_1 + c W_2 + d W_3 = 0` is `p^(3 - ρ)`. -/
lemma card_solutions (W : Fin 4 → Mat) (hW : ∑ i, W i = 0) :
    (univ.filter fun c : Fin 3 → ZMod p => solMap W c = 0).card = p ^ (3 - spanDim W) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (solMap W)
  rw [Module.finrank_fin_fun] at hrn
  have hk : Module.finrank (ZMod p) (LinearMap.ker (solMap W)) = 3 - spanDim W := by
    rw [spanDim_eq W hW]; omega
  have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (solMap W))
  rw [ZMod.card] at hc
  rw [← hk, ← hc, Fintype.card_subtype]
  simp only [LinearMap.mem_ker]

/-- `p^(3 - ρ) ≡ [ρ = 3] (mod p)`. -/
lemma card_solutions_cast (W : Fin 4 → Mat) (hW : ∑ i, W i = 0) :
    (((univ.filter fun c : Fin 3 → ZMod p => solMap W c = 0).card : ℕ) : ZMod p) =
      if spanDim W = 3 then 1 else 0 := by
  rw [card_solutions W hW]
  have := spanDim_le W hW
  split_ifs with h
  · rw [h]; simp
  · rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega)]

lemma sum_fun_fin_three {X R : Type*} [Fintype X] [AddCommMonoid R] (g : (Fin 3 → X) → R) :
    ∑ c, g c = ∑ a, ∑ b, ∑ d, g ![a, b, d] := by
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- **Rank form of `c_p`**: `c_p = ∑ ∏_i A(W_i)` over `W_0 + ⋯ + W_3 = 0` with `dim ⟨W_0, …, W_3⟩ = 3`. -/
theorem cp_rank : cp p = ∑ W : Fin 4 → Mat,
    if ∑ i, W i = 0 ∧ spanDim W = 3 then ∏ i, resWeight p (W i) else 0 := by
  have step : cp p = ∑ W : Fin 4 → Mat, ∑ c : Fin 3 → ZMod p,
      if ∑ i, W i = 0 ∧ solMap W c = 0 then ∏ i, resWeight p (W i) else 0 := by
    rw [Finset.sum_comm, sum_fun_fin_three (R := ZMod p)]
    unfold cp
    simp_rw [colourSum_eq_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun W _ => ?_
    have e : ∑ i, (![0, a, b, d] : Fin 4 → ZMod p) i • W i = solMap W ![a, b, d] := by
      rw [solMap_apply, Fin.sum_univ_four]
      simp
    rw [e]
  rw [step]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hW : ∑ i, W i = 0
  · simp only [hW, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_solutions_cast W hW]
    split_ifs <;> simp
  · simp [hW]

/-- `∑ ∏_i A(W_i) = 0` over all `W_0 + ⋯ + W_3 = 0` (Lemma 6.1). -/
lemma sum_all_eq_zero (hsq : SquareZero p) :
    ∑ W : Fin 4 → Mat, (if ∑ i, W i = 0 then ∏ i, resWeight p (W i) else 0) = 0 := by
  rw [sum_fun_fin_four]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have := sum_pair_eq_zero hsq (fun S => if a + b + S = 0 then resWeight p a * resWeight p b else 0)
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have e0 : ∑ i, (![a, b, c, d] : Fin 4 → Mat) i = a + b + (c + d) := by
    rw [Fin.sum_univ_four]; simp; abel
  have e1 : ∏ i, resWeight p ((![a, b, c, d] : Fin 4 → Mat) i) =
      resWeight p a * resWeight p b * (resWeight p c * resWeight p d) := by
    rw [Fin.prod_univ_four]; simp; ring
  rw [e0, e1]
  split_ifs <;> ring

/-- **Rank form of `c_p`, second form**: `c_p = -∑ ∏_i A(W_i)` over `W_0 + ⋯ + W_3 = 0` with
`dim ⟨W_0, …, W_3⟩ ≤ 2`. -/
theorem cp_rank_low (hsq : SquareZero p) : cp p = -∑ W : Fin 4 → Mat,
    if ∑ i, W i = 0 ∧ spanDim W ≤ 2 then ∏ i, resWeight p (W i) else 0 := by
  rw [cp_rank, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun W _ => ?_) (sum_all_eq_zero hsq)
  by_cases hW : ∑ i, W i = 0
  · have := spanDim_le W hW
    by_cases h3 : spanDim W = 3
    · simp [hW, h3]
    · have h2 : spanDim W ≤ 2 := by omega
      simp [hW, h3, h2]
  · simp [hW]

end AlonTarsiFourP
