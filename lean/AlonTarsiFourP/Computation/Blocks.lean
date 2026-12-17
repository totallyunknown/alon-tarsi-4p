/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.States

/-!
# Proposition 7.4 (the block formula)

For a state `S = (s_i)` with all `s_i ≠ 0`, `Q_i = q_(s_i)` and `v_i = v_(s_i)`, the tensors with `16` components are
`T_S^±(I) = ∑_(X + Y = ±S) r_*(X) r_*(Y) ∏_i Q_i(x_i + (𝟙_(x_i = 0) - 𝟙_(y_i = 0)) v_i)_(I_i)` (`Tsum u S (±S) I`), with
the same projections `Q_i` for both signs, the sum over pairs of states. Then
`𝒞(u) = ∑_S (∑_I (-1)^|I| T_S^+(I) T_S^-(1 - I)) / ∏_i s_(i,h(i))` (`prop74`), the sum over all `S ∈ (𝔽_p^4)^4` with all
`s_i ≠ 0`; only states contribute. The proof does not need the colours to be distinct.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- The tensor `T_S^±`: `Tsum u S S` is `T_S^+` and `Tsum u S (-S)` is `T_S^-`. -/
noncomputable def Tsum (u : Fin 4 → ZMod p) (S tgt : St p) (I : Fin 4 → Fin 2) : ZMod p :=
  ∑ XY : St p × St p, if IsState u XY.1 ∧ IsState u XY.2 ∧ XY.1 + XY.2 = tgt then
    rStar XY.1 * rStar XY.2 * ∏ i, comp (qS (S i) (aS (S i) (XY.1 i) (XY.2 i))) (I i) else 0

open Classical in
lemma block_expand (u : Fin 4 → ZMod p) (S : St p) :
    (if ∀ i, S i ≠ 0 then
      (∑ I : Fin 4 → Fin 2, sgnI I * Tsum u S S I * Tsum u S (-S) (fun i => Fin.rev (I i))) / ∏ i, S i (piv (S i))
      else 0) =
    ∑ Q : (St p × St p) × (St p × St p), if ∀ i, S i ≠ 0 then
      (∑ I : Fin 4 → Fin 2, sgnI I *
        (if IsState u Q.1.1 ∧ IsState u Q.1.2 ∧ Q.1.1 + Q.1.2 = S then
          rStar Q.1.1 * rStar Q.1.2 * ∏ i, comp (qS (S i) (aS (S i) (Q.1.1 i) (Q.1.2 i))) (I i) else 0) *
        (if IsState u Q.2.1 ∧ IsState u Q.2.2 ∧ Q.2.1 + Q.2.2 = -S then
          rStar Q.2.1 * rStar Q.2.2 * ∏ i, comp (qS (S i) (aS (S i) (Q.2.1 i) (Q.2.2 i))) (Fin.rev (I i)) else 0))
        / ∏ i, S i (piv (S i))
      else 0 := by
  split_ifs with hS
  · rw [← Finset.sum_div]
    congr 1
    rw [Fintype.sum_prod_type]
    have key : ∀ I : Fin 4 → Fin 2, sgnI I * Tsum u S S I * Tsum u S (-S) (fun i => Fin.rev (I i)) =
        ∑ XY : St p × St p, ∑ ZW : St p × St p, sgnI I *
          (if IsState u XY.1 ∧ IsState u XY.2 ∧ XY.1 + XY.2 = S then
            rStar XY.1 * rStar XY.2 * ∏ i, comp (qS (S i) (aS (S i) (XY.1 i) (XY.2 i))) (I i) else 0) *
          (if IsState u ZW.1 ∧ IsState u ZW.2 ∧ ZW.1 + ZW.2 = -S then
            rStar ZW.1 * rStar ZW.2 * ∏ i, comp (qS (S i) (aS (S i) (ZW.1 i) (ZW.2 i))) (Fin.rev (I i)) else 0) := by
      intro I
      rw [Tsum, Tsum, Finset.mul_sum (a := sgnI I), Finset.sum_mul_sum]
    simp_rw [key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun XY _ => ?_
    rw [Finset.sum_comm]
  · simp

lemma cond4_iff (u : Fin 4 → ZMod p) (Q : (St p × St p) × (St p × St p)) :
    ((IsState u Q.1.1 ∧ IsState u Q.1.2 ∧ Q.1.1 + Q.1.2 = Q.1.1 + Q.1.2) ∧
      (IsState u Q.2.1 ∧ IsState u Q.2.2 ∧ Q.2.1 + Q.2.2 = -(Q.1.1 + Q.1.2))) ↔ Cond4 u Q := by
  have e : Q.2.1 + Q.2.2 = -(Q.1.1 + Q.1.2) ↔ Q.1.1 + Q.1.2 + Q.2.1 + Q.2.2 = 0 := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← add_assoc]
  rw [e, Cond4]
  tauto

open Classical in
/-- **Proposition 7.4.** -/
theorem prop74 (hpo : Odd p) (u : Fin 4 → ZMod p) :
    colourSum p u = ∑ S : St p, if ∀ i, S i ≠ 0 then
      (∑ I : Fin 4 → Fin 2, sgnI I * Tsum u S S I * Tsum u S (-S) (fun i => Fin.rev (I i))) / ∏ i, S i (piv (S i))
      else 0 := by
  rw [colourSum_eq_states]
  simp_rw [block_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_eq_single (Q.1.1 + Q.1.2)]
  · by_cases hQ : Cond4 u Q
    · obtain ⟨h1, h2⟩ := (cond4_iff u Q).mpr hQ
      rw [if_pos hQ, prod_resWeight hpo u Q hQ]
      simp only [h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2, and_self, if_true]
      have hs : ∀ i, sQ Q i = (Q.1.1 + Q.1.2) i := fun i => rfl
      simp only [qQ, qQ', hs]
      split_ifs
      · rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · rfl
    · rw [if_neg hQ]
      split_ifs
      all_goals first
        | exact absurd ((cond4_iff u Q).mp ⟨‹_›, ‹_›⟩) hQ
        | simp
  · intro S _ hS
    split_ifs
    all_goals first
      | exact absurd (‹IsState u Q.1.1 ∧ IsState u Q.1.2 ∧ Q.1.1 + Q.1.2 = S›).2.2.symm hS
      | simp
  · intro h; exact absurd (Finset.mem_univ _) h

end AlonTarsiFourP
