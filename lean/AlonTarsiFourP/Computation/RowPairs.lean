/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsMain

/-!
# Lemma 7.3 (pairs of rows)

Let `W ∈ V` have rows `x, y, z, w`, and put `s = x + y = -z - w`. If `s = 0`, then `A(W) = 0`. Otherwise
`A(W) = -(r(x) r(y) r(z) r(w)/s_h) det(q_s(a_s(x, y)), q_s(a_(-s)(z, w)))`, where `v_(-s) = v_s` and `q_(-s)` is
replaced by `q_s` (`lemma73`). In this file `aS s z w` is `a_(-s)(z, w)` with `v_(-s) = v_s`.
-/

namespace AlonTarsiFourP

open Finset Matrix
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- A matrix with a non-admissible row has `A(W) = 0`. -/
lemma resWeight_of_not_adm (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (h : ¬ ∀ a, adm (W a)) :
    resWeight p W = 0 := by
  refine cor72c hpo W (fun h' => h fun a => Or.inr (h'.1 a)) ?_
  rintro ⟨i, j, hi, -, hrow, -⟩
  apply h
  intro a
  by_cases ha : a = i
  · subst ha
    left; funext b; exact (ZMod.val_eq_zero _).mp (hi b)
  · exact Or.inr (hrow a ha)

lemma prod_rW_eq_zero {W : Matrix (Fin 4) (Fin 4) (ZMod p)} (h : ¬ ∀ a, adm (W a)) :
    rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3) = 0 := by
  push Not at h
  obtain ⟨a, ha⟩ := h
  have : rW (W a) = 0 := by simp [rW, ha]
  fin_cases a <;> simp_all

section Core

variable (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hr : ∀ a, ∑ c, W a c = 0)
  (hc : ∀ c, ∑ a, W a c = 0) (hadm : ∀ a, adm (W a)) {s : Fin 4 → ZMod p} (hsd : W 0 + W 1 = s)
  (hs : s ≠ 0)

include hr hsd in
lemma sum_s : ∑ t, s t = 0 := by
  rw [← hsd]; simp [Finset.sum_add_distrib, hr]

include hc hsd in
lemma pair23 : W 2 + W 3 = -s := by
  rw [← hsd]
  funext c
  have := hc c
  rw [Fin.sum_univ_four] at this
  simp only [Pi.add_apply, Pi.neg_apply]
  linear_combination this

include hr hsd hs in
lemma vS_zero_col {j : Fin 4} (hj : ∀ a, W a j = 0) : vS s j = -1 := by
  refine vS_of_ne fun h => piv_ne_zero (sum_s W hr hsd) hs ?_
  rw [← h, ← hsd]; simp [hj]

include hpo hr hc hadm hsd hs

lemma core_none (h0 : W 0 ≠ 0) (h1 : W 1 ≠ 0) (h2 : W 2 ≠ 0) (h3 : W 3 ≠ 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  have hnz : ∀ a, W a ≠ 0 := fun a => by fin_cases a <;> assumption
  rw [lemma73_none hpo W hr hc hadm hnz, prod_rW W hadm, aS_ne_ne h0 h1, aS_ne_ne h2 h3, ← hsd]
  have : det3c (W 0 + W 1) (W 0) (W 2) = -det3c (W 0) (W 1) (W 2) := by
    rw [det3_expand, det3_expand]; simp; ring
  rw [this]; ring

lemma core_x (h0 : W 0 = 0) (h1 : W 1 ≠ 0) (h2 : W 2 ≠ 0) (h3 : W 3 ≠ 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  rw [lemma73_one hpo W hr hc hadm h0 (fun a ha => by fin_cases a; exacts [absurd rfl ha, h1, h2, h3])
    (det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3))) ?_, prod_rW W hadm]
  intro j hj
  rw [aS_zero_ne h0 h1, aS_ne_ne h2 h3]
  have hvs := sum_vS s
  have hvj := vS_zero_col W hr hsd hs hj
  have e : s = W 1 := by rw [← hsd, h0, zero_add]
  generalize vS s = v at hvs hvj ⊢
  rw [e]
  exact det3_zero_row0 W hr hc h0 hj hvs hvj rfl

lemma core_y (h0 : W 0 ≠ 0) (h1 : W 1 = 0) (h2 : W 2 ≠ 0) (h3 : W 3 ≠ 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  rw [lemma73_one hpo W hr hc hadm h1 (fun a ha => by fin_cases a; exacts [h0, absurd rfl ha, h2, h3])
    (det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3))) ?_, prod_rW W hadm]
  intro j hj
  rw [aS_ne_zero h0 h1, aS_ne_ne h2 h3]
  have hvs := sum_vS s
  have hvj := vS_zero_col W hr hsd hs hj
  have e : s = W 0 := by rw [← hsd, h1, add_zero]
  generalize vS s = v at hvs hvj ⊢
  rw [e]
  exact det3_zero_row1 W hr hc h1 hj hvs hvj rfl

lemma core_z (h0 : W 0 ≠ 0) (h1 : W 1 ≠ 0) (h2 : W 2 = 0) (h3 : W 3 ≠ 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  rw [lemma73_one hpo W hr hc hadm h2 (fun a ha => by fin_cases a; exacts [h0, h1, absurd rfl ha, h3])
    (det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3))) ?_, prod_rW W hadm]
  intro j hj
  rw [aS_ne_ne h0 h1, aS_zero_ne h2 h3]
  have hvs := sum_vS s
  have hvj := vS_zero_col W hr hsd hs hj
  generalize vS s = v at hvs hvj ⊢
  rw [← hsd]
  exact det3_zero_row2 W hr hc h2 hj hvs hvj rfl

lemma core_w (h0 : W 0 ≠ 0) (h1 : W 1 ≠ 0) (h2 : W 2 ≠ 0) (h3 : W 3 = 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  rw [lemma73_one hpo W hr hc hadm h3 (fun a ha => by fin_cases a; exacts [h0, h1, h2, absurd rfl ha])
    (det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3))) ?_, prod_rW W hadm]
  intro j hj
  rw [aS_ne_ne h0 h1, aS_ne_zero h2 h3]
  have hvs := sum_vS s
  have hvj := vS_zero_col W hr hsd hs hj
  generalize vS s = v at hvs hvj ⊢
  rw [← hsd]
  exact det3_zero_row3 W hr hc h3 hj hvs hvj rfl

lemma core_two {i i' : Fin 4} (hii : i ≠ i') (hi : W i = 0) (hi' : W i' = 0)
    (hdet : det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) = 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  rw [lemma73_two hpo W hr hc hadm hii hi hi', hdet, mul_zero]

end Core

lemma core (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hr : ∀ a, ∑ c, W a c = 0)
    (hc : ∀ c, ∑ a, W a c = 0) {s : Fin 4 → ZMod p} (hsd : W 0 + W 1 = s) (hs : s ≠ 0) :
    resWeight p W = -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * det3c s (aS s (W 0) (W 1)) (aS s (W 2) (W 3)) := by
  by_cases hadm : ∀ a, adm (W a)
  swap
  · rw [resWeight_of_not_adm hpo W hadm, prod_rW_eq_zero hadm]; ring
  have h23 := pair23 W hc hsd
  have p01 : ¬ (W 0 = 0 ∧ W 1 = 0) := fun h => hs (by rw [← hsd, h.1, h.2, add_zero])
  have p23 : ¬ (W 2 = 0 ∧ W 3 = 0) := fun h => hs (by rw [← neg_neg s, ← h23, h.1, h.2, add_zero, neg_zero])
  rcases em (W 0 = 0) with h0 | h0 <;> rcases em (W 1 = 0) with h1 | h1 <;>
    rcases em (W 2 = 0) with h2 | h2 <;> rcases em (W 3 = 0) with h3 | h3
  all_goals first
    | exact (p01 ⟨‹_›, ‹_›⟩).elim
    | exact (p23 ⟨‹_›, ‹_›⟩).elim
    | exact core_none hpo W hr hc hadm hsd hs ‹_› ‹_› ‹_› ‹_›
    | exact core_x hpo W hr hc hadm hsd hs ‹_› ‹_› ‹_› ‹_›
    | exact core_y hpo W hr hc hadm hsd hs ‹_› ‹_› ‹_› ‹_›
    | exact core_z hpo W hr hc hadm hsd hs ‹_› ‹_› ‹_› ‹_›
    | exact core_w hpo W hr hc hadm hsd hs ‹_› ‹_› ‹_› ‹_›
    | skip
  -- two zero rows, one in each pair
  · have e1 : W 1 = s := by rw [← hsd, h0, zero_add]
    have e3 : W 3 = -s := by rw [← h23, h2, zero_add]
    refine core_two hpo W hr hc hadm hsd hs (by decide : (0 : Fin 4) ≠ 2) h0 h2 ?_
    rw [aS_zero_ne h0 h1, aS_zero_ne h2 h3, det3_expand]; ring
  · have e1 : W 1 = s := by rw [← hsd, h0, zero_add]
    have e2 : W 2 = -s := by rw [← h23, h3, add_zero]
    refine core_two hpo W hr hc hadm hsd hs (by decide : (0 : Fin 4) ≠ 3) h0 h3 ?_
    rw [aS_zero_ne h0 h1, aS_ne_zero h2 h3, e2, det3_expand]; simp; ring
  · have e0 : W 0 = s := by rw [← hsd, h1, add_zero]
    refine core_two hpo W hr hc hadm hsd hs (by decide : (1 : Fin 4) ≠ 2) h1 h2 ?_
    rw [aS_ne_zero h0 h1, aS_zero_ne h2 h3, e0, det3_expand]; simp; ring
  · have e0 : W 0 = s := by rw [← hsd, h1, add_zero]
    have e2 : W 2 = -s := by rw [← h23, h3, add_zero]
    refine core_two hpo W hr hc hadm hsd hs (by decide : (1 : Fin 4) ≠ 3) h1 h3 ?_
    rw [aS_ne_zero h0 h1, aS_ne_zero h2 h3, e0, e2, det3_expand]; simp; ring

/-- **Lemma 7.3** (pairs of rows). -/
theorem lemma73 (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hV : InV p W) :
    (W 0 + W 1 = 0 → resWeight p W = 0) ∧
    (W 0 + W 1 ≠ 0 → resWeight p W =
      -(rW (W 0) * rW (W 1) * rW (W 2) * rW (W 3)) * ((W 0 + W 1) (piv (W 0 + W 1)))⁻¹ *
        det2 (qS (W 0 + W 1) (aS (W 0 + W 1) (W 0) (W 1))) (qS (W 0 + W 1) (aS (W 0 + W 1) (W 2) (W 3)))) := by
  obtain ⟨hr, hc⟩ := hV
  constructor
  · intro hs
    by_cases hadm : ∀ a, adm (W a)
    swap
    · exact resWeight_of_not_adm hpo W hadm
    have e1 : W 1 = -W 0 := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hs]
    have e3 : W 3 = -W 2 := by
      have := pair23 W hc (s := 0) hs
      rw [neg_zero] at this
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm, this]
    by_cases h0 : W 0 = 0
    · exact lemma73_two hpo W hr hc hadm (by decide : (0 : Fin 4) ≠ 1) h0 (by rw [e1, h0, neg_zero])
    by_cases h2 : W 2 = 0
    · exact lemma73_two hpo W hr hc hadm (by decide : (2 : Fin 4) ≠ 3) h2 (by rw [e3, h2, neg_zero])
    have hnz : ∀ a, W a ≠ 0 := fun a => by
      fin_cases a
      · exact h0
      · show W 1 ≠ 0; rw [e1]; exact neg_ne_zero.mpr h0
      · exact h2
      · show W 3 ≠ 0; rw [e3]; exact neg_ne_zero.mpr h2
    rw [lemma73_none hpo W hr hc hadm hnz, e1, det3_expand]
    simp only [Pi.neg_apply]
    ring
  · intro hs
    rw [core hpo W hr hc rfl hs, det2_qS]
    have hsh := piv_ne_zero (sum_s W hr rfl) hs
    field_simp

end AlonTarsiFourP
