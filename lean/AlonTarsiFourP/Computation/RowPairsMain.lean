/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairsAux

/-!
# Lemma 7.3 (pairs of rows)

For `W ∈ V` with rows `x, y, z, w` and `s = x + y = -z - w`: if `s = 0`, then `A(W) = 0`; otherwise
`A(W) = -r(x) r(y) r(z) r(w)/s_h · det(q_s(a_s(x, y)), q_s(a_s(z, w)))` (`lemma73`), where `v_(-s) = v_s` and `q_s`
are used for the second pair.
-/

namespace AlonTarsiFourP

open Finset Matrix
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

lemma aS_ne_ne {s x y : Fin 4 → ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) : aS s x y = x := by
  simp [aS, hx, hy]

lemma aS_zero_ne {s x y : Fin 4 → ZMod p} (hx : x = 0) (hy : y ≠ 0) : aS s x y = vS s := by
  simp [aS, hx, hy]

lemma aS_ne_zero {s x y : Fin 4 → ZMod p} (hx : x ≠ 0) (hy : y = 0) : aS s x y = x - vS s := by
  simp [aS, hx, hy, sub_eq_add_neg]

section Main

variable (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hr : ∀ a, ∑ c, W a c = 0)
  (hc : ∀ c, ∑ a, W a c = 0) (hadm : ∀ a, adm (W a))

include hpo hr hc hadm

lemma wbar_row_zero {a : Fin 4} (h : W a = 0) (b : Fin 4) : wbar W a b = 0 := by simp [wbar, h]

lemma row_of_wbar_zero {a : Fin 4} (h : ∀ b, wbar W a b = 0) : W a = 0 := by
  funext b; exact (ZMod.val_eq_zero _).mp (h b)

lemma csum_ge {b : Fin 4} (hb : ∑ a, wbar W a b ≠ 0) : p ≤ ∑ a, wbar W a b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (p_dvd_csum W hc b)

/-- No zero rows. -/
lemma lemma73_none (hnz : ∀ a, W a ≠ 0) :
    resWeight p W = ((tableFactorial (wbar W) : ℕ) : ZMod p)⁻¹ * det3c (W 0) (W 1) (W 2) := by
  have hrow : ∀ a, ∑ b, wbar W a b = p := fun a =>
    ((adm_cases (hadm a)).resolve_left (hnz a)).2
  by_cases ha : (∀ a, ∑ b, wbar W a b = p) ∧ ∀ b, ∑ a, wbar W a b = p
  · rw [cor72a hpo W ha.1 ha.2, cof33_eq_det3]; ring
  · have hnb : ¬ ∃ i j, (∀ b, wbar W i b = 0) ∧ (∀ a, wbar W a j = 0) ∧ (∀ a, a ≠ i → ∑ b, wbar W a b = p) ∧
        ∀ b, b ≠ j → ∑ a, wbar W a b = p := by
      rintro ⟨i, j, hi, -, -, -⟩
      exact hnz i (row_of_wbar_zero hpo W hr hc hadm hi)
    rw [cor72c hpo W ha hnb]
    by_contra hD
    have hD' : det3c (W 0) (W 1) (W 2) ≠ 0 := fun h => hD (by rw [h, mul_zero])
    apply ha
    refine ⟨hrow, ?_⟩
    have hne : ∀ b, ∑ a, wbar W a b ≠ 0 := by
      intro b hb
      apply hD'
      have hzero : ∀ a, W a b = 0 := fun a => by
        have := (Finset.sum_eq_zero_iff.mp hb) a (Finset.mem_univ _)
        exact (ZMod.val_eq_zero _).mp this
      exact det3_zero_of_zero_col (hr 0) (hr 1) (hr 2) (hzero 0) (hzero 1) (hzero 2)
    have htot : ∑ b, ∑ a, wbar W a b = 4 * p := by
      rw [csum_total]; simp only [← rsum_wbar, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    intro b
    have hge := fun b => csum_ge hpo W hr hc hadm (hne b)
    rw [Fin.sum_univ_four] at htot
    have := hge 0; have := hge 1; have := hge 2; have := hge 3
    fin_cases b <;> simp <;> omega

/-- One zero row. -/
lemma lemma73_one {i : Fin 4} (hi : W i = 0) (hoth : ∀ a, a ≠ i → W a ≠ 0) (D : ZMod p)
    (hD : ∀ j, (∀ a, W a j = 0) → D = (-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0) :
    resWeight p W = -((tableFactorial (wbar W) : ℕ) : ZMod p)⁻¹ * D := by
  classical
  have hrow : ∀ a, a ≠ i → ∑ b, wbar W a b = p := fun a ha =>
    ((adm_cases (hadm a)).resolve_left (hoth a ha)).2
  have htot : ∑ b, ∑ a, wbar W a b = 3 * p := by
    rw [csum_total, Fin.sum_univ_succAbove _ i]
    simp only [show rsum (W i) = 0 by rw [rsum_eq_zero_iff]; exact hi, zero_add]
    have : ∀ k : Fin 3, rsum (W (i.succAbove k)) = p := fun k =>
      (rsum_wbar W _).symm.trans (hrow _ (Fin.succAbove_ne i k))
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- a zero column
  obtain ⟨j, hj⟩ : ∃ j, ∑ a, wbar W a j = 0 := by
    by_contra h
    push Not at h
    have hge := fun b => csum_ge hpo W hr hc hadm (h b)
    rw [Fin.sum_univ_four] at htot
    have := hge 0; have := hge 1; have := hge 2; have := hge 3
    have := hp.out.pos
    omega
  have hjz : ∀ a, W a j = 0 := fun a => by
    have := (Finset.sum_eq_zero_iff.mp hj) a (Finset.mem_univ _)
    exact (ZMod.val_eq_zero _).mp this
  have hwi : ∀ b, wbar W i b = 0 := wbar_row_zero hpo W hr hc hadm hi
  have hwj : ∀ a, wbar W a j = 0 := fun a => by simp [wbar, hjz a]
  rw [hD j hjz, tableFactorial_zero_rowcol W hi hjz]
  by_cases hb : ∀ b, b ≠ j → ∑ a, wbar W a b = p
  · rw [cor72b hpo W i j hwi hwj hrow hb]; ring
  · -- a second zero column: the cofactor vanishes, and `A(W) = 0`
    obtain ⟨b', hb'j, hb'⟩ : ∃ b', b' ≠ j ∧ ∑ a, wbar W a b' = 0 := by
      by_contra h
      push Not at h
      apply hb
      intro b hbj
      have hge : ∀ b, b ≠ j → p ≤ ∑ a, wbar W a b := fun b hbj => csum_ge hpo W hr hc hadm (h b hbj)
      have hsplit := Fin.sum_univ_succAbove (fun b => ∑ a, wbar W a b) j
      rw [htot, hj, zero_add, Fin.sum_univ_three] at hsplit
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hbj
      have h0 := hge _ (Fin.succAbove_ne j 0)
      have h1 := hge _ (Fin.succAbove_ne j 1)
      have h2 := hge _ (Fin.succAbove_ne j 2)
      fin_cases k <;> simp <;> omega
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hb'j
    have hcof : cof (W.submatrix i.succAbove j.succAbove) 0 0 = 0 := by
      refine cof_zero_of_zero_col _ (fun r => ?_) (fun c => ?_) (z := z) (fun r => ?_)
      · have := Fin.sum_univ_succAbove (fun c => W (i.succAbove r) c) j
        rw [hr, hjz, zero_add] at this
        exact this.symm
      · have := Fin.sum_univ_succAbove (fun a => W a (j.succAbove c)) i
        rw [hc, hi, Pi.zero_apply, zero_add] at this
        exact this.symm
      · have := (Finset.sum_eq_zero_iff.mp hb') (i.succAbove r) (Finset.mem_univ _)
        exact (ZMod.val_eq_zero _).mp this
    rw [hcof, mul_zero, mul_zero]
    refine cor72c hpo W (fun h => ?_) ?_
    · have := h.1 i; rw [Finset.sum_eq_zero fun b _ => hwi b] at this
      exact hp.out.ne_zero this.symm
    · rintro ⟨i', j', hi', hj', hrow', hcol'⟩
      have hii : i' = i := by
        by_contra hne; exact hoth i' hne (row_of_wbar_zero hpo W hr hc hadm hi')
      have hjj : j' = j := by
        by_contra hne
        have := hcol' j (Ne.symm hne); rw [hj] at this; exact hp.out.ne_zero this.symm
      subst hii hjj
      exact hb hcol'

/-- Two zero rows. -/
lemma lemma73_two {i i' : Fin 4} (hii : i ≠ i') (hi : W i = 0) (hi' : W i' = 0) : resWeight p W = 0 := by
  refine cor72c hpo W (fun h => ?_) ?_
  · have := h.1 i; rw [Finset.sum_eq_zero fun b _ => wbar_row_zero hpo W hr hc hadm hi b] at this
    exact hp.out.ne_zero this.symm
  · rintro ⟨k, j, -, -, hrow, -⟩
    by_cases hk : i = k
    · have := hrow i' (fun h => hii (hk.trans h.symm)); rw [Finset.sum_eq_zero fun b _ =>
        wbar_row_zero hpo W hr hc hadm hi' b] at this
      exact hp.out.ne_zero this.symm
    · have := hrow i (Ne.symm (Ne.symm hk)); rw [Finset.sum_eq_zero fun b _ =>
        wbar_row_zero hpo W hr hc hadm hi b] at this
      exact hp.out.ne_zero this.symm

end Main

end AlonTarsiFourP
