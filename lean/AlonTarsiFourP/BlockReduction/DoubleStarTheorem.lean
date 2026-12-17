/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.Bridge

/-!
# Theorem 4.6

**Theorem 4.6** (`doubleStar`): for `d = d' + 1` even with `d' ≥ 2` and a prime `p > d + 1`, `p^(e_d)` divides
`D_(dp)` and `D_(dp)/p^(e_d) ≡ -∑_((a_e) ∈ 𝓑^(d^2)) (∏_e w(a_e)) ℱ_H((B_(a_e)))` modulo `p`, i.e.
`DoubleStarStatement p d'`.

The binary arrays of the double star formula (`D_double_star`) are the arrays `A(a, r)` with normalised seeds
`a ∈ 𝓑^(d^2)` and phases `r ∈ 𝔽_p^𝖴` (`sum_arrAR`), and `bridge` identifies their terms with the phase functional.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [hp : Fact p.Prime]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

lemma card_ne_zero_of_reps {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) {b : Finset (Fin p)} (hb : b ∈ 𝓑) :
    ((b.card : ℕ) : ZMod p) ≠ 0 := by
  obtain ⟨hne, huniv⟩ := h𝓑.1 b hb
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 : 0 < b.card := Finset.card_pos.mpr hne
  have h2 : b.card < p := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr huniv)
    simpa using this
  exact absurd (Nat.le_of_dvd h1 h) (by omega)

lemma rv_tree (r : Fin d' × Fin d' → ZMod p) {e : MPos} (he : TreeT e) : rv r e = 0 := by
  rw [rv, dif_neg]
  rintro ⟨h1, h2⟩
  rcases he with he | he
  · exact h1 he
  · exact h2 he

lemma card_arrAR (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) :
    ∑ e, (arrAR a r e).card = ∑ e, (a e).card :=
  Finset.sum_congr rfl fun e _ => card_translate _ _

open Classical in
theorem sum_arrAR {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (f : (MPos → Finset (Fin p)) → ZMod p) :
    ∑ A ∈ univ.filter (fun A : MPos → Finset (Fin p) => (∀ e, TreeT e → A e ∈ 𝓑) ∧
        ∀ e, ¬ TreeT e → IsNonconst p (A e)), f A =
      ∑ a ∈ Fintype.piFinset (fun _ : MPos => 𝓑), ∑ r : Fin d' × Fin d' → ZMod p, f (arrAR a r) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => arrAR x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun A hA => ?_)
    (fun x _ => rfl)
  · rw [Finset.mem_product, Fintype.mem_piFinset] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_, fun e _ => ?_⟩
    · rw [arrAR, rv_tree _ he, map_zero, translate_zero]; exact hx.1 e
    · exact isNonconst_translate (h𝓑.1 _ (hx.1 e)) _
  · rw [Finset.mem_product, Fintype.mem_piFinset] at hx hy
    have hpt : ∀ e, x.1 e = y.1 e ∧ (ZMod.finEquiv p).symm (rv x.2 e) = (ZMod.finEquiv p).symm (rv y.2 e) :=
      fun e => reps_translate_inj h𝓑 (hx.1 e) (hy.1 e) (congrFun hxy e)
    refine Prod.ext (funext fun e => (hpt e).1) (funext fun u => ?_)
    have h := (hpt (u.1.succ, u.2.succ)).2
    have hU : (u.1.succ, u.2.succ).1 ≠ 0 ∧ (u.1.succ, u.2.succ).2 ≠ 0 := ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩
    rw [rv, rv, dif_pos hU, dif_pos hU] at h
    have := (ZMod.finEquiv p).symm.injective h
    simpa [uIdx] using this
  · rw [Finset.mem_filter] at hA
    have hNC : ∀ e, IsNonconst p (A e) := by
      intro e
      by_cases he : TreeT e
      · exact h𝓑.1 _ (hA.2.1 e he)
      · exact hA.2.2 e he
    choose b hb using fun e => (h𝓑.2 (A e) (hNC e)).exists
    choose c hc using fun e => (hb e).2
    have hA' : ∀ e, A e = translate (b e) (-c e) := by
      intro e
      rw [hc e, translate_translate, add_neg_cancel, translate_zero]
    set a : MPos → Finset (Fin p) := fun e => if TreeT e then A e else b e
    set r : Fin d' × Fin d' → ZMod p := fun u => ZMod.finEquiv p (-c (u.1.succ, u.2.succ))
    refine ⟨(a, r), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun e => ?_, Finset.mem_univ _⟩, ?_⟩
    · simp only [a]
      split_ifs with he
      · exact hA.2.1 e he
      · exact (hb e).1
    · funext e
      simp only [arrAR]
      by_cases he : TreeT e
      · rw [rv_tree _ he, map_zero, translate_zero]
        simp [a, he]
      · have hU : e.1 ≠ 0 ∧ e.2 ≠ 0 := by
          simp only [TreeT, not_or] at he; exact he
        rw [rv, dif_pos hU]
        simp only [a, he, if_false, r, uIdx, Fin.succ_pred, RingEquiv.symm_apply_apply]
        exact (hA' e).symm

/-- **Theorem 4.6.** -/
theorem doubleStar (H : SecHyp d' p) (hd2 : 2 ≤ d') : DoubleStarStatement p d' := by
  classical
  refine ⟨prop43 H.hd2 H.hde H.hdp, fun 𝓑 h𝓑 => ?_⟩
  obtain ⟨𝓜, h𝓜⟩ := exists_profReps (p := p) (N := (d' + 1) * p)
  rw [D_double_star H hd2 h𝓑 h𝓜, sum_arrAR h𝓑]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Fintype.mem_piFinset] at ha
  rw [phaseFAt, phaseF, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fA, card_arrAR, bridge _ a (fun e => card_ne_zero_of_reps h𝓑 (ha e)) r]
  simp only [binWeight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc]
  rfl

/-- `DoubleStarStatement p 3` for every prime `p ≥ 7` (Theorem 4.6 at `d = 4`). -/
theorem doubleStar_four (hp7 : 7 ≤ p) : DoubleStarStatement p 3 :=
  doubleStar ⟨by norm_num, by decide, by omega⟩ (by norm_num)

end AlonTarsiFourP
