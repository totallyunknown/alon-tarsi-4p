/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.TranslationSum

/-!
# The binary double star formula

`D_(dp)/p^(e_d) ≡ -∑_A (-1)^|A| eval_A(projP (H'(σZ)))` modulo `p` (`D_double_star`), with `H' = ofMoments(H^M)`,
the sum over the binary arrays with seeds in `𝓑` on the double star `𝖳` (row `0` and column `0`) and nonconstant
seeds on `𝖴`. This combines `D_array`, the normalisation of the seed at `(1, 0)` (`sum_norm_row1`), `𝒯 G_𝓜 = -H`
(`trans_Gm`), the vanishing of the `p`-th powers (`sum_truncIdeal`) and of the constant seeds (`eval_full_zero`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [hp : Fact p.Prime]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

lemma eval_empty_zero (A : MPos → Finset (Fin p)) {e : MPos} (he : A e = ∅) (P : SeedQ d' p) :
    eval (seedPtB A) (projP (fun _ => True) P) = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [projP_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [projP_monomial]
  split_ifs with h
  · rw [eval_seedPtB_monomial, if_neg]
    intro hall
    have hdeg := h e trivial
    rw [posDeg_eq] at hdeg
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun s => m (e, s))
      (by rw [hdeg]; exact hp.out.ne_zero)
    have := hall (e, s) hs
    rw [he] at this
    exact Finset.notMem_empty _ this
  · simp

lemma rename_truncIdeal (f : Fin p → Fin p) :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, rename f F ∈ truncIdeal (Fin p) (ZMod p) p := by
  intro F hF
  have : Ideal.map (rename f : MvPolynomial (Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin p) (ZMod p))
      (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin p) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show (rename f) (X i ^ p) ∈ _
    rw [map_pow, rename_X]
    exact Ideal.subset_span ⟨f i, rfl⟩
  exact this (Ideal.mem_map_of_mem _ hF)

lemma sub_ofMoments_trunc_mem (F : MvPolynomial (Fin p) (ZMod p)) :
    F - ofMoments p (trunc p (toMoments p F)) ∈ truncIdeal (Fin p) (ZMod p) p := by
  have h := ofMoments_truncIdeal (p := p) _ (trunc_sub_mem (toMoments p F))
  rw [map_sub, ofMoments_toMoments] at h
  have := (truncIdeal (Fin p) (ZMod p) p).neg_mem h
  rwa [neg_sub] at this

lemma fA_sub_of_mem (F : MPos → Prop) (C : (MPos → Finset (Fin p)) → Prop) [DecidablePred C]
    (hC : ∀ A A', (∀ e, ¬ F e → A e = A' e) → (C A ↔ C A'))
    (hF : ∀ σ : Equiv.Perm (Fin (d' + 1)), ∃ i, F (σ i, i)) {G G' : MvPolynomial (Fin p) (ZMod p)}
    (h : G - G' ∈ truncIdeal (Fin p) (ZMod p) p) :
    ∑ A ∈ univ.filter C, fA (d' := d') G A = ∑ A ∈ univ.filter C, fA (d' := d') G' A := by
  have h0 := sum_truncIdeal (d' := d') F C hC hF h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← h0]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show G = G' + (G - G') by ring, fA_add, fA, fA]
  ring

/-- The double star `𝖳`: row `0` and column `0`. -/
def TreeT (e : MPos) : Prop := e.1 = 0 ∨ e.2 = 0

lemma nonconst_or (a : Finset (Fin p)) : ¬ IsNonconst p a → a = ∅ ∨ a = univ := by
  intro h
  simp only [IsNonconst, not_and_or, Finset.not_nonempty_iff_eq_empty, not_not] at h
  exact h

lemma fA_const_zero {G : MvPolynomial (Fin p) (ZMod p)} (hG : IsReduced p G) (A : MPos → Finset (Fin p)) {e : MPos}
    (he : ¬ IsNonconst p (A e)) : fA (d' := d') (ofMoments p G) A = 0 := by
  rw [fA]
  rcases nonconst_or _ he with h | h
  · rw [eval_empty_zero A h, mul_zero]
  · rw [eval_full_zero (fun m hm i => hG m hm i) A h, mul_zero]

lemma xrowInv_eq_zero (hd : 1 ≤ d') {r : Fin (d' + 1)} (hr : r ≠ 1) : xrowInv hd r = ⟨0, hd⟩ ↔ r = 0 := by
  have h1 : ((1 : Fin (d' + 1)) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hr' : (r : ℕ) ≠ 1 := fun h => hr (Fin.ext (by rw [h, h1]))
  simp only [xrowInv, Fin.ext_iff, Fin.val_zero]
  split_ifs with h <;> omega

lemma one_ne_zero_fin (hd : 1 ≤ d') : (1 : Fin (d' + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma succAbove_one_zero (hd : 1 ≤ d') : (1 : Fin (d' + 1)).succAbove ⟨0, hd⟩ = 0 := by
  have h1 : ((1 : Fin (d' + 1)) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc, h1]; simp)]
  rfl

lemma C2_iff (hd : 1 ≤ d') (𝓑 : Finset (Finset (Fin p))) (A : MPos → Finset (Fin p)) :
    (InB 𝓑 hd (arrX A) ∧ A (1, 0) ∈ 𝓑) ↔ ∀ e, TreeT e → A e ∈ 𝓑 := by
  constructor
  · rintro ⟨h1, h2⟩ ⟨r, j⟩ he
    by_cases hr : r = 1
    · subst hr
      rcases he with he | he
      · exact absurd he (one_ne_zero_fin hd)
      · simp only at he; subst he; exact h2
    · have := h1 (xrowInv hd r, j) (by
        rcases he with he | he
        · right; simp only at he ⊢; exact (xrowInv_eq_zero hd hr).mpr he
        · left; exact he)
      simpa [arrX, succAbove_one_xrowInv hd hr] using this
  · intro h
    refine ⟨fun b hb => h _ ?_, h _ (Or.inr rfl)⟩
    rcases hb with hb | hb
    · right; exact hb
    · left
      simp only at hb ⊢
      rw [hb]
      exact succAbove_one_zero hd

open Classical in
/-- **The binary double star formula.** -/
theorem D_double_star (H : SecHyp d' p) (hd2 : 2 ≤ d') {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑)
    {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜) :
    ((D ((d' + 1) * p) / (p : ℤ) ^ eExp (d' + 1) : ℤ) : ZMod p) =
      -∑ A ∈ univ.filter (fun A : MPos → Finset (Fin p) => (∀ e, TreeT e → A e ∈ 𝓑) ∧
        ∀ e, ¬ TreeT e → IsNonconst p (A e)), fA (ofMoments p (Hmom p ((d' + 1) * p))) A := by
  have hd : 1 ≤ d' := by omega
  set Gm' := ofMoments p (trunc p (toMoments p (Gm 𝓜)))
  set H' := ofMoments p (Hmom p ((d' + 1) * p))
  -- step 1: `D_array`
  rw [D_array H h𝓑 hd h𝓜]
  rw [← Finset.sum_filter]
  change ∑ A ∈ univ.filter (fun A => InB 𝓑 hd (arrX A)), fA (Gm 𝓜) A = _
  -- step 2: seed form to moment form
  have hF1 : ∀ σ : Equiv.Perm (Fin (d' + 1)), ∃ i, (fun e : MPos => e.1 = 1 ∨ (e.1 ≠ 0 ∧ e.2 ≠ 0)) (σ i, i) :=
    fun σ => ⟨σ.symm 1, Or.inl (by simp)⟩
  have hC1 : ∀ A A' : MPos → Finset (Fin p), (∀ e, ¬ (e.1 = 1 ∨ (e.1 ≠ 0 ∧ e.2 ≠ 0)) → A e = A' e) →
      (InB 𝓑 hd (arrX A) ↔ InB 𝓑 hd (arrX A')) := by
    intro A A' hAA
    refine forall_congr' fun b => imp_congr_right fun hb => ?_
    simp only [arrX]
    rw [hAA _ ?_]
    rintro (h | ⟨h1, h2⟩)
    · exact succAbove_one_ne hd b.1 h
    · rcases hb with hb | hb
      · exact h2 hb
      · apply h1; simp only; rw [hb]; exact succAbove_one_zero hd
  rw [fA_sub_of_mem _ _ hC1 hF1 (sub_ofMoments_trunc_mem (Gm 𝓜))]
  -- step 3: normalisation of the seed at `(1, 0)`
  have hCrow : ∀ A A' : MPos → Finset (Fin p), (∀ e, e.1 ≠ 1 → A e = A' e) →
      (InB 𝓑 hd (arrX A) ↔ InB 𝓑 hd (arrX A')) := by
    intro A A' hAA
    have : arrX A = arrX A' := by
      funext b; exact hAA _ (succAbove_one_ne hd b.1)
    rw [this]
  rw [sum_norm_row1 h𝓑 (fun A => InB 𝓑 hd (arrX A)) hCrow Gm']
  have hconst : ∑ A ∈ univ.filter (fun A : MPos → Finset (Fin p) => InB 𝓑 hd (arrX A) ∧ ¬ IsNonconst p (A (1, 0))),
      fA (d' := d') Gm' A = 0 :=
    Finset.sum_eq_zero fun A hA => fA_const_zero (isReduced_trunc _) A (Finset.mem_filter.mp hA).2.2
  rw [hconst, add_zero]
  -- step 4: `𝒯 G_𝓜 = -H`
  rw [Finset.filter_congr (fun A _ => C2_iff hd 𝓑 A)]
  have hmem : (∑ c : Fin p, rename (fun t => t - c) Gm') - (-H') ∈ truncIdeal (Fin p) (ZMod p) p := by
    have h1 : (∑ c : Fin p, rename (fun t => t - c) Gm') - ∑ c : Fin p, rename (fun t => t - c) (Gm 𝓜) ∈
        truncIdeal (Fin p) (ZMod p) p := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun c _ => ?_
      rw [← map_sub]
      refine rename_truncIdeal _ _ ?_
      have := (truncIdeal (Fin p) (ZMod p) p).neg_mem (sub_ofMoments_trunc_mem (Gm 𝓜))
      rwa [neg_sub] at this
    have h3 := sub_ofMoments_trunc_mem (AlonTarsiFourP.H p ((d' + 1) * p))
    rw [trans_Gm H h𝓜] at h1
    have := (truncIdeal (Fin p) (ZMod p) p).sub_mem h1 h3
    have e : (∑ c : Fin p, rename (fun t => t - c) Gm') - -H' =
        ((∑ c : Fin p, rename (fun t => t - c) Gm') - -AlonTarsiFourP.H p ((d' + 1) * p)) -
          (AlonTarsiFourP.H p ((d' + 1) * p) - ofMoments p (trunc p (toMoments p (AlonTarsiFourP.H p ((d' + 1) * p))))) := by
      simp only [H', Hmom]; ring
    rw [e]; exact this
  have hF2 : ∀ σ : Equiv.Perm (Fin (d' + 1)), ∃ i, (fun e : MPos => ¬ TreeT e) (σ i, i) := by
    intro σ
    set i1 : Fin (d' + 1) := ⟨1, by omega⟩
    set i2 : Fin (d' + 1) := ⟨2, by omega⟩
    have hi1 : i1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [i1] at this
    have hi2 : i2 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [i2] at this
    by_cases h : σ i1 = 0
    · refine ⟨i2, ?_⟩
      have h12 : σ i2 ≠ 0 := by
        intro h'
        have := σ.injective (h.trans h'.symm)
        have := congrArg Fin.val this
        simp [i1, i2] at this
      simp only [TreeT, not_or]; exact ⟨h12, hi2⟩
    · exact ⟨i1, by simp only [TreeT, not_or]; exact ⟨h, hi1⟩⟩
  have hC2 : ∀ A A' : MPos → Finset (Fin p), (∀ e, ¬ ¬ TreeT e → A e = A' e) →
      ((∀ e, TreeT e → A e ∈ 𝓑) ↔ ∀ e, TreeT e → A' e ∈ 𝓑) := by
    intro A A' hAA
    exact forall_congr' fun e => imp_congr_right fun he => by rw [hAA e (not_not.mpr he)]
  rw [fA_sub_of_mem _ _ hC2 hF2 hmem]
  simp only [fA_neg, Finset.sum_neg_distrib]
  rw [neg_inj]
  -- step 5: constant seeds on `𝖴`
  symm
  refine Finset.sum_subset (fun A hA => ?_) (fun A hA hA' => ?_)
  · rw [Finset.mem_filter] at hA ⊢; exact ⟨hA.1, hA.2.1⟩
  · rw [Finset.mem_filter] at hA hA'
    have : ∃ e, ¬ TreeT e ∧ ¬ IsNonconst p (A e) := by
      by_contra hne
      push Not at hne
      exact hA' ⟨Finset.mem_univ _, hA.2, hne⟩
    obtain ⟨e, -, he⟩ := this
    exact fA_const_zero (isReduced_trunc _) A he

end AlonTarsiFourP
