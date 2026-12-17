/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SupportSums

/-!
# Theorem 3.17 (a)

**`sharp_a`**: for odd `p`, `db < s ≤ (d + 1) b` with `d ≤ b`, and every set `S` of `d + 1` positions, there is a
profile `m` with support `S`, all entries less than `p` and border `s` such that `h_s(m) ≠ 0`, that is
`v_p(G_s(C(m))) = B_p(s)`.

## Proof

Write `s = db + r`. If `r ≥ d`, the support sum of Corollary 3.19 is `ε_d r!/d! ≠ 0` (`epsilon_ne_zero`). If `r < d`,
then `s = dp - a` with `1 ≤ a ≤ d - 1`. By Corollary 3.16 (b) `H_s ≠ 0`, since `∂_(Y_b)^(d-a)` of it is a nonzero
multiple of `H_(db) ≠ 0` (`Hmom_ne_zero_sub`). The lexicographically smallest monomial of `H_s` lives on
`Y_0, ..., Y_d` (`lexMin_gen`, the first part of the proof of Proposition 3.2 with the degree `s`), so the
restriction of `H_s` to the seeds supported on `S` is nonzero (as in Corollary 3.3), and its monomials are the
profiles with support in `S`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `ε_d ≠ 0` -/

lemma epsilon_ne_zero {d : ℕ} (hd : d < p) : (epsilon d : ZMod p) ≠ 0 := by
  set P : ℕ := ∏ i ∈ range d, (i + 1) * d.choose (i + 1)
  set sfac : ℕ := ∏ j ∈ range d, Nat.factorial j
  have hsf : 0 < sfac := prod_pos fun j _ => Nat.factorial_pos j
  have h1 : d ! ^ d / sfac ^ 2 = P := by
    rw [factorial_pow_eq, Nat.mul_div_cancel _ (pow_pos hsf 2)]
  have hP : (P : ZMod p) ≠ 0 := by
    intro h
    have h2 := factorial_pow_eq d
    have : ((d ! ^ d : ℕ) : ZMod p) = 0 := by rw [h2, Nat.cast_mul, h, zero_mul]
    rw [Nat.cast_pow] at this
    exact factorial_ne_zero_zmod hd (pow_eq_zero_iff (n := d) (by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp at this
      · omega) |>.1 this)
  rw [epsilon, h1]
  push_cast
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hP

/-! ## The lexicographically smallest monomial of `H_s` -/

lemma eqAt_zero_gen {F : MvPolynomial (Fin p) (ZMod p)}
    (hlow : ∀ k, 1 ≤ k → k ≤ p - 1 → trunc p (lowering p k F) = 0) (β : Fin p → ℕ) : EqAt F β 0 := by
  intro j hj γ hγ _
  by_cases hjp : j ≤ p - 1
  · have h := congrArg (fun G : MvPolynomial (Fin p) (ZMod p) => G.coeff (toExp γ)) (hlow j hj hjp)
    have h' : (lowering p j F).coeff (toExp γ) = 0 := by
      have hr : IsReducedExp p (toExp γ) := fun t => hγ t
      simp only [coeff_trunc, if_pos hr] at h
      exact h
    rw [coeff_lowering j hj] at h'
    exact h'
  · refine sum_eq_zero fun i _ => ?_
    rw [dif_neg (by have := i.2; omega)]

/-- **The lexicographically smallest monomial** of a reduced form of degree `s` satisfying the lowering equations:
if `s + 2b < (d + 2) p`, it only involves `Y_0, ..., Y_d`. -/
theorem lexMin_gen {s d : ℕ} {F : MvPolynomial (Fin p) (ZMod p)} (hhom : F.IsHomogeneous s) (hred0 : IsReduced p F)
    (hlow : ∀ k, 1 ≤ k → k ≤ p - 1 → trunc p (lowering p k F) = 0) (hF0 : F ≠ 0) (hs1 : 1 ≤ s)
    (hs : s + 2 * (p - 1) < (d + 2) * p) :
    ∃ β : Fin p → ℕ, cf F β ≠ 0 ∧ (∀ e, cf F e ≠ 0 → toLex β ≤ toLex e) ∧ (∀ t : Fin p, d < (t : ℕ) → β t = 0) := by
  classical
  have hne : (F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ)).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨β, hβs, hβmin⟩ := (F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ)).exists_min_image toLex hne
  have hmem : ∀ e, cf F e ≠ 0 → e ∈ F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ) := fun e he =>
    Finset.mem_image.2 ⟨toExp e, MvPolynomial.mem_support_iff.2 he, rfl⟩
  have hβ : cf F β ≠ 0 := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hβs
    have : toExp ⇑m = m := by ext; rfl
    rw [cf, this]; exact MvPolynomial.mem_support_iff.1 hm
  have hlex : ∀ e, cf F e ≠ 0 → toLex β ≤ toLex e := fun e he => hβmin e (hmem e he)
  have hred : ∀ e, cf F e ≠ 0 → ∀ t, e t < p := fun e he t =>
    hred0 (toExp e) (MvPolynomial.mem_support_iff.2 he) t
  have hav := avail hβ hlex hred p 0 p (by omega) le_rfl (eqAt_zero_gen hlow β)
    (fun e _ _ t _ ht => absurd t.2 (by omega))
  have hdeg : ∑ t ∈ range p, extN β t = s := by
    rw [← sum_fin_eq_range]
    have := hhom hβ
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum_fintype]
  have hext_lt : ∀ t, extN β t < p := fun t => by
    unfold extN; split_ifs with h
    · exact hred β hβ _
    · exact hp.out.pos
  have hpos : ∃ t < p, 0 < extN β t := by
    by_contra h; push Not at h
    have : ∑ t ∈ range p, extN β t = 0 := sum_eq_zero fun t ht => by have := h t (mem_range.1 ht); omega
    omega
  set K := Nat.findGreatest (fun t => 0 < extN β t) (p - 1)
  have hKspec : 0 < extN β K := by
    obtain ⟨t, htp, ht⟩ := hpos
    exact Nat.findGreatest_spec (P := fun t => 0 < extN β t) (by omega : t ≤ p - 1) ht
  have hKp : K < p := by
    have := Nat.findGreatest_le (P := fun t => 0 < extN β t) (p - 1); omega
  have hKmax : ∀ t, K < t → extN β t = 0 := by
    intro t ht
    by_contra h
    by_cases htp : t ≤ p - 1
    · exact Nat.findGreatest_is_greatest ht htp (Nat.pos_of_ne_zero h)
    · simp [extN, show ¬ t < p by omega] at h
  have hKav := hav ⟨K, hKp⟩ (Nat.zero_le _) (by simpa [extN, hKp] using hKspec)
  simp only [Nat.Ico_zero_eq_range, zero_add] at hKav
  have hdegK : ∑ t ∈ range (K + 1), extN β t = s := by
    rw [← hdeg, ← Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ p)]
    rw [sum_eq_zero (s := Finset.Ico (K + 1) p) fun t ht => hKmax t (by simp at ht; omega), add_zero]
  have hcompl : ∑ t ∈ range (K + 1), (p - extN β t) = (K + 1) * p - s := by
    rw [Finset.sum_tsub_distrib _ fun t _ => (hext_lt t).le, hdegK, sum_const, card_range, smul_eq_mul]
  have hsplit : ∑ t ∈ range (K + 1), (p - extN β t) = ∑ t ∈ range K, (p - extN β t) + (p - extN β K) :=
    sum_range_succ _ _
  have hsle : s ≤ (K + 1) * p := by
    rw [← hdegK]
    calc ∑ t ∈ range (K + 1), extN β t ≤ ∑ _t ∈ range (K + 1), p := sum_le_sum fun t _ => (hext_lt t).le
      _ = (K + 1) * p := by rw [sum_const, card_range, smul_eq_mul]
  have hK : (K + 1) * p < (d + 2) * p := by omega
  have hKd : K ≤ d := by
    have := Nat.lt_of_mul_lt_mul_right hK
    omega
  refine ⟨β, hβ, hlex, fun t ht => ?_⟩
  have := hKmax t (by omega); simpa [extN, t.2] using this

/-! ## `H_s ≠ 0` -/

lemma Hmom_ne_zero_of {s : ℕ} {m : Fin p → ℕ} (hm : m ∈ profiles p s) (hh : hcoef p s m ≠ 0) : Hmom p s ≠ 0 := by
  intro h0
  have h1 : trunc p (ofMoments p (Hmom p s)) = trunc p (H p s) := by
    have := ofMoments_Hmom_sub (p := p) s
    rw [mem_truncIdeal_iff, map_sub, sub_eq_zero] at this
    exact this
  rw [h0, map_zero, map_zero] at h1
  have hH : trunc p (H p s) = H p s := by
    ext μ
    rw [coeff_trunc]
    split_ifs with hr
    · rfl
    · exact (coeff_H_of_not_reduced s hr).symm
  rw [hH] at h1
  have := congrArg (fun F : MvPolynomial (Fin p) (ZMod p) => F.coeff (toExp m)) h1
  simp only [MvPolynomial.coeff_zero] at this
  rw [coeff_H, if_pos (show ⇑(toExp m) ∈ profiles p s from hm)] at this
  have hne : (∏ j, ((((toExp m) j)! : ℕ) : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
    factorial_ne_zero_zmod (mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hm).1 j))
  rcases mul_eq_zero.1 this.symm with h | h
  · exact hh h
  · exact inv_ne_zero hne h

lemma exists_card_eq (d : ℕ) (hd : d ≤ p) : ∃ S : Finset (Fin p), S.card = d :=
  ⟨univ.filter fun i : Fin p => (i : ℕ) < d, by
    rw [show (univ.filter fun i : Fin p => (i : ℕ) < d) = (range d).attachFin (fun i hi => by
      have := mem_range.1 hi; omega) by ext i; simp, card_attachFin, card_range]⟩

lemma trunc_iterate_trunc_der
    (δ : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p))) (n : ℕ)
    (F : MvPolynomial (Fin p) (ZMod p)) : trunc p ((⇑δ)^[n] (trunc p F)) = trunc p ((⇑δ)^[n] F) := by
  induction n generalizing F with
  | zero => simp [trunc_trunc]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← trunc_derivation_trunc, ih,
      trunc_derivation_trunc]

/-- For `1 ≤ a ≤ d < p`, `H_(dp-a) ≠ 0`. -/
lemma Hmom_ne_zero_sub (hp2 : p ≠ 2) {d a : ℕ} (hd : d < p) (ha1 : 1 ≤ a) (had : a ≤ d) :
    Hmom p (d * p - a) ≠ 0 := by
  intro h0
  have hd1 : 1 ≤ d := le_trans ha1 had
  -- `H_(db) ≠ 0`
  obtain ⟨S, hS⟩ := exists_card_eq (p := p) (d - 1 + 1) (by omega)
  have hdb : d * p - d = (d - 1) * (p - 1) + (p - 1) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (d' + 1) * p = d' * p + p := by ring
    rw [Nat.mul_sub_one]
    have : d' ≤ d' * p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsum := supportSums_ge hp2 (p := p) (s := d * p - d) (d := d - 1) (r := p - 1) (by omega)
    (by have := hp.out.two_le; omega) le_rfl (by omega) hdb S hS
  have hf1 : ((p - 1) ! : ZMod p) ≠ 0 := by exact_mod_cast factorial_ne_zero_zmod (p := p) (show p - 1 < p by omega)
  have hf2 : (((d - 1) ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hne : (epsilon (d - 1) : ZMod p) * ((p - 1) ! : ZMod p) * (((d - 1) ! : ℕ) : ZMod p)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (epsilon_ne_zero (by omega)) hf1) (inv_ne_zero hf2)
  rw [← hsum] at hne
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hH := Hmom_ne_zero_of (mem_filter.1 hm).1 hmne
  apply hH
  -- `∂^d H_dp = (-d)^d H_(db)` and `∂^d H_dp = ∂^(d-a) ∂^a H_dp ≡ 0`
  have hb1 := borders_b hp2 hd had
  have hb2 := borders_b hp2 hd (le_refl d)
  rw [h0, mul_zero] at hb1
  have h3 : trunc p ((⇑(pderiv (itop p)))^[d] (Hmom p (d * p))) = 0 := by
    have e : (⇑(pderiv (itop p)))^[d] (Hmom p (d * p)) =
        (⇑(pderiv (itop p)))^[d - a] ((⇑(pderiv (itop p)))^[a] (Hmom p (d * p))) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel had]
    rw [e, ← trunc_iterate_trunc_der, hb1, Function.iterate_fixed (map_zero _), map_zero]
  rw [hb2] at h3
  have hc : ((-(d : ZMod p)) ^ d) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (natCast_ne_zero_of_lt (p := p) hd1 hd))
  have := congrArg (fun F => C (((-(d : ZMod p)) ^ d)⁻¹) * F) h3
  simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at this
  exact this

/-! ## Theorem 3.17 (a) -/

/-- **Theorem 3.17 (a).** For odd `p`, `d ≤ b` and `db < s ≤ (d + 1) b`, every set `S` of `d + 1` positions is the
support of a profile `m` with border `s`, entries less than `p` and `h_s(m) ≠ 0`. -/
theorem sharp_a (hp2 : p ≠ 2) {s d : ℕ} (hd : d ≤ p - 1) (hlo : d * (p - 1) < s) (hhi : s ≤ (d + 1) * (p - 1))
    (S : Finset (Fin p)) (hS : S.card = d + 1) :
    ∃ m ∈ profiles p s, seedSupport m = S ∧ hcoef p s m ≠ 0 := by
  classical
  have hp1 := hp.out.one_lt
  set r := s - d * (p - 1) with hr
  have hs : s = d * (p - 1) + r := by omega
  have hr1 : 1 ≤ r := by omega
  have hrb : r ≤ p - 1 := by rw [Nat.succ_mul] at hhi; omega
  by_cases hdr : d ≤ r
  · have hsum := supportSums_ge hp2 hd hr1 hrb hdr hs S hS
    have hf1 : (r ! : ZMod p) ≠ 0 := by exact_mod_cast factorial_ne_zero_zmod (p := p) (show r < p by omega)
    have hf2 : ((d ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
    have hne : (epsilon d : ZMod p) * (r ! : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (epsilon_ne_zero (by omega)) hf1) (inv_ne_zero hf2)
    rw [← hsum] at hne
    obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨m, (mem_filter.1 hm).1, (mem_filter.1 hm).2, hmne⟩
  · push Not at hdr
    set a := d - r
    have hdp : d * p = d * (p - 1) + d := by
      rw [Nat.mul_sub_one]; have : d ≤ d * p := Nat.le_mul_of_pos_right _ (by omega); omega
    have hs' : s = d * p - a := by omega
    have hF0 : Hmom p s ≠ 0 := by rw [hs']; exact Hmom_ne_zero_sub hp2 (by omega) (by omega) (by omega)
    have hsb : s ≤ (p - 1) * p := by
      have : (d + 1) * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ (by omega)
      rw [mul_comm p] at this; omega
    have hdp' : d + 1 ≤ p := by omega
    obtain ⟨β, hβ, hlex, hβd⟩ := lexMin_gen (d := d) (isHomogeneous_Hmom s) (isReduced_trunc _) (lowering_H hsb) hF0
      (by omega) (by
        have : (d + 2) * p = d * p + 2 * p := by ring
        omega)
    have hβred : ∀ t, β t < p := fun t => isReduced_trunc (p := p) (toMoments p (H p s)) (toExp β)
      (MvPolynomial.mem_support_iff.2 hβ) t
    have hcoef := coeff_Phi_lexMin hS hdp' hlex hβd
    -- if no profile with support in `S` has a nonzero coefficient, the restriction vanishes
    by_contra hno
    push Not at hno
    have hres : restrictSeeds p S (H p s) = 0 := by
      rw [H, map_sum]
      refine sum_eq_zero fun m hm => ?_
      rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, divMonomial, restrictSeeds_monomial]
      split_ifs with hsupp
      · have hsub : seedSupport m ⊆ S := fun j hj => by
          by_contra hjS; exact (mem_filter.1 hj).2 (hsupp j hjS)
        have heq : seedSupport m = S := by
          have := filter_support_subset_eq hS (s := s) (by omega)
          have h1 : m ∈ (profiles p s).filter (fun m => seedSupport m ⊆ S) := mem_filter.2 ⟨hm, hsub⟩
          rw [this] at h1
          exact (mem_filter.1 h1).2
        rw [hno m hm heq, map_zero, zero_mul]
      · rw [mul_zero]
    have hmem : restrictSeeds p S (ofMoments p (Hmom p s)) ∈ truncIdeal (Fin p) (ZMod p) p := by
      have := restrictSeeds_truncIdeal S _ (ofMoments_Hmom_sub (p := p) s)
      rwa [map_sub, hres, sub_zero] at this
    have h1 := Lmap_truncIdeal hS _ hmem
    rw [mem_truncIdeal_iff_gen] at h1
    have hPhi : Phi hS (Hmom p s) = Lmap hS (restrictSeeds p S (ofMoments p (Hmom p s))) := by
      simp only [Phi, AlgHom.comp_apply]
    have hred' : IsReducedExp p (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hdp' k)) :=
      fun k => hβred _
    have h2 := congrArg (fun G : MvPolynomial (Fin (d + 1)) (ZMod p) =>
      G.coeff (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hdp' k))) h1
    simp only [coeff_trunc, if_pos hred'] at h2
    rw [← hPhi, hcoef] at h2
    exact hβ (by simpa using h2)

end AlonTarsiFourP
