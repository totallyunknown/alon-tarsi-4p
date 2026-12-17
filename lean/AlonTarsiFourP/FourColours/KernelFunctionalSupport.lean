/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.IndexMoments
import AlonTarsiFourP.FourColours.KernelFunctional

/-!
# Theorem 6.7, second form

**`thm67_second`**: for `p ≥ 7`, `G ∈ 𝒦_4` and every set `S ⊂ 𝔽_p` with five elements,

  `ℱ_G = (c_p/24) ∑_(supp m = S, μ(m) = 0) m! [x^m] G`,

the sum over the profiles with border `4p` and all entries less than `p`, and `[x^m] G` the coefficient of `G` in the
seed variables. With the first form `ℱ_G = c_p L(G)` (`thm67`) it remains to show `L(G) = (1/24) ∑ ...`
(`LF_eq_sum`):

* `L(G)` is the coefficient of `Y_0^4 Y_1^b ⋯ Y_4^b` in `π_0 G`, `π_0 = 1 - (R + T)^b` (`LF_eq_piM`).
* `π_0 G` has weights at most `10b` (`wtLE_piM_kernel`): on a basis form `𝒫_l` the words of `(R + T)^b` containing
  `T` do not raise the weight, and `R^b 𝒫_l` either has weight at most `10b` or vanishes, since
  `R^(k) 𝒫_l = c Π` for `∑ l_i = 10 + k` (equation (3.5)) and `R Π = 0`.
* Hence the top coefficient of `Y_0^(b-4) π_0 G` on `S` is `L(G)` (`coeff_restrict_top`), and in the seed variables
  it is `(1/24) ∑_(supp m = S, μ(m) = 0) m! [x^m] G` (`coeff_restrict_profiles`, `piS_monomial`), as in the proof of
  Corollary 3.19 with `r = d = 4`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `π_0` and `L` -/

lemma piM_zero (F : MvPolynomial (Fin p) (ZMod p)) : piM p 0 F = F - (⇑(RT p))^[p - 1] F := by
  classical
  have hp1 := hp.out.one_lt
  rw [piM]
  congr 1
  rw [sum_eq_single (p - 1)]
  · simp
  · intro k hk hkb
    have : 0 < p - 1 - k := by have := mem_range.1 hk; omega
    rw [neg_zero, zero_pow this.ne', mul_zero, map_zero, zero_mul]
  · intro h; exact absurd (mem_range.2 (by omega)) h

lemma trunc_of_isReduced {F : MvPolynomial (Fin p) (ZMod p)} (hF : IsReduced p F) : trunc p F = F := by
  ext μ
  rw [coeff_trunc]
  split_ifs with h
  · rfl
  · by_contra hc
    exact h (hF μ (MvPolynomial.mem_support_iff.2 (Ne.symm hc)))

lemma LF_eq_piM {G : MvPolynomial (Fin p) (ZMod p)} (hG : IsReduced p G) :
    LF G = (trunc p (piM p 0 G)).coeff (topExp p 4) := by
  rw [LF, piM_zero, map_sub, trunc_of_isReduced hG]

/-! ## Linearity of `π_0` -/

lemma derivation_iterate_add
    (δ : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p))) (k : ℕ)
    (F G : MvPolynomial (Fin p) (ZMod p)) : (⇑δ)^[k] (F + G) = (⇑δ)^[k] F + (⇑δ)^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma piM_add (a : ZMod p) (F G : MvPolynomial (Fin p) (ZMod p)) : piM p a (F + G) = piM p a F + piM p a G := by
  simp only [piM, derivation_iterate_add, mul_add, sum_add_distrib]
  ring

lemma piM_C_mul (a c : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) : piM p a (C c * F) = C c * piM p a F := by
  simp only [piM, iterate_C_mul, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => by ring

/-! ## The weights of `π_0 G` -/

lemma trunc_raising_iterate_Pi_eq_zero (hp7 : 7 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    trunc p ((⇑(raising p))^[j] (basisForm p (topIndex 4))) = 0 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, ← trunc_raising_iterate_trunc,
    trunc_raising_basisForm_top (by omega) (by omega), Function.iterate_fixed (map_zero _), map_zero]

lemma sum_basisIndex_ge {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) : 10 ≤ ∑ i, l i := by
  rw [basisIndex, mem_filter] at hl
  have h1 : ∀ i, 1 ≤ l i := fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 hl.1 i)).1
  have h2 := strictMono_ge l hl.2 h1
  calc 10 = ∑ i : Fin 4, ((i : ℕ) + 1) := by simp [Fin.sum_univ_four]
    _ ≤ ∑ i, l i := sum_le_sum fun i _ => h2 i

/-- `R^b 𝒫_l` has weight at most `10b` in the truncated ring. -/
lemma wtLE_raising_b (hp7 : 7 ≤ p) {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) :
    WtLE (10 * ((p : ℤ) - 1)) (trunc p ((⇑(raising p))^[p - 1] (basisForm p l))) := by
  have hw : WtLE ((10 * p - ∑ i, l i : ℕ) : ℤ) (basisForm p l) := wtLE_of_hom (basisForm_hom_weight hl)
  have hs10 := sum_basisIndex_ge hl
  have hle : ∀ i, l i ≤ p - 1 := fun i => (basisIndex_facts hl).1 i |>.2
  have hsum : ∑ i, l i ≤ 4 * (p - 1) := by
    calc ∑ i, l i ≤ ∑ _i : Fin 4, (p - 1) := sum_le_sum fun i _ => hle i
      _ = 4 * (p - 1) := by simp
  by_cases hbig : p - 1 + 10 ≤ ∑ i, l i
  · refine WtLE.trunc ((wtLE_raising_iterate hw (p - 1)).mono ?_)
    generalize ∑ i, l i = N at *
    push_cast [Nat.cast_sub (show N ≤ 10 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]
    omega
  · push Not at hbig
    set k := ∑ i, l i - 10 with hk
    have hsumk : ∑ i, l i = (4 + 1).choose 2 + k := by
      rw [show Nat.choose (4 + 1) 2 = 10 from rfl]; omega
    have hR := raisingPower (p := p) (by omega) (d := 4) (by omega) l k
      (fun i => (basisIndex_facts hl).1 i) hsumk (by omega)
    have e : (⇑(raising p))^[p - 1] (basisForm p l) =
        (⇑(raising p))^[p - 1 - k] ((⇑(raising p))^[k] (basisForm p l)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    rw [e, ← trunc_raising_iterate_trunc, hR, iterate_C_mul, ← smul_eq_C_mul, map_smul,
      trunc_raising_iterate_Pi_eq_zero hp7 (by omega), smul_zero]
    exact WtLE.zero _

lemma wtLE_piM_basis (hp7 : 7 ≤ p) {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) :
    WtLE (10 * ((p : ℤ) - 1)) (trunc p (piM p 0 (basisForm p l))) := by
  have hw : WtLE ((10 * p - ∑ i, l i : ℕ) : ℤ) (basisForm p l) := wtLE_of_hom (basisForm_hom_weight hl)
  have hs10 := sum_basisIndex_ge hl
  have hle : ∀ i, l i ≤ p - 1 := fun i => (basisIndex_facts hl).1 i |>.2
  have hsum : ∑ i, l i ≤ 4 * (p - 1) := by
    calc ∑ i, l i ≤ ∑ _i : Fin 4, (p - 1) := sum_le_sum fun i _ => hle i
      _ = 4 * (p - 1) := by simp
  have hw' : WtLE (10 * ((p : ℤ) - 1)) (basisForm p l) := hw.mono (by
    generalize ∑ i, l i = N at *
    push_cast [Nat.cast_sub (show N ≤ 10 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]; omega)
  have hsub := wtLE_rt_iterate_sub hw (p - 1) (by omega)
  rw [piM_zero, map_sub, trunc_basisForm']
  have e : trunc p ((⇑(RT p))^[p - 1] (basisForm p l)) = trunc p ((⇑(raising p))^[p - 1] (basisForm p l)) +
      trunc p ((⇑(raising p + opT p))^[p - 1] (basisForm p l) - (⇑(raising p))^[p - 1] (basisForm p l)) := by
    rw [← map_add, add_sub_cancel]
  rw [e]
  refine hw'.sub ((wtLE_raising_b hp7 hl).add (WtLE.trunc (hsub.mono ?_)))
  generalize ∑ i, l i = N at *
  push_cast [Nat.cast_sub (show N ≤ 10 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  omega

/-- **The weights of `π_0 G`** for `G ∈ 𝒦_4`. -/
theorem wtLE_piM_kernel (hp7 : 7 ≤ p) {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4) :
    WtLE (10 * ((p : ℤ) - 1)) (trunc p (piM p 0 G)) := by
  have hbasis := kernelBasis (p := p) (d := 4) (by norm_num) (by omega)
  rw [← hbasis.2] at hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact wtLE_piM_basis hp7 hl
  | zero =>
    have : piM p 0 (0 : MvPolynomial (Fin p) (ZMod p)) = 0 := by
      simp only [piM, Function.iterate_fixed (map_zero (RT p)), mul_zero, sum_const_zero, sub_zero]
    rw [this, map_zero]; exact WtLE.zero _
  | add x y _ _ hx hy => rw [piM_add, map_add]; exact hx.add hy
  | smul a x _ hx => rw [smul_eq_C_mul, piM_C_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]; exact wtLE_C_mul hx a

/-! ## The seed side -/

/-- A reduced homogeneous form of degree `s` as a profile form. -/
lemma eq_profile_form {s : ℕ} {F : MvPolynomial (Fin p) (ZMod p)} (hred : IsReduced p F) (hhom : F.IsHomogeneous s) :
    F = ∑ m ∈ profiles p s, C ((∏ j, (((m j)! : ℕ) : ZMod p)) * F.coeff (toExp m)) * divMonomial m := by
  classical
  ext μ
  rw [MvPolynomial.coeff_sum]
  simp only [divMonomial, MvPolynomial.coeff_C_mul, coeff_monomial]
  have hiff : ∀ m : Fin p → ℕ, toExp m = μ ↔ m = ⇑μ := fun m => by
    constructor
    · rintro rfl; rfl
    · rintro rfl; ext j; rfl
  simp only [if_congr (hiff _) rfl rfl, mul_ite, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · have hne : (∏ j, (((μ j)! : ℕ) : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
      factorial_ne_zero_zmod (mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 j))
    have : toExp ⇑μ = μ := by ext; rfl
    rw [this, mul_comm (∏ j, _), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · by_contra hc
    apply h
    have hμ := MvPolynomial.mem_support_iff.2 hc
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 (hred μ hμ j), ?_⟩
    have := hhom hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this

lemma piS_profile_form (a : ZMod p) (s : ℕ) (c : (Fin p → ℕ) → ZMod p) :
    piS p a (∑ m ∈ profiles p s, C (c m) * divMonomial m) =
      ∑ m ∈ profiles p s, C (if indexMoment m = a then c m else 0) * divMonomial m := by
  rw [piS_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [piS_C_mul, divMonomial, piS_monomial]
  have : muE (toExp m) = indexMoment m := rfl
  rw [this]
  split_ifs <;> simp

/-! ## Theorem 6.7, second form -/

/-- **`L(G) = (1/24) ∑_(supp m = S, μ(m) = 0) m! [x^m] G`** for `G ∈ 𝒦_4`. -/
theorem LF_eq_sum (hp7 : 7 ≤ p) {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4)
    (S : Finset (Fin p)) (hS : S.card = 5) :
    LF G = (24 : ZMod p)⁻¹ * ∑ m ∈ (profiles p (4 * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = 0),
      (∏ j, (((m j)! : ℕ) : ZMod p)) * (ofMoments p G).coeff (toExp m) := by
  classical
  have hp1 := hp.out.one_lt
  obtain ⟨hhom, hred, -⟩ := mem_kernelSpace_iff.1 hG
  set F := trunc p (ofMoments p G) with hF
  have hFred : IsReduced p F := isReduced_trunc _
  have hFhom : F.IsHomogeneous (4 * p) := isHomogeneous_trunc (isHomogeneous_ofMoments hhom)
  set c : (Fin p → ℕ) → ZMod p := fun m => (∏ j, (((m j)! : ℕ) : ZMod p)) * F.coeff (toExp m) with hc
  set k := p - 1 - 4 with hk
  have hks : k + 4 * p = (4 + 1) * (p - 1) := by omega
  -- the seed side
  have hseed := coeff_restrict_profiles hS hks (fun m => if indexMoment m = 0 then c m else 0)
  rw [← piS_profile_form, ← eq_profile_form hFred hFhom, filter_support_subset_eq hS (by omega), ← sum_filter,
    filter_filter] at hseed
  -- the moment side
  set Q := X (i0 p) ^ k * trunc p (piM p 0 G) with hQ
  have hwT := wtLE_piM_kernel hp7 hG
  have hwQ : WtLE (10 * ((p : ℤ) - 1)) Q := by
    have h1 : WtLE 0 (X (i0 p) ^ k : MvPolynomial (Fin p) (ZMod p)) := by
      rw [X_pow_eq_monomial]
      refine (wtLE_monomial _ _).mono ?_
      simp [Finsupp.weight_single, zw, i0]
    have := h1.mul hwT
    rwa [zero_add] at this
  have hQw : ∀ α ∈ Q.support, weight α ≤ (4 + 1).choose 2 * (p - 1) := fun α hα => by
    have := hwQ α hα
    rw [zw_weight_eq] at this
    rw [weight_eq_finsuppWeight, show Nat.choose (4 + 1) 2 = 10 from rfl]
    have h' : ((Finsupp.weight (momWeight p) α : ℕ) : ℤ) ≤ ((10 * (p - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; linarith
    exact_mod_cast h'
  have hmom := coeff_restrict_top hS (by omega) hQw
  have hQtop : Q.coeff (topM p 4) = LF G := by
    rw [hQ, X_pow_eq_monomial, coeff_monomial_mul', if_pos (by
        rw [Finsupp.single_le_iff]; simp only [topM, i0, Finsupp.coe_equivFunOnFinite_symm]; split_ifs <;> omega),
      one_mul, topM_sub (by omega), LF_eq_piM hred]
  rw [hQtop] at hmom
  -- the congruence
  have hcongr : (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k * piS p 0 F - ofMoments p Q ∈
      truncIdeal (Fin p) (ZMod p) p := by
    rw [hQ, map_mul, map_pow, ofMoments_X0, ← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    have e : piS p 0 F - ofMoments p (trunc p (piM p 0 G)) =
        piS p 0 (F - ofMoments p G) + ofMoments p (piM p 0 G - trunc p (piM p 0 G)) := by
      rw [piS_sub, map_sub, ofMoments_piM]; ring
    rw [e]
    refine Ideal.add_mem _ (piS_truncIdeal 0 ?_) (ofMoments_truncIdeal _ ?_)
    · rw [hF]; exact trunc_sub_mem _
    · rw [mem_truncIdeal_iff, map_sub, trunc_trunc, sub_self]
  rw [coeff_restrict_top_congr S hcongr, hmom] at hseed
  -- the sum
  have hsum : ∑ m ∈ (profiles p (4 * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = 0), c m =
      ∑ m ∈ (profiles p (4 * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = 0),
        (∏ j, (((m j)! : ℕ) : ZMod p)) * (ofMoments p G).coeff (toExp m) := by
    refine sum_congr rfl fun m hm => ?_
    have hmp : ∀ j, m j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1
      (mem_filter.1 (mem_filter.1 hm).1).1 j)
    show (∏ j, (((m j)! : ℕ) : ZMod p)) * F.coeff (toExp m) = _
    rw [hF, coeff_trunc, if_pos (show IsReducedExp p (toExp m) from fun j => hmp j)]
  rw [hsum] at hseed
  -- the constants: `(b-4)! (-1)^(4p+5) = 1/24`
  have hw := wilson_split (p := p) (m := 4) (by omega)
  rw [← hk] at hw
  have hu : ((-1 : ZMod p) ^ (4 * p + 4 + 1)) = -1 := by
    rw [pow_succ, show 4 * p + 4 = 2 * (2 * p + 2) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hu] at hseed
  have h24 : ((4 ! : ℕ) : ZMod p) = 24 := by norm_num [Nat.factorial]
  rw [h24] at hw
  have h24ne : (24 : ZMod p) ≠ 0 := by
    rw [← h24]; exact factorial_ne_zero_zmod (by omega)
  set A := ∑ m ∈ (profiles p (4 * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = 0),
    (∏ j, (((m j)! : ℕ) : ZMod p)) * (ofMoments p G).coeff (toExp m)
  set K := ((k ! : ℕ) : ZMod p)
  have hK : K = -(24 : ZMod p)⁻¹ := by
    have : (24 : ZMod p) * K = -1 := by rw [hw]; norm_num
    field_simp
    linear_combination this
  rw [hseed, hK]
  ring

/-- **Theorem 6.7, second form.** For `p ≥ 7`, `G ∈ 𝒦_4` and every set `S ⊂ 𝔽_p` with five elements,
`ℱ_G = (c_p/24) ∑_(supp m = S, μ(m) = 0) m! [x^m] G`, the sum over the profiles with border `4p` and all entries less
than `p`. -/
theorem thm67_second (hp7 : 7 ≤ p) {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4)
    (S : Finset (Fin p)) (hS : S.card = 5) :
    phaseF p 3 G = C (cp p * (24 : ZMod p)⁻¹ *
      ∑ m ∈ (profiles p (4 * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = 0),
        (∏ j, (((m j)! : ℕ) : ZMod p)) * (ofMoments p G).coeff (toExp m)) := by
  rw [thm67 hp7 hG, LF_eq_sum hp7 hG S hS, mul_assoc]

end AlonTarsiFourP
