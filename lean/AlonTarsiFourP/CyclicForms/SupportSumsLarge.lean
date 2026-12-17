/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.TopRestrict
import AlonTarsiFourP.CyclicForms.BordersAdd
import AlonTarsiFourP.CyclicForms.Alternating
import AlonTarsiFourP.Residue.Constancy
import Mathlib.NumberTheory.Wilson

/-!
# Corollary 3.19 for `r ≥ d`

* `coeff_restrict_profiles`: for a form `F = ∑_m c_m x^m/m!` over the profiles of border `s` and a set `S` of
  `d + 1` positions, the coefficient of `∏_(j ∈ S) x_j^b` in `X_0^k F` restricted to `S`, `k + s = (d+1) b`, is
  `k! (-1)^(s+d+1) ∑_(supp m ⊆ S) c_m`, by the multinomial theorem and `m! (b - m)! ≡ (-1)^(m+1)`
  (`wilson_split`).
* `productFormula_all`: Theorem 3.13 including `d = 0`.
* `supportSums_ge`: Corollary 3.19 for `r ≥ d`: by Corollary 3.16 (a) `X_0^(b-r) H_s ≡ X_0^(b-d) H_dp`, whose moment
  form `Y_0^(b-d) ε_d Π` has weight `q b`; by `coeff_restrict_top` its top coefficient on `S` is
  `ε_d (-1)^d/d!` (Corollary 3.7).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Factorials modulo `p` -/

lemma wilson_split {m : ℕ} (hm : m ≤ p - 1) :
    ((m ! : ℕ) : ZMod p) * (((p - 1 - m) ! : ℕ) : ZMod p) = (-1) ^ (m + 1) := by
  induction m with
  | zero => simp [ZMod.wilsons_lemma]
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    rw [h1, Nat.factorial_succ] at ih
    rw [Nat.factorial_succ]
    have h2 : (((p - 1 - (m + 1) + 1 : ℕ)) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p - 1 - (m + 1) + 1 + (m + 1) = p by omega,
        ZMod.natCast_self]
    simp only [Nat.cast_mul] at ih ⊢
    rw [h2] at ih
    rw [pow_succ, ← ih]
    ring

/-! ## Restriction of divided monomials and the multinomial theorem -/

lemma restrictSeeds_monomial (S : Finset (Fin p)) (e : Fin p →₀ ℕ) (c : ZMod p) :
    restrictSeeds p S (monomial e c) = if ∀ j, j ∉ S → e j = 0 then monomial e c else 0 := by
  classical
  rw [restrictSeeds, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq]
  split_ifs with h
  · rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [if_pos hj]
    · rw [if_neg hj, h j hj, pow_zero, pow_zero]
  · push Not at h
    obtain ⟨j, hj, he⟩ := h
    rw [prod_eq_zero (mem_univ j) (by rw [if_neg hj, zero_pow he]), mul_zero]

lemma restrictSeeds_sum_X (S : Finset (Fin p)) :
    restrictSeeds p S (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) = ∑ j ∈ S, X j := by
  classical
  rw [map_sum]
  simp only [restrictSeeds, aeval_X]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

lemma multinomial_zmod (S : Finset (Fin p)) (e : Fin p → ℕ) (he : ∀ j ∈ S, e j < p) :
    (Nat.multinomial S e : ZMod p) = (((∑ j ∈ S, e j) ! : ℕ) : ZMod p) * (∏ j ∈ S, (((e j) ! : ℕ) : ZMod p))⁻¹ := by
  have h := Nat.multinomial_spec S e
  have hne : (∏ j ∈ S, (((e j) ! : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => by exact_mod_cast factorial_ne_zero_zmod (p := p) (he j hj)
  rw [eq_mul_inv_iff_mul_eq₀ hne, mul_comm, ← Nat.cast_prod, ← Nat.cast_mul, h]

lemma coeff_sumS_pow (S : Finset (Fin p)) (k : ℕ) (e : Fin p →₀ ℕ) (he : ∀ j, j ∉ S → e j = 0)
    (hk : ∑ j ∈ S, e j = k) :
    ((∑ j ∈ S, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k).coeff e = (Nat.multinomial S ⇑e : ZMod p) := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hterm : ∀ f ∈ piAntidiag S k, ((Nat.multinomial S f : MvPolynomial (Fin p) (ZMod p)) *
      ∏ i ∈ S, (X i : MvPolynomial (Fin p) (ZMod p)) ^ f i).coeff e =
      if f = ⇑e then (Nat.multinomial S f : ZMod p) else 0 := by
    intro f hf
    rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin p) (ZMod p)), MvPolynomial.coeff_C_mul]
    simp only [X_pow_eq_monomial]
    rw [← monomial_sum_one, coeff_monomial]
    have hfS := (mem_piAntidiag.1 hf).2
    have hiff : (∑ i ∈ S, Finsupp.single i (f i)) = e ↔ f = ⇑e := by
      constructor
      · intro h
        funext j
        have := congrArg (fun g : Fin p →₀ ℕ => g j) h
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at this
        rw [sum_ite_eq'] at this
        split_ifs at this with hj
        · exact this
        · rw [he j hj]; by_contra hne; exact hj (hfS j hne)
      · rintro rfl
        ext j
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [sum_ite_eq']
        split_ifs with hj
        · rfl
        · exact (he j hj).symm
    rw [if_congr hiff rfl rfl, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq']
  rw [if_pos (mem_piAntidiag.2 ⟨hk, fun j hj => by by_contra h; exact hj (he j h)⟩)]

/-! ## The top coefficient of a profile form on `S` -/

lemma inv_neg_one_pow (n : ℕ) : (((-1 : ZMod p) ^ n)⁻¹) = (-1) ^ n := by
  rw [← inv_pow, inv_neg, inv_one]

/-- **The top coefficient of `X_0^k F` on `S`** for a profile form `F = ∑_m c_m x^m/m!` of border `s`, with
`k + s = (d + 1) b`. -/
theorem coeff_restrict_profiles {d : ℕ} {S : Finset (Fin p)} (hS : S.card = d + 1) {s k : ℕ}
    (hks : k + s = (d + 1) * (p - 1)) (c : (Fin p → ℕ) → ZMod p) :
    (restrictSeeds p S ((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k *
        ∑ m ∈ profiles p s, C (c m) * divMonomial m)).coeff (topS S) =
      ((k ! : ℕ) : ZMod p) * (-1) ^ (s + d + 1) *
        ∑ m ∈ (profiles p s).filter (fun m => seedSupport m ⊆ S), c m := by
  classical
  have hp0 := hp.out.pos
  rw [map_mul, map_pow, restrictSeeds_sum_X, map_sum, mul_sum, MvPolynomial.coeff_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmp : ∀ j, m j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hm).1 j)
  have hms : ∑ j, m j = s := (mem_filter.1 hm).2
  rw [divMonomial, map_mul, algHom_C, MvPolynomial.algebraMap_eq, restrictSeeds_monomial]
  have hsupp : seedSupport m ⊆ S ↔ ∀ j, j ∉ S → (toExp m) j = 0 := by
    constructor
    · intro h j hj; by_contra hne; exact hj (h (mem_filter.2 ⟨mem_univ _, hne⟩))
    · intro h j hj; by_contra hjS; exact (mem_filter.1 hj).2 (h j hjS)
  rw [if_congr hsupp rfl rfl]
  split_ifs with h
  swap
  · simp only [mul_zero]; rfl
  have hmS : ∀ j, j ∉ S → m j = 0 := h
  rw [mul_left_comm, MvPolynomial.coeff_C_mul, coeff_mul_monomial']
  have hle : toExp m ≤ topS S := fun j => by
    simp only [toExp_apply, topS, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs with hj
    · have := hmp j; omega
    · rw [hmS j hj]
  rw [if_pos hle]
  set e := topS S - toExp m with he
  have heval : ∀ j, e j = if j ∈ S then p - 1 - m j else 0 := fun j => by
    rw [he, Finsupp.tsub_apply]
    simp only [toExp_apply, topS, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs with hj
    · rfl
    · rw [hmS j hj]
  have he0 : ∀ j, j ∉ S → e j = 0 := fun j hj => by rw [heval, if_neg hj]
  have hsumS : ∑ j ∈ S, m j = s := by
    rw [← hms]
    exact sum_subset (subset_univ _) fun j _ hj => hmS j hj
  have hek : ∑ j ∈ S, e j = k := by
    have h1 : ∑ j ∈ S, e j + ∑ j ∈ S, m j = ∑ j ∈ S, (p - 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [heval, if_pos hj]; have := hmp j; omega
    rw [sum_const, smul_eq_mul, hS, hsumS] at h1
    omega
  rw [coeff_sumS_pow S k e he0 hek, multinomial_zmod S e (fun j _ => by rw [heval]; split_ifs <;> omega), hek]
  have hprod : (∏ j : Fin p, (((m j) ! : ℕ) : ZMod p)) = ∏ j ∈ S, (((m j) ! : ℕ) : ZMod p) :=
    (prod_subset (subset_univ _) fun j _ hj => by rw [hmS j hj]; simp).symm
  have hpm : ∏ j ∈ S, ((((e j) ! : ℕ) : ZMod p) * (((m j) ! : ℕ) : ZMod p)) = (-1) ^ (s + d + 1) := by
    rw [show s + d + 1 = ∑ j ∈ S, (m j + 1) by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hS, hsumS]; ring, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun j hj => ?_
    rw [heval, if_pos hj, mul_comm]
    exact wilson_split (by have := hmp j; omega)
  rw [hprod]
  rw [show (((k ! : ℕ) : ZMod p) * (∏ j ∈ S, (((e j) ! : ℕ) : ZMod p))⁻¹ * (∏ j ∈ S, (((m j) ! : ℕ) : ZMod p))⁻¹) =
    ((k ! : ℕ) : ZMod p) * (∏ j ∈ S, ((((e j) ! : ℕ) : ZMod p) * (((m j) ! : ℕ) : ZMod p)))⁻¹ by
      rw [prod_mul_distrib, mul_inv, mul_assoc], hpm, inv_neg_one_pow]
  ring

/-! ## Theorem 3.13 including `d = 0` -/

lemma profiles_zero : profiles p 0 = {fun _ => 0} := by
  ext m
  simp only [profiles, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton,
    sum_eq_zero_iff, mem_univ, true_implies]
  constructor
  · rintro ⟨-, h⟩; funext j; exact h j
  · rintro rfl; exact ⟨fun _ => hp.out.pos, fun _ => rfl⟩

lemma B_p_zero : B p p 0 = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [g, Nat.zero_sub, zero_add]
  exact Nat.div_eq_of_lt (by have := hp.out.pos; omega)

lemma H_zero : H p 0 = 1 := by
  rw [H, profiles_zero, sum_singleton, hcoef, B_p_zero, pow_zero, Int.ediv_one, divMonomial]
  have hG : G 0 (circ (fun _ : Fin p => 0)) = 1 := by
    rw [G, AlonTarsiConstants.detCoeff, pow_zero, MvPolynomial.coeff_one, if_pos]
    · simp [tableFactorial, circ]
    · ext w; simp [circ]
  rw [hG]
  have : toExp (fun _ : Fin p => 0) = 0 := by ext j; rfl
  simp [this]

lemma trunc_one : trunc p (1 : MvPolynomial (Fin p) (ZMod p)) = 1 := by
  classical
  ext m
  rw [coeff_trunc]
  by_cases h1 : IsReducedExp p m
  · rw [if_pos h1]
  · rw [if_neg h1]
    have : m ≠ 0 := fun h => h1 (fun i => by rw [h]; exact hp.out.pos)
    rw [MvPolynomial.coeff_one, if_neg (Ne.symm this)]

/-- **Theorem 3.13** for `0 ≤ d ≤ b`. -/
theorem productFormula_all (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) : ProductFormulaMomentStatement p d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [ProductFormulaMomentStatement, zero_mul, Hmom, H_zero, map_one, basisForm, Pprod,
      Finset.univ_eq_empty, prod_empty, trunc_one]
    simp [epsilon]
  · exact productFormula_unconditional hp2 hd1 hd

/-! ## Corollary 3.19 for `r ≥ d` -/

/-- The position `0`. -/
def i0 (p : ℕ) [hp : Fact p.Prime] : Fin p := ⟨0, hp.out.pos⟩

lemma ofMoments_X0 : ofMoments p (X (i0 p)) = ∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p)) := by
  rw [ofMoments, aeval_X, momentY, momentX]
  simp [i0]

lemma ofMoments_Hmom_sub (s : ℕ) : ofMoments p (Hmom p s) - H p s ∈ truncIdeal (Fin p) (ZMod p) p := by
  have h := ofMoments_truncIdeal _ (trunc_sub_mem (toMoments p (H p s)))
  rwa [map_sub, ofMoments_toMoments] at h

lemma sum_topIndex_weight (d : ℕ) :
    ∑ i : Fin d, ((i + 1 : ℕ) * p - topIndex d i) = (d + 1).choose 2 * (p - 1) := by
  have h : ∀ i : Fin d, (i + 1 : ℕ) * p - topIndex d i = (i + 1 : ℕ) * (p - 1) := fun i => by
    simp only [topIndex]; rw [Nat.mul_sub_one]
  rw [sum_congr rfl fun i _ => h i, ← sum_mul, Fin.sum_univ_eq_sum_range (fun i => i + 1) d]
  congr 1
  rw [Nat.choose_two_right, ← sum_range_id (d + 1), sum_range_succ', add_zero]

lemma isWeightedHomogeneous_basisForm_top (d : ℕ) :
    IsWeightedHomogeneous (momWeight p) (basisForm p (topIndex d)) ((d + 1).choose 2 * (p - 1)) := by
  rw [← sum_topIndex_weight]
  refine basisForm_isWeightedHomogeneous _ fun i => ?_
  simp only [topIndex]
  have := hp.out.two_le
  nlinarith

lemma weight_le_of_hom {Q : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (h : IsWeightedHomogeneous (momWeight p) Q n) :
    ∀ α ∈ Q.support, weight α ≤ n := fun α hα => by
  rw [weight_eq_finsuppWeight]
  exact le_of_eq (h (MvPolynomial.mem_support_iff.1 hα))

lemma topM_sub (hd : d ≤ p - 1) : topM p d - Finsupp.single (i0 p) (p - 1 - d) = topExp p d := by
  ext i
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  simp only [topM, topExp, Finsupp.coe_equivFunOnFinite_symm]
  by_cases hi : (i : ℕ) = 0
  · have : i0 p = i := Fin.ext hi.symm
    rw [if_pos this, if_pos (by omega : (i : ℕ) ≤ d), if_pos hi]; omega
  · have : i0 p ≠ i := fun h => hi (by rw [← h]; rfl)
    rw [if_neg this, if_neg hi, Nat.sub_zero]

/-- The moment form `Y_0^(b-d) ε_d Π` and its top coefficient. -/
lemma coeff_top_Q (hd : d ≤ p - 1) :
    (X (i0 p) ^ (p - 1 - d) * (C (epsilon d : ZMod p) * basisForm p (topIndex d))).coeff (topM p d) =
      (epsilon d : ZMod p) * ((-1) ^ d * ((d ! : ℕ) : ZMod p)⁻¹) := by
  rw [X_pow_eq_monomial, coeff_monomial_mul', if_pos (by rw [Finsupp.single_le_iff]; simp [topM, i0]), one_mul,
    topM_sub hd, MvPolynomial.coeff_C_mul, topCoeff hd]

lemma isWeightedHomogeneous_Q (d : ℕ) :
    IsWeightedHomogeneous (momWeight p) (X (i0 p) ^ (p - 1 - d) * (C (epsilon d : ZMod p) *
      basisForm p (topIndex d))) ((d + 1).choose 2 * (p - 1)) := by
  have h1 := (isWeightedHomogeneous_X (ZMod p) (momWeight p) (i0 p)).pow (p - 1 - d)
  have h2 := (isWeightedHomogeneous_C (momWeight p) (epsilon d : ZMod p)).mul
    (isWeightedHomogeneous_basisForm_top (p := p) d)
  have := h1.mul h2
  simpa [momWeight, i0] using this

lemma filter_support_subset_eq {d s : ℕ} {S : Finset (Fin p)} (hS : S.card = d + 1) (hs : d * (p - 1) < s) :
    (profiles p s).filter (fun m => seedSupport m ⊆ S) = (profiles p s).filter (fun m => seedSupport m = S) := by
  refine filter_congr fun m hm => ⟨fun h => ?_, fun h => h.le⟩
  refine eq_of_subset_of_card_le h ?_
  by_contra hlt
  push Not at hlt
  have hmp : ∀ j, m j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hm).1 j)
  have hms : ∑ j, m j = s := (mem_filter.1 hm).2
  have h1 : ∑ j, m j = ∑ j ∈ seedSupport m, m j := by
    rw [seedSupport, sum_filter_ne_zero]
  have h2 : ∑ j ∈ seedSupport m, m j ≤ (seedSupport m).card * (p - 1) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun j _ => by have := hmp j; omega
  have h3 : (seedSupport m).card * (p - 1) ≤ d * (p - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Corollary 3.19 for `r ≥ d`.** -/
theorem supportSums_ge (hp2 : p ≠ 2) {s d r : ℕ} (hd : d ≤ p - 1) (hr1 : 1 ≤ r) (hr : r ≤ p - 1) (hdr : d ≤ r)
    (hs : s = d * (p - 1) + r) (S : Finset (Fin p)) (hS : S.card = d + 1) :
    ∑ m ∈ (profiles p s).filter (fun m => seedSupport m = S), hcoef p s m =
      (epsilon d : ZMod p) * (r ! : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹ := by
  classical
  have hp1 := hp.out.one_lt
  set k := p - 1 - r with hk
  have hdp : d * p = d * (p - 1) + d := by
    rw [Nat.mul_sub_one]; have : d ≤ d * p := Nat.le_mul_of_pos_right _ (by omega); omega
  have hs' : s = d * p + (r - d) := by omega
  have hks : k + s = (d + 1) * (p - 1) := by rw [Nat.succ_mul]; omega
  have hseed := coeff_restrict_profiles hS hks (hcoef p s)
  rw [← H, filter_support_subset_eq hS (by omega)] at hseed
  set Q := X (i0 p) ^ (p - 1 - d) * (C (epsilon d : ZMod p) * basisForm p (topIndex d)) with hQ
  have hmom := coeff_restrict_top hS (by omega) (weight_le_of_hom (isWeightedHomogeneous_Q (p := p) d))
  rw [← hQ, coeff_top_Q hd] at hmom
  have hcongr : (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k * H p s - ofMoments p Q ∈
      truncIdeal (Fin p) (ZMod p) p := by
    have hQ' : ofMoments p Q = (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ (p - 1 - d) *
        ofMoments p (Hmom p (d * p)) := by
      rw [hQ, map_mul, map_pow, ofMoments_X0, productFormula_all hp2 hd]
    have hH := H_add hp2 (d := d) (t := r - d) (by omega)
    rw [← hs'] at hH
    set X0 := (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p)))
    have key : X0 ^ k * H p s - ofMoments p Q = X0 ^ k * (H p s - X0 ^ (r - d) * H p (d * p)) +
        X0 ^ (p - 1 - d) * -(ofMoments p (Hmom p (d * p)) - H p (d * p)) := by
      rw [hQ', show p - 1 - d = k + (r - d) by omega, pow_add]; ring
    rw [key]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2
      (ofMoments_Hmom_sub _)))
    rw [hH]; exact trunc_sub_mem _
  rw [coeff_restrict_top_congr S hcongr, hmom] at hseed
  have hw := wilson_split (p := p) hr
  rw [← hk] at hw
  have hev : Even (r + s + 2) := by
    have : Even (p - 1) := hp.out.even_sub_one hp2
    rw [hs]
    obtain ⟨t, ht⟩ := this
    exact ⟨d * t + r + 1, by rw [ht]; ring⟩
  have h3 : ((-1 : ZMod p) ^ (s + d + 1)) * (-1) ^ (s + d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h4 : ((-1 : ZMod p) ^ (r + 1)) * (-1) ^ (s + d + 1) = (-1) ^ d := by
    rw [← pow_add, show r + 1 + (s + d + 1) = d + (r + s + 2) by ring, pow_add, hev.neg_one_pow, mul_one]
  have h5 : ((-1 : ZMod p) ^ d) * (-1) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h6 : ((-1 : ZMod p) ^ (r + 1)) * (-1) ^ (r + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set A := ∑ m ∈ (profiles p s).filter (fun m => seedSupport m = S), hcoef p s m
  set R := ((r ! : ℕ) : ZMod p)
  set K := ((k ! : ℕ) : ZMod p)
  set E := (epsilon d : ZMod p)
  set D := ((d ! : ℕ) : ZMod p)⁻¹
  set u := (-1 : ZMod p) ^ (s + d + 1)
  set v := (-1 : ZMod p) ^ (r + 1)
  set w := (-1 : ZMod p) ^ d
  show A = E * R * D
  linear_combination (R * v * u) * hseed.symm + (-A) * h6 + (-A * v * v) * h3 + (-A * v * u * u) * hw +
    (R * E * D * w) * h4 + (R * E * D) * h5

end AlonTarsiFourP
