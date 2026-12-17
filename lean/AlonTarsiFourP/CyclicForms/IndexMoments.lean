/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.IndexMomentsWeights

/-!
# Corollary 3.20 (index moments)

**`indexMoments : IndexMomentsStatement p`** for odd `p`: for `1 ≤ d ≤ b`, `|S| = d + 1` and `a ∈ 𝔽_p`, the sum of
`h_dp(m)` over the profiles with support `S` and index moment `μ(m) = a` is `ε_d (1_(a=0) - q)`.

## Proof

In the seed variables `R + T` is the derivation `δ = ∑_j j x_j ∂_(x_j)` (`ofMoments_RT`), which multiplies `x^m` by
`μ(m)` (`idx_monomial`); so `π_a = 1 - (δ - a)^b` keeps the monomials with `μ(m) = a` (`piS_monomial`, Fermat).
By Theorem 3.13 and `trunc_piM_Pi`, `π_a H_dp` has the moment form `ε_d ((1_(a=0) - q) Π + E)` with `E` of weight
below `q b`; its top coefficient on `S` after multiplication by `Y_0^(b-d)` is `ε_d (1_(a=0) - q) (-1)^d/d!`
(`coeff_restrict_top`, Corollary 3.7), and in the seed variables it is `(-1)^d/d!` times the sum in question
(`coeff_restrict_profiles`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The index derivation -/

variable (p) in
/-- `δ = ∑_j j x_j ∂_(x_j)` on the seed polynomials. -/
noncomputable def idxD : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)) :=
  mkDerivation (ZMod p) fun j : Fin p => C ((j : ℕ) : ZMod p) * X j

/-- The index moment of an exponent. -/
def muE (e : Fin p →₀ ℕ) : ZMod p := ∑ j : Fin p, ((j : ℕ) : ZMod p) * (e j : ZMod p)

lemma idx_monomial (e : Fin p →₀ ℕ) (c : ZMod p) : idxD p (monomial e c) = C (muE e) * monomial e c := by
  classical
  rw [idxD, mkDerivation_monomial, Finsupp.sum]
  have h : ∀ i ∈ e.support, monomial (e - Finsupp.single i 1) ((e i : ℕ) : ZMod p) • (C ((i : ℕ) : ZMod p) * X i) =
      monomial e ((e i : ZMod p) * ((i : ℕ) : ZMod p)) := by
    intro i hi
    have h1 : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    rw [smul_eq_mul, X, C_mul_monomial, monomial_mul, mul_one]
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1)]
  rw [sum_congr rfl h, ← map_sum (monomial e), smul_eq_C_mul, C_mul_monomial, C_mul_monomial]
  congr 1
  rw [muE, mul_comm]
  congr 1
  refine (sum_subset (subset_univ _) fun j _ hj => ?_).trans (sum_congr rfl fun j _ => mul_comm _ _)
  rw [Finsupp.notMem_support_iff.1 hj, Nat.cast_zero, zero_mul]

lemma idx_iterate_monomial (k : ℕ) (e : Fin p →₀ ℕ) (c : ZMod p) :
    (⇑(idxD p))^[k] (monomial e c) = C (muE e ^ k) * monomial e c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, der_C_mul, idx_monomial, ← mul_assoc, ← C_mul, pow_succ]

lemma ofMoments_RT_X (i : Fin p) : ofMoments p (RT p (X i)) = idxD p (ofMoments p (X i)) := by
  have hp1 := hp.out.one_lt
  have hR : idxD p (ofMoments p (X i)) =
      C ((((i : ℕ) ! : ℕ) : ZMod p)⁻¹) * ∑ j : Fin p, C (((j : ℕ) : ZMod p) ^ ((i : ℕ) + 1)) * X j := by
    rw [ofMoments, aeval_X, momentY, momentX, der_C_mul, map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [der_C_mul, idxD, mkDerivation_X, ← mul_assoc, ← C_mul, pow_succ]
  rw [hR]
  by_cases hi : (i : ℕ) + 1 < p
  · have := RT_X_lt (p := p) hi
    rw [show (⟨(i : ℕ), by omega⟩ : Fin p) = i from rfl] at this
    rw [this, map_mul, algHom_C, MvPolynomial.algebraMap_eq, ofMoments, aeval_X, momentY, momentX, ← mul_assoc,
      ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by
      exact_mod_cast natCast_ne_zero_of_lt (p := p) (by omega) hi), one_mul]
  · have hib : (i : ℕ) = p - 1 := by have := i.2; omega
    have := RT_X_top (p := p) hp1
    rw [show (⟨p - 1, by omega⟩ : Fin p) = i from Fin.ext hib.symm] at this
    rw [this, map_mul, algHom_C, MvPolynomial.algebraMap_eq, ofMoments, aeval_X, momentY, momentX, ← mul_assoc,
      ← C_mul, hib]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, mul_one, pow_one]
    rw [show p - 1 + 1 = p by omega]
    simp only [ZMod.pow_card]

lemma ofMoments_RT (F : MvPolynomial (Fin p) (ZMod p)) : ofMoments p (RT p F) = idxD p (ofMoments p F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, algHom_C, MvPolynomial.algebraMap_eq, derivation_C]
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG, map_add]
  | mul_X F i hF =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ofMoments_RT_X, hF, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma ofMoments_RT_iterate (k : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    ofMoments p ((⇑(RT p))^[k] F) = (⇑(idxD p))^[k] (ofMoments p F) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ofMoments_RT, ih, Function.iterate_succ_apply']

/-! ## The projection `π_a` on the seed polynomials -/

variable (p) in
/-- `π_a = 1 - (δ - a)^b` on the seed polynomials, as the binomial sum. -/
noncomputable def piS (a : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) : MvPolynomial (Fin p) (ZMod p) :=
  F - ∑ k ∈ range p, C ((((p - 1).choose k : ℕ) : ZMod p) * (-a) ^ (p - 1 - k)) * (⇑(idxD p))^[k] F

lemma ofMoments_piM (a : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) :
    ofMoments p (piM p a F) = piS p a (ofMoments p F) := by
  rw [piM, piS, map_sub, map_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, ofMoments_RT_iterate]

lemma piS_add (a : ZMod p) (F G : MvPolynomial (Fin p) (ZMod p)) : piS p a (F + G) = piS p a F + piS p a G := by
  have : ∀ k, (⇑(idxD p))^[k] (F + G) = (⇑(idxD p))^[k] F + (⇑(idxD p))^[k] G := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  simp only [piS, this, mul_add, sum_add_distrib]
  ring

lemma piS_sub (a : ZMod p) (F G : MvPolynomial (Fin p) (ZMod p)) : piS p a (F - G) = piS p a F - piS p a G := by
  have h := piS_add (p := p) a (F - G) G
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma piS_C_mul (a c : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) : piS p a (C c * F) = C c * piS p a F := by
  simp only [piS, iterate_C_mul, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => by ring

lemma piS_sum {ι : Type*} (s : Finset ι) (a : ZMod p) (F : ι → MvPolynomial (Fin p) (ZMod p)) :
    piS p a (∑ i ∈ s, F i) = ∑ i ∈ s, piS p a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piS]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, piS_add, ih]

lemma piS_monomial (a : ZMod p) (e : Fin p →₀ ℕ) (c : ZMod p) :
    piS p a (monomial e c) = if muE e = a then monomial e c else 0 := by
  rw [piS]
  simp only [idx_iterate_monomial, ← mul_assoc, ← C_mul, ← sum_mul, ← map_sum]
  have h : ∑ k ∈ range p, (((p - 1).choose k : ℕ) : ZMod p) * (-a) ^ (p - 1 - k) * muE e ^ k =
      (muE e - a) ^ (p - 1) := by
    rw [sub_eq_add_neg, add_pow, show p - 1 + 1 = p by have := hp.out.pos; omega]
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  have hp1 := hp.out.one_lt
  split_ifs with he
  · rw [he, sub_self, zero_pow (by omega), map_zero, zero_mul, sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 he), map_one, one_mul, sub_self]

lemma piS_H (a : ZMod p) (s : ℕ) :
    piS p a (H p s) = ∑ m ∈ profiles p s, C (if indexMoment m = a then hcoef p s m else 0) * divMonomial m := by
  rw [H, piS_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [piS_C_mul, divMonomial, piS_monomial]
  have : muE (toExp m) = indexMoment m := rfl
  rw [this]
  split_ifs <;> simp

lemma idx_iterate_truncIdeal (k : ℕ) {F : MvPolynomial (Fin p) (ZMod p)} (hF : F ∈ truncIdeal (Fin p) (ZMod p) p) :
    (⇑(idxD p))^[k] F ∈ truncIdeal (Fin p) (ZMod p) p := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_truncIdeal_iff, ← trunc_derivation_trunc]
    rw [mem_truncIdeal_iff] at ih
    rw [ih, map_zero, map_zero]

lemma piS_truncIdeal (a : ZMod p) {F : MvPolynomial (Fin p) (ZMod p)} (hF : F ∈ truncIdeal (Fin p) (ZMod p) p) :
    piS p a F ∈ truncIdeal (Fin p) (ZMod p) p := by
  rw [piS]
  exact Ideal.sub_mem _ hF (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (idx_iterate_truncIdeal k hF))

/-! ## Corollary 3.20 -/

/-- **Corollary 3.20 (index moments).** For odd `p`, `1 ≤ d ≤ b`, `|S| = d + 1` and `a ∈ 𝔽_p`, the sum of `h_dp(m)`
over the profiles with support `S` and index moment `a` is `ε_d (1_(a=0) - q)`, `q = binom(d+1, 2)`. -/
theorem indexMoments (hp2 : p ≠ 2) : IndexMomentsStatement p := by
  classical
  intro d hd1 hd S hS a
  have hp1 := hp.out.one_lt
  set q := (d + 1).choose 2 with hq
  set c' : ZMod p := (if a = 0 then 1 else 0) - ((q : ℕ) : ZMod p) with hc'
  set k := p - 1 - d with hk
  have hdp : d * p = d * (p - 1) + d := by
    rw [Nat.mul_sub_one]; have : d ≤ d * p := Nat.le_mul_of_pos_right _ (by omega); omega
  have hks : k + d * p = (d + 1) * (p - 1) := by rw [Nat.succ_mul]; omega
  -- the seed side
  have hseed := coeff_restrict_profiles hS hks (fun m => if indexMoment m = a then hcoef p (d * p) m else 0)
  rw [← piS_H, filter_support_subset_eq hS (by omega), ← sum_filter, filter_filter] at hseed
  -- the moment side
  obtain ⟨E, hE, hEq⟩ := trunc_piM_Pi hp2 hd1 hd a
  set Pt := basisForm p (topIndex d)
  set Q := X (i0 p) ^ k * (C (epsilon d : ZMod p) * (C c' * Pt + E)) with hQ
  have hwQ : WtLE (((q * (p - 1) : ℕ) : ℤ)) Q := by
    have h1 : WtLE 0 (X (i0 p) ^ k : MvPolynomial (Fin p) (ZMod p)) := by
      rw [X_pow_eq_monomial]
      refine (wtLE_monomial _ _).mono ?_
      simp [Finsupp.weight_single, zw, i0]
    have h2 : WtLE (((q * (p - 1) : ℕ) : ℤ)) (C (epsilon d : ZMod p) * (C c' * Pt + E)) :=
      wtLE_C_mul ((wtLE_C_mul (wtLE_Pi d) c').add (hE.mono (by omega))) _
    have := h1.mul h2
    rw [zero_add] at this
    exact this
  have hQw : ∀ α ∈ Q.support, weight α ≤ q * (p - 1) := fun α hα => by
    have := hwQ α hα
    rw [zw_weight_eq] at this
    rw [weight_eq_finsuppWeight]
    exact_mod_cast this
  have hmom := coeff_restrict_top hS (by omega) hQw
  have hEtop : E.coeff (topExp p d) = 0 := by
    by_contra h
    have := hE _ (MvPolynomial.mem_support_iff.2 h)
    rw [zw_weight_eq, weight_topExp_gen hd] at this
    omega
  have hQtop : Q.coeff (topM p d) = (epsilon d : ZMod p) * (c' * ((-1) ^ d * ((d ! : ℕ) : ZMod p)⁻¹)) := by
    rw [hQ, X_pow_eq_monomial, coeff_monomial_mul', if_pos (by
        rw [Finsupp.single_le_iff]; simp only [topM, i0, Finsupp.coe_equivFunOnFinite_symm]; split_ifs <;> omega),
      one_mul, topM_sub hd, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hEtop,
      add_zero, topCoeff hd]
  rw [hQtop] at hmom
  -- the congruence
  have hcongr : (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k * piS p a (H p (d * p)) - ofMoments p Q ∈
      truncIdeal (Fin p) (ZMod p) p := by
    have hQ' : ofMoments p Q = (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k *
        (C (epsilon d : ZMod p) * ofMoments p (trunc p (piM p a Pt))) := by
      rw [hQ, ← hEq, map_mul, map_pow, ofMoments_X0, map_mul, algHom_C, MvPolynomial.algebraMap_eq]
    have hH : ofMoments p (Hmom p (d * p)) = C (epsilon d : ZMod p) * ofMoments p Pt := by
      rw [productFormula_all hp2 hd, map_mul, algHom_C, MvPolynomial.algebraMap_eq]
    have key : piS p a (H p (d * p)) - C (epsilon d : ZMod p) * ofMoments p (trunc p (piM p a Pt)) =
        -piS p a (ofMoments p (Hmom p (d * p)) - H p (d * p)) +
          C (epsilon d : ZMod p) * ofMoments p (piM p a Pt - trunc p (piM p a Pt)) := by
      rw [piS_sub, hH, piS_C_mul, ← ofMoments_piM, map_sub]; ring
    rw [hQ', ← mul_sub, key]
    refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (piS_truncIdeal a
      (ofMoments_Hmom_sub _))) (Ideal.mul_mem_left _ _ (ofMoments_truncIdeal _ ?_)))
    rw [mem_truncIdeal_iff, map_sub, trunc_trunc, sub_self]
  rw [coeff_restrict_top_congr S hcongr, hmom] at hseed
  -- the constants
  set A := ∑ m ∈ (profiles p (d * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = a), hcoef p (d * p) m
  have hw := wilson_split (p := p) hd
  rw [← hk] at hw
  have hev : Even (d * p + d + 1 + 1) := by
    obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two hp2
    exact ⟨d * t + d + 1, by rw [ht]; ring⟩
  have hu : ((-1 : ZMod p) ^ (d * p + d + 1)) = -1 := by
    have : (-1 : ZMod p) ^ (d * p + d + 1 + 1) = 1 := hev.neg_one_pow
    rw [pow_succ] at this
    linear_combination -this
  have hv : ((-1 : ZMod p) ^ (d + 1)) = -(-1) ^ d := by rw [pow_succ]; ring
  have hww : ((-1 : ZMod p) ^ d) * (-1) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hRD : ((d ! : ℕ) : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (factorial_ne_zero_zmod (by omega))
  set R := ((d ! : ℕ) : ZMod p)
  set K := ((k ! : ℕ) : ZMod p)
  set E' := (epsilon d : ZMod p)
  set D := ((d ! : ℕ) : ZMod p)⁻¹
  set u := (-1 : ZMod p) ^ (d * p + d + 1)
  set v := (-1 : ZMod p) ^ (d + 1)
  set w := (-1 : ZMod p) ^ d
  show A = E' * c'
  have h1 : K * u * A = E' * (c' * (w * D)) := hseed.symm
  linear_combination (w * R) * h1 + (-w * u * A) * hw + (-w * v * A) * hu + (w * A) * hv +
    (E' * c' * w * w) * hRD - (A - E' * c') * hww

end AlonTarsiFourP
