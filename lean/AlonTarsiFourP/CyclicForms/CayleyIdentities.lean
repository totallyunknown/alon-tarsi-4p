/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.BordersSub
import AlonTarsiFourP.CyclicForms.IndexMomentsWeights

/-!
# Corollary 3.16 (b): the polynomial identities

* `DS_iterate_H`: `(∑_j ∂_(x_j))^a H_dp = (-d)^a H_(dp-a)` in the seed variables, for odd `p` and `a ≤ d < p`.
  Divided coefficients `μ! [x^μ]` turn `∂_(x_j)` into the shift `μ ↦ μ + e_j` (`dcoeff_pderiv`), so this is
  `cayley_mod` coefficientwise.
* `ofMoments_pderiv`: in the moment variables `∑_j ∂_(x_j) = ∂_(Y_b)`.
* `borders_b`: `∂_(Y_b)^a H_dp = (-d)^a H_(dp-a)` in the truncated moment ring.
* `wtLE_Hmom_sub`: for `1 ≤ d < p` all monomials of `H_(dp-a)` have weight at most `q b - a b`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Divided coefficients -/

/-- The divided coefficient `μ! [x^μ] F`. -/
noncomputable def dcoeff (F : MvPolynomial (Fin p) (ZMod p)) (μ : Fin p →₀ ℕ) : ZMod p :=
  (∏ j, (((μ j)! : ℕ) : ZMod p)) * F.coeff μ

variable (p) in
/-- `∑_j ∂_(x_j)` on the seed polynomials. -/
noncomputable def DS : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)) :=
  ∑ j : Fin p, pderiv j

lemma DS_apply (F : MvPolynomial (Fin p) (ZMod p)) : DS p F = ∑ j, pderiv j F := by
  classical
  rw [DS, derivation_sum_apply]

lemma prod_factorial_add_single (μ : Fin p →₀ ℕ) (j : Fin p) :
    ∏ i, (((((μ + Finsupp.single j 1 : Fin p →₀ ℕ) i))! : ℕ) : ZMod p) =
      ((μ j : ZMod p) + 1) * ∏ i, (((μ i)! : ℕ) : ZMod p) := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => (((μ i)! : ℕ) : ZMod p)) (mem_univ j)]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, ← mul_assoc]
  congr 1
  · push_cast; ring
  · refine prod_congr rfl fun i hi => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (mem_erase.1 hi).1, add_zero]

lemma dcoeff_pderiv (j : Fin p) (F : MvPolynomial (Fin p) (ZMod p)) (μ : Fin p →₀ ℕ) :
    dcoeff (pderiv j F) μ = dcoeff F (μ + Finsupp.single j 1) := by
  rw [dcoeff, dcoeff, coeff_pderiv, prod_factorial_add_single]; ring

lemma dcoeff_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin p) (ZMod p)) (μ : Fin p →₀ ℕ) :
    dcoeff (∑ i ∈ s, F i) μ = ∑ i ∈ s, dcoeff (F i) μ := by
  rw [dcoeff, MvPolynomial.coeff_sum, mul_sum]; rfl

lemma dcoeff_DS_iterate (a : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) (μ : Fin p →₀ ℕ) :
    dcoeff ((⇑(DS p))^[a] F) μ = ∑ c : Fin a → Fin p, dcoeff F (μ + ∑ i, Finsupp.single (c i) 1) := by
  induction a generalizing F with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [DS_apply, dcoeff_sum, dcoeff_pderiv]
    rw [← (Fin.consEquiv fun _ : Fin (a + 1) => Fin p).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1
    abel

lemma coeff_H (s : ℕ) (μ : Fin p →₀ ℕ) :
    (H p s).coeff μ = if ⇑μ ∈ profiles p s then hcoef p s ⇑μ * (∏ j, (((μ j)! : ℕ) : ZMod p))⁻¹ else 0 := by
  classical
  rw [H, MvPolynomial.coeff_sum]
  simp only [divMonomial, MvPolynomial.coeff_C_mul, coeff_monomial]
  have hiff : ∀ m : Fin p → ℕ, toExp m = μ ↔ m = ⇑μ := fun m => by
    constructor
    · rintro rfl; rfl
    · rintro rfl; ext j; rfl
  simp only [if_congr (hiff _) rfl rfl, mul_ite, mul_zero]
  rw [sum_ite_eq']

lemma dcoeff_H (s : ℕ) (μ : Fin p →₀ ℕ) :
    dcoeff (H p s) μ = if ⇑μ ∈ profiles p s then hcoef p s ⇑μ else 0 := by
  rw [dcoeff, coeff_H]
  split_ifs with h
  · have hne : (∏ j, (((μ j)! : ℕ) : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
      factorial_ne_zero_zmod (mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 j))
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · rw [mul_zero]

lemma coeff_H_of_not_reduced (s : ℕ) {μ : Fin p →₀ ℕ} (hμ : ¬ IsReducedExp p μ) : (H p s).coeff μ = 0 := by
  rw [coeff_H, if_neg]
  intro h
  exact hμ fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 j)

lemma coeff_DS_iterate_of_not_reduced {F : MvPolynomial (Fin p) (ZMod p)}
    (hF : ∀ μ, ¬ IsReducedExp p μ → F.coeff μ = 0) (a : ℕ) :
    ∀ μ, ¬ IsReducedExp p μ → ((⇑(DS p))^[a] F).coeff μ = 0 := by
  induction a generalizing F with
  | zero => exact hF
  | succ a ih =>
    rw [Function.iterate_succ]
    refine ih fun μ hμ => ?_
    rw [DS_apply, MvPolynomial.coeff_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [coeff_pderiv, hF _ (fun h => hμ fun i => lt_of_le_of_lt (by simp) (h i)), zero_mul]

lemma coe_add_sum_single (μ : Fin p →₀ ℕ) {a : ℕ} (c : Fin a → Fin p) :
    ⇑(μ + ∑ i, Finsupp.single (c i) 1 : Fin p →₀ ℕ) = ⇑μ + ∑ i, eS (c i) := by
  funext x
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, eS]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

/-- **Corollary 3.16 (b)** in the seed variables: `(∑_j ∂_(x_j))^a H_dp = (-d)^a H_(dp-a)`. -/
theorem DS_iterate_H (hp2 : p ≠ 2) {d a : ℕ} (hd : d < p) (had : a ≤ d) :
    (⇑(DS p))^[a] (H p (d * p)) = C ((-(d : ZMod p)) ^ a) * H p (d * p - a) := by
  classical
  ext μ
  by_cases hμ : IsReducedExp p μ
  · have hne : (∏ j, (((μ j)! : ℕ) : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => factorial_ne_zero_zmod (hμ j)
    apply mul_left_cancel₀ hne
    rw [show (∏ j, (((μ j)! : ℕ) : ZMod p)) * ((⇑(DS p))^[a] (H p (d * p))).coeff μ =
      dcoeff ((⇑(DS p))^[a] (H p (d * p))) μ from rfl, dcoeff_DS_iterate, MvPolynomial.coeff_C_mul,
      mul_left_comm, show (∏ j, (((μ j)! : ℕ) : ZMod p)) * (H p (d * p - a)).coeff μ = dcoeff (H p (d * p - a)) μ
        from rfl, dcoeff_H]
    simp only [dcoeff_H, coe_add_sum_single]
    split_ifs with hm
    · exact cayley_mod hp2 hd had _ hm
    · rw [mul_zero]
      refine sum_eq_zero fun c _ => if_neg fun h => hm ?_
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 (hμ j), ?_⟩
      have h2 := (mem_filter.1 h).2
      simp only [Pi.add_apply, Finset.sum_apply] at h2
      rw [sum_add_distrib, sum_comm] at h2
      simp only [sum_eS, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
      omega
  · rw [coeff_DS_iterate_of_not_reduced (fun ν hν => coeff_H_of_not_reduced _ hν) a μ hμ, MvPolynomial.coeff_C_mul,
      coeff_H_of_not_reduced _ hμ, mul_zero]

/-! ## The derivative in the moment variables -/

/-- The position `b = p - 1`. -/
def itop (p : ℕ) [hp : Fact p.Prime] : Fin p := ⟨p - 1, by have := hp.out.pos; omega⟩

lemma sum_fin_pow_lt {i : ℕ} (hi : i < p - 1) : ∑ j : Fin p, ((j : ℕ) : ZMod p) ^ i = 0 := by
  have hbij : Function.Bijective (fun j : Fin p => ((j : ℕ) : ZMod p)) := by
    rw [Fintype.bijective_iff_injective_and_card, ZMod.card, Fintype.card_fin]
    refine ⟨fun a b h => Fin.ext ?_, rfl⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 h
    rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  rw [Fintype.sum_bijective _ hbij (fun j => ((j : ℕ) : ZMod p) ^ i) (fun x => x ^ i) fun _ => rfl]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; exact hi)

lemma sum_fin_pow_top : ∑ j : Fin p, ((j : ℕ) : ZMod p) ^ (p - 1) = -1 := by
  classical
  have hp1 := hp.out.one_lt
  have h0 : (⟨0, by omega⟩ : Fin p) ∈ univ := mem_univ _
  rw [← add_sum_erase _ _ h0]
  simp only [Nat.cast_zero, zero_pow (show p - 1 ≠ 0 by omega), zero_add]
  rw [sum_congr rfl fun j hj => ZMod.pow_card_sub_one_eq_one (by
    intro h
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h) j.2
    exact (mem_erase.1 hj).1 (Fin.ext this)), sum_const, card_erase_of_mem h0, card_univ, Fintype.card_fin,
    nsmul_one, Nat.cast_sub (by omega), ZMod.natCast_self]
  ring

lemma DS_X (j : Fin p) : DS p (X j) = 1 := by
  classical
  rw [DS_apply]
  simp only [pderiv_X]
  rw [sum_eq_single j (fun k _ hk => by simp [Pi.single_apply, Ne.symm hk]) (by simp)]
  simp

lemma ofMoments_pderiv_X (i : Fin p) : ofMoments p (pderiv (itop p) (X i)) = DS p (ofMoments p (X i)) := by
  classical
  have hp1 := hp.out.one_lt
  rw [ofMoments, aeval_X, momentY, momentX, der_C_mul, map_sum]
  simp only [der_C_mul, DS_X, mul_one]
  rw [← map_sum, ← C_mul, pderiv_X, Pi.single_apply]
  split_ifs with h
  · subst h
    simp only [itop]
    rw [sum_fin_pow_top, ZMod.wilsons_lemma, inv_neg, inv_one]
    simp
  · have hi : (i : ℕ) < p - 1 := by
      have : (i : ℕ) ≠ p - 1 := fun h' => h (Fin.ext h')
      have := i.2; omega
    rw [sum_fin_pow_lt hi, mul_zero, map_zero, map_zero]

lemma ofMoments_pderiv (F : MvPolynomial (Fin p) (ZMod p)) :
    ofMoments p (pderiv (itop p) F) = DS p (ofMoments p F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, algHom_C, MvPolynomial.algebraMap_eq, derivation_C]
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG, map_add]
  | mul_X F i hF =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ofMoments_pderiv_X, hF, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma ofMoments_pderiv_iterate (a : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    ofMoments p ((⇑(pderiv (itop p)))^[a] F) = (⇑(DS p))^[a] (ofMoments p F) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ofMoments_pderiv, ih, Function.iterate_succ_apply']

lemma derivation_iterate_truncIdeal
    (δ : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p))) (k : ℕ)
    {F : MvPolynomial (Fin p) (ZMod p)} (hF : F ∈ truncIdeal (Fin p) (ZMod p) p) :
    (⇑δ)^[k] F ∈ truncIdeal (Fin p) (ZMod p) p := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_truncIdeal_iff, ← trunc_derivation_trunc]
    rw [mem_truncIdeal_iff] at ih
    rw [ih, map_zero, map_zero]

lemma derivation_iterate_sub
    (δ : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p))) (k : ℕ)
    (F G : MvPolynomial (Fin p) (ZMod p)) : (⇑δ)^[k] (F - G) = (⇑δ)^[k] F - (⇑δ)^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- **Corollary 3.16 (b)** in the truncated moment ring: `∂_(Y_b)^a H_dp = (-d)^a H_(dp-a)`. -/
theorem borders_b (hp2 : p ≠ 2) {d a : ℕ} (hd : d < p) (had : a ≤ d) :
    trunc p ((⇑(pderiv (itop p)))^[a] (Hmom p (d * p))) = C ((-(d : ZMod p)) ^ a) * Hmom p (d * p - a) := by
  set Xd := (⇑(pderiv (itop p)))^[a] (Hmom p (d * p))
  have h1 : ofMoments p (Xd - C ((-(d : ZMod p)) ^ a) * Hmom p (d * p - a)) ∈ truncIdeal (Fin p) (ZMod p) p := by
    rw [map_sub, ofMoments_pderiv_iterate, map_mul, algHom_C, MvPolynomial.algebraMap_eq]
    have e : (⇑(DS p))^[a] (ofMoments p (Hmom p (d * p))) - C ((-(d : ZMod p)) ^ a) *
        ofMoments p (Hmom p (d * p - a)) =
        (⇑(DS p))^[a] (ofMoments p (Hmom p (d * p)) - H p (d * p)) -
          C ((-(d : ZMod p)) ^ a) * (ofMoments p (Hmom p (d * p - a)) - H p (d * p - a)) := by
      rw [derivation_iterate_sub, DS_iterate_H hp2 hd had]; ring
    rw [e]
    exact Ideal.sub_mem _ (derivation_iterate_truncIdeal _ _ (ofMoments_Hmom_sub _))
      (Ideal.mul_mem_left _ _ (ofMoments_Hmom_sub _))
  have h2 := toMoments_truncIdeal _ h1
  rw [toMoments_ofMoments, mem_truncIdeal_iff, map_sub] at h2
  rw [sub_eq_zero.1 h2, ← smul_eq_C_mul, map_smul, Hmom, trunc_trunc]

/-- `∂_(Y_b)` lowers the weights by `b`. -/
lemma wtLE_pderiv_top {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) :
    WtLE (N - ((p : ℤ) - 1)) (pderiv (itop p) F) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hμ
  have h1 := h _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hμ))
  rw [map_add, Finsupp.weight_single, one_smul] at h1
  have : zw p (itop p) = (p : ℤ) - 1 := by
    simp [zw, itop, Nat.cast_sub (show 1 ≤ p from hp.out.pos)]
  rw [this] at h1
  linarith

lemma wtLE_trunc_pderiv_iterate {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) (a : ℕ) :
    WtLE (N - a * ((p : ℤ) - 1)) ((⇑(pderiv (itop p)))^[a] F) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine (wtLE_pderiv_top ih).mono ?_
    push_cast; linarith

/-- **The weights of `H_(dp-a)`.** For odd `p`, `1 ≤ d < p` and `a ≤ d`, all monomials of `H_(dp-a)` in the moment
variables have weight at most `q b - a b`. -/
theorem wtLE_Hmom_sub (hp2 : p ≠ 2) {d a : ℕ} (hd : d < p) (had : a ≤ d) (hd1 : 1 ≤ d) :
    WtLE ((((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) - a * ((p : ℤ) - 1)) (Hmom p (d * p - a)) := by
  have hb := borders_b hp2 hd had
  have hne : ((-(d : ZMod p)) ^ a) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (natCast_ne_zero_of_lt (p := p) hd1 hd))
  have hH : Hmom p (d * p - a) = C (((-(d : ZMod p)) ^ a)⁻¹) *
      trunc p ((⇑(pderiv (itop p)))^[a] (Hmom p (d * p))) := by
    rw [hb, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
  rw [hH, productFormula_all hp2 (by omega)]
  exact wtLE_C_mul (WtLE.trunc (wtLE_trunc_pderiv_iterate (wtLE_C_mul (wtLE_Pi d) _) a)) _

end AlonTarsiFourP
