/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Vandermonde

/-!
# Power series with nilpotent coefficients (Lemma 3.4)

Let `S` be a commutative `𝔽_p`-algebra, `I` an ideal of `S` in which every element has vanishing `p`-th power, and
`A ∈ S[u]` with coefficients in `I`; `𝒩 = A^b A'`, `P_n(A) = -(1/n) [u^(n-1)] 𝒩` and `𝒫_l(A) = ∏_i P_(ip - l_i)(A)`.

* **Lemma 3.4 (a)** (`nilpotentA`): `Δ(u)^p` divides `∏_i 𝒩(u_i)` and `A(u_i)^b C(u_i) ∏_{j ≠ i} 𝒩(u_j)`.
* **Lemma 3.4 (b)** (`nilpotentB`): `[∏_i u_i^(b - l_i)] ∏_i 𝒩(u_i)/Δ(u)^p = (∏_i l_i) 𝒫_l(A)`; `𝒫_l` is alternating
  in `l`; `∏_i P_(n_i)(A) = 0` if `p ∤ n_i > 0` and `∑_i ⌊n_i/p⌋ < binom(k, 2)`.

The divisibility (a) is proved in `CyclicForms/NilpotentDivisibility.lean` by splitting off one divided difference at a time (a different route
from the paper's pairwise argument). For (b), `Δ(u)^p = Δ(u^p) = ∑_σ sgn(σ) ∏_i u_(σ i)^(p i)` (`vdm_X_pow_eq`); in the
extraction of `∏_i u_i^(n_i - 1)` only the identity survives (`perm_eq_one_of_le`), as in the paper. The alternation
comes from `Δ(u_σ) = sgn(σ) Δ(u)` and the uniqueness of the quotient (`Δ` is a non-zero-divisor).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Setup

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

/-- Polynomials with coefficients in `I` have vanishing `p`-th powers. -/
lemma pow_eq_zero_of_mem_map {σ : Type*} {I : Ideal S} (hI : ∀ x ∈ I, x ^ p = 0) {f : MvPolynomial σ S}
    (hf : f ∈ I.map (C : S →+* MvPolynomial σ S)) : f ^ p = 0 := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
  rw [mem_map_C_iff] at hf
  rw [f.as_sum, sum_pow_char]
  refine sum_eq_zero fun m _ => ?_
  rw [monomial_pow, hI _ (hf m), monomial_zero]

lemma aeval_X_eq_eval_map {k : ℕ} (f : Polynomial S) (i : Fin k) :
    Polynomial.aeval (X i : MvPolynomial (Fin k) S) f = (f.map (C : S →+* MvPolynomial (Fin k) S)).eval (X i) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_eq]

lemma map_calN {k : ℕ} (A : Polynomial S) :
    (calN p A).map (C : S →+* MvPolynomial (Fin k) S) = nN p (A.map C) := by
  rw [calN, nN, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]

end Setup

/-! ## Lemma 3.4 (a) -/

/-- **Lemma 3.4 (a).** `Δ(u)^p` divides `∏_i 𝒩(u_i)`, and also `A(u_i)^b C(u_i) ∏_{j ≠ i} 𝒩(u_j)` for every
polynomial `C`. -/
theorem nilpotentA_of_prime : NilpotentA p := by
  intro _ S _ _ I A hIA k
  classical
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  set J := I.map (C : S →+* MvPolynomial (Fin k) S)
  have hJ : ∀ x ∈ J, x ^ p = 0 := fun x hx => pow_eq_zero_of_mem_map hIA.1 hx
  have hAm : ∀ n, (A.map (C : S →+* MvPolynomial (Fin k) S)).coeff n ∈ J := fun n => by
    rw [Polynomial.coeff_map]; exact Ideal.mem_map_of_mem _ (hIA.2 n)
  have hN : ∀ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A) =
      (nN p (A.map C)).eval (X i) := fun i => by rw [aeval_X_eq_eval_map, map_calN]
  refine ⟨?_, fun Cp i => ?_⟩
  · simp only [hN]
    exact vdm_pow_dvd_prod hp1 hJ hAm (fun i => X i)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := i.pos; omega⟩
    set σ := (Fin.cycleRange i).symm
    have h := vdm_pow_dvd_mul_prod hp1 hJ k' (A.map C) hAm (fun t => X (σ t))
      ((Cp.map (C : S →+* MvPolynomial (Fin (k' + 1)) S)).eval (X i))
    have hσ0 : σ 0 = i := Fin.cycleRange_symm_zero i
    have hσs : ∀ j, σ j.succ = i.succAbove j := Fin.cycleRange_symm_succ i
    simp only [hσ0, hσs] at h
    have hv : vdm (fun t => (X (σ t) : MvPolynomial (Fin (k' + 1)) S)) ^ p =
        ((Equiv.Perm.sign σ : MvPolynomial _ S)) ^ p * vdm (fun t => (X t : MvPolynomial (Fin (k' + 1)) S)) ^ p := by
      rw [← mul_pow]; congr 1; exact vdm_comp_perm (fun t => X t) σ
    rw [hv] at h
    have hu : IsUnit ((Equiv.Perm.sign σ : MvPolynomial (Fin (k' + 1)) S) ^ p) := by
      refine IsUnit.pow _ ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    have h' := hu.mul_left_dvd.1 h
    have herase : ∏ j ∈ univ.erase i, Polynomial.aeval (X j : MvPolynomial (Fin (k' + 1)) S) (calN p A) =
        ∏ j : Fin k', (nN p (A.map C)).eval (X (i.succAbove j)) := by
      have := Fin.prod_univ_succAbove (fun j => if j = i then 1 else
        Polynomial.aeval (X j : MvPolynomial (Fin (k' + 1)) S) (calN p A)) i
      rw [if_pos rfl, one_mul] at this
      rw [← prod_erase_mul univ (fun j => if j = i then 1 else
        Polynomial.aeval (X j : MvPolynomial (Fin (k' + 1)) S) (calN p A)) (mem_univ i), if_pos rfl, mul_one] at this
      rw [show ∏ j ∈ univ.erase i, Polynomial.aeval (X j : MvPolynomial (Fin (k' + 1)) S) (calN p A) =
          ∏ j ∈ univ.erase i, (if j = i then 1 else
            Polynomial.aeval (X j : MvPolynomial (Fin (k' + 1)) S) (calN p A)) from
          prod_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)], this]
      refine prod_congr rfl fun j _ => ?_
      rw [if_neg (Fin.succAbove_ne i j), hN]
    rw [herase, aeval_X_eq_eval_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
      Polynomial.eval_pow]
    exact h'

/-! ## Lemma 3.4 (b) -/

lemma perm_eq_one_of_le {k : ℕ} (τ : Equiv.Perm (Fin k)) (h : ∀ t, (τ t : ℕ) ≤ t) : τ = 1 := by
  have hsum : ∑ t, (τ t : ℕ) = ∑ t : Fin k, (t : ℕ) := Equiv.sum_comp τ (fun t : Fin k => (t : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (s := univ) (fun t _ => h t)).1 hsum
  ext t
  exact this t (mem_univ t)

lemma sum_fin_val (k : ℕ) : ∑ t : Fin k, (t : ℕ) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => t) k, Finset.sum_range_id, Nat.choose_two_right]

section CoeffB

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

/-- `[u^(n-1)] 𝒩 = -n P_n(A)` when `p ∤ n`. -/
lemma calN_coeff_eq {n : ℕ} (hn : (n : ZMod p) ≠ 0) (A : Polynomial S) :
    (calN p A).coeff (n - 1) = -(algebraMap (ZMod p) S (n : ZMod p)) * P p n A := by
  rw [P, calN]
  have h1 : algebraMap (ZMod p) S (n : ZMod p) * algebraMap (ZMod p) S ((n : ZMod p)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hn, map_one]
  linear_combination (-(A ^ (p - 1) * Polynomial.derivative A).coeff (n - 1)) * h1

/-- The coefficient of `u^e` in `Δ(u)^p Q`. -/
lemma coeff_vdm_pow_mul {k : ℕ} (Q : MvPolynomial (Fin k) S) (e : Fin k →₀ ℕ) :
    (vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p * Q).coeff e =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : S) *
        (if permExpo p σ ≤ e then Q.coeff (e - permExpo p σ) else 0) := by
  classical
  rw [vdm_X_pow_eq, sum_mul, coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) = C ((Equiv.Perm.sign σ : ℤ) : S) by
    simp, coeff_C_mul, coeff_monomial_mul', one_mul]

end CoeffB

section PartB

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

lemma natCast_sub_ne_zero {i l : ℕ} (hl : 1 ≤ l ∧ l ≤ p - 1) :
    (((i + 1) * p - l : ℕ) : ZMod p) = -(l : ZMod p) ∧ (l : ZMod p) ≠ 0 := by
  have hp1 := hp.out.one_lt
  have hle : l ≤ (i + 1) * p := le_trans (by omega) (Nat.le_mul_of_pos_left p (Nat.succ_pos i))
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_sub hle]; push_cast; rw [ZMod.natCast_self, mul_zero, zero_sub]
  · rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega) h; omega

/-- The exponent `b - l`. -/
noncomputable def lowExp (p : ℕ) {k : ℕ} (l : Fin k → ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i

/-- The main formula of Lemma 3.4 (b). -/
lemma coeff_quotient_eq {k : ℕ} (A : Polynomial S) (l : Fin k → ℕ) (Q : MvPolynomial (Fin k) S)
    (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1)
    (hQ : ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A) =
      vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p * Q) :
    Q.coeff (lowExp p l) = algebraMap (ZMod p) S (∏ i, (l i : ZMod p)) * Pprod p l A := by
  classical
  have hp1 := hp.out.one_lt
  set e : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ((i : ℕ) + 1) * p - l i - 1
  have h := congrArg (fun F : MvPolynomial (Fin k) S => F.coeff e) hQ
  rw [coeff_prod_aeval_X, coeff_vdm_pow_mul] at h
  -- left side
  have hL : ∀ i : Fin k, (calN p A).coeff (e i) = algebraMap (ZMod p) S (l i : ZMod p) * P p (((i : ℕ) + 1) * p - l i) A := by
    intro i
    obtain ⟨h1, h2⟩ := natCast_sub_ne_zero (i := (i : ℕ)) (hl i)
    have : e i = ((i : ℕ) + 1) * p - l i - 1 := rfl
    rw [this, calN_coeff_eq (by rw [h1]; exact neg_ne_zero.2 h2), h1, map_neg, neg_neg]
  simp only [hL, prod_mul_distrib, ← map_prod] at h
  -- right side: only the identity survives
  rw [sum_eq_single (1 : Equiv.Perm (Fin k))] at h
  · have hle : permExpo p (1 : Equiv.Perm (Fin k)) ≤ e := by
      intro t
      rw [permExpo_apply]
      simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, id, e, Finsupp.coe_equivFunOnFinite_symm]
      have := (hl t).2
      have h3 : ((t : ℕ) + 1) * p = (t : ℕ) * p + p := by ring
      rw [h3, mul_comm]; omega
    rw [if_pos hle, Equiv.Perm.sign_one] at h
    have hexp : e - permExpo p (1 : Equiv.Perm (Fin k)) = lowExp p l := by
      ext t
      rw [Finsupp.tsub_apply, permExpo_apply]
      simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, id, e, lowExp, Finsupp.coe_equivFunOnFinite_symm]
      have := (hl t).2
      have h3 : ((t : ℕ) + 1) * p = (t : ℕ) * p + p := by ring
      rw [h3, mul_comm p]; omega
    rw [hexp] at h
    simp only [Units.val_one, Int.cast_one, one_mul] at h
    exact h.symm
  · intro σ _ hσ
    rw [if_neg, mul_zero]
    intro hle
    apply hσ
    have : σ.symm = 1 := by
      refine perm_eq_one_of_le σ.symm fun t => ?_
      have h5 : p * (σ.symm t : ℕ) ≤ ((t : ℕ) + 1) * p - l t - 1 := by
        have := hle t; rw [permExpo_apply] at this; exact this
      by_contra hc
      push Not at hc
      have h4 : ((t : ℕ) + 1) * p ≤ p * (σ.symm t : ℕ) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left p hc
      have h6 : 1 ≤ ((t : ℕ) + 1) * p := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    rw [← Equiv.Perm.inv_def] at this
    exact inv_eq_one.1 this
  · simp

/-- The vanishing statement of Lemma 3.4 (b). -/
lemma prod_P_eq_zero {k : ℕ} (A : Polynomial S) (Q : MvPolynomial (Fin k) S)
    (hQ : ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A) =
      vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p * Q)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i ∧ ¬ p ∣ n i) (hsum : ∑ i, n i / p < k.choose 2) :
    ∏ i, P p (n i) A = 0 := by
  classical
  set e : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => n i - 1
  have h := congrArg (fun F : MvPolynomial (Fin k) S => F.coeff e) hQ
  rw [coeff_prod_aeval_X, coeff_vdm_pow_mul] at h
  have hn0 : ∀ i, (n i : ZMod p) ≠ 0 := fun i => by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact (hn i).2
  have hL : ∀ i : Fin k, (calN p A).coeff (e i) = -(algebraMap (ZMod p) S (n i : ZMod p)) * P p (n i) A :=
    fun i => calN_coeff_eq (hn0 i) A
  simp only [hL, prod_mul_distrib] at h
  rw [sum_eq_zero] at h
  · have hu : IsUnit (∏ i, -(algebraMap (ZMod p) S (n i : ZMod p))) := by
      refine IsUnit.prod_iff.2 fun i _ => ?_
      refine IsUnit.neg ?_
      exact (Ne.isUnit (hn0 i)).map _
    exact (hu.mul_right_eq_zero).1 h
  · intro σ _
    rw [if_neg, mul_zero]
    intro hle
    have hb : ∀ t, ((σ.symm t : Fin k) : ℕ) ≤ n t / p := fun t => by
      have h5 : p * (σ.symm t : ℕ) ≤ n t - 1 := by
        have := hle t; rw [permExpo_apply] at this; exact this
      rw [Nat.le_div_iff_mul_le hp.out.pos, mul_comm]
      have := (hn t).1; omega
    have h1 : ∑ t, ((σ.symm t : Fin k) : ℕ) = k.choose 2 := by
      rw [Equiv.sum_comp σ.symm (fun t : Fin k => (t : ℕ)), sum_fin_val]
    have h2 := Finset.sum_le_sum (s := univ) fun t _ => hb t
    omega

lemma rename_prod_aeval {k : ℕ} (f : Polynomial S) (σ : Equiv.Perm (Fin k)) :
    rename σ (∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) f) =
      ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) f := by
  rw [map_prod]
  have : ∀ i, rename σ (Polynomial.aeval (X i : MvPolynomial (Fin k) S) f) =
      Polynomial.aeval (X (σ i) : MvPolynomial (Fin k) S) f := fun i => by
    rw [← Polynomial.aeval_algHom_apply, rename_X]
  simp only [this]
  exact Equiv.prod_comp σ (fun i => Polynomial.aeval (X i : MvPolynomial (Fin k) S) f)

/-- The alternation statement of Lemma 3.4 (b). -/
lemma Pprod_comp_perm {k : ℕ} (A : Polynomial S) (Q : MvPolynomial (Fin k) S)
    (hQ : ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A) =
      vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p * Q)
    (l : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    Pprod p (l ∘ σ) A = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • Pprod p l A := by
  classical
  have hl' : ∀ i, 1 ≤ (l ∘ σ) i ∧ (l ∘ σ) i ≤ p - 1 := fun i => hl (σ i)
  have hm1 := coeff_quotient_eq A l Q hl hQ
  have hm2 := coeff_quotient_eq A (l ∘ σ) Q hl' hQ
  have hprod : ∏ i, ((l ∘ σ) i : ZMod p) = ∏ i, (l i : ZMod p) := Equiv.prod_comp σ (fun i => (l i : ZMod p))
  rw [hprod] at hm2
  have hu : IsUnit (algebraMap (ZMod p) S (∏ i, (l i : ZMod p))) := by
    refine (IsUnit.map _ ?_)
    refine isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => ?_)
    exact (natCast_sub_ne_zero (i := 0) (hl i)).2
  rcases hp.out.eq_two_or_odd' with h2 | hodd
  · -- `p = 2`: all `l_i = 1`, and signs do not matter in characteristic `2`
    subst h2
    have hl1 : l ∘ σ = l := by funext i; have := hl (σ i); have := hl i; simp only [Function.comp_apply]; omega
    rw [hl1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs]; simp
    · rw [hs]
      have h2 : ((2 : ℕ) : S) = 0 := by
        rw [← map_natCast (algebraMap (ZMod 2) S) 2, ZMod.natCast_self, map_zero]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      push_cast at h2
      linear_combination (Pprod 2 l A) * h2
  · -- `p` odd: `Q` is alternating
    have hsgn : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) ^ p =
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [hs]; simp
      · rw [hs]; simp [hodd.neg_one_pow]
    have hren := congrArg (rename σ) hQ
    rw [rename_prod_aeval, map_mul, map_pow, rename_vdm_X, mul_pow, hsgn, hQ, mul_assoc] at hren
    have hreg := (isRegular_vdm_X (S := S) k).pow p
    have hQσ : Q = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) * rename σ Q := by
      have := hreg.left (by rw [mul_left_comm]; exact hren.symm ▸ rfl :
        vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p * Q =
        vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p *
          (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) * rename σ Q))
      exact this
    have hmap : Finsupp.mapDomain σ (lowExp p (l ∘ σ)) = lowExp p l := by
      ext t
      have := Finsupp.mapDomain_apply_of_injective σ.injective (lowExp p (l ∘ σ)) (σ.symm t)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      simp [lowExp]
    have hc : Q.coeff (lowExp p l) = ((Equiv.Perm.sign σ : ℤ) : S) * Q.coeff (lowExp p (l ∘ σ)) := by
      conv_lhs => rw [hQσ]
      rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) S) = C ((Equiv.Perm.sign σ : ℤ) : S) by simp,
        coeff_C_mul, ← hmap, coeff_rename_mapDomain _ σ.injective]
    rw [hm1, hm2] at hc
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : S) * ((Equiv.Perm.sign σ : ℤ) : S) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have : algebraMap (ZMod p) S (∏ i, (l i : ZMod p)) * Pprod p (l ∘ σ) A =
        algebraMap (ZMod p) S (∏ i, (l i : ZMod p)) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) • Pprod p l A) := by
      rw [zsmul_eq_mul]
      linear_combination (-((Equiv.Perm.sign σ : ℤ) : S)) * hc +
        (-(algebraMap (ZMod p) S (∏ i, (l i : ZMod p)) * Pprod p (l ∘ σ) A)) * hs2
    exact hu.mul_left_cancel this

/-- **Lemma 3.4 (b).** `[∏_i u_i^(b - l_i)] ∏_i 𝒩(u_i)/Δ(u)^p = (∏_i l_i) 𝒫_l(A)`; `𝒫_l` is alternating in `l`; and
`∏_i P_(n_i)(A) = 0` if `n_i > 0`, `p ∤ n_i` and `∑_i ⌊n_i/p⌋ < binom(k, 2)`. -/
theorem nilpotentB_of_prime : NilpotentB p := by
  intro _ S _ _ I A hIA k
  obtain ⟨Q, hQ⟩ := (nilpotentA_of_prime (p := p) hp.out S I A hIA k).1
  refine ⟨fun l Q' hl hQ' => coeff_quotient_eq A l Q' hl hQ', fun l σ hl => Pprod_comp_perm A Q hQ l σ hl,
    fun n hn hsum => prod_P_eq_zero A Q hQ n hn hsum⟩

end PartB

end AlonTarsiFourP
