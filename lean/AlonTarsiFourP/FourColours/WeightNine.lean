/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.Neutral
import AlonTarsiFourP.FourColours.TauValue
import AlonTarsiFourP.FourColours.RaisingWeights

/-!
# Lemma 6.3 and Proposition 6.6

* `phaseFormal_basisForm` (**Lemma 6.3** for the basis forms): `[∏ y_e^p r^b z^0] 𝒫_l(X) = τ ℛ 𝒫_l(f)` in the
  group algebra `𝔄`. By Lemma 6.2 (`extraction`) only `S = ∅` survives: a position of `𝖴` in `S` kills its phase
  (`gaTR_thetaS_of_U`), and `∅ ≠ S ⊂ 𝖳` is handled by the change of the double star (`gaTR_Pprod_fS_of_T`).
* `prop66` (**Proposition 6.6**, second formula, in the form `Prop66Statement`):
  `ℱ_(𝒫_l) = c_p det(binom(l_i - 1, j))/24 = (Δ(l)/288) c_p`, from Lemma 5.3 (`trivial_seeds`) and the first
  formula (`gaTR_Pprod`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma fS_empty : fS p ∅ = fser p := by
  rw [fS, fser]
  congr 1

/-- **Lemma 6.3** for the basis forms: `[∏_e y_e^p r^b z^0] 𝒫_l(X) = τ ℛ 𝒫_l(f)`. -/
theorem phaseFormal_basisForm (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    (phaseFormal p 3 (basisForm p l)).coeff (phaseTop p 3) = gaTR (Pprod p l (fser p)) := by
  classical
  rw [phaseFormal, extraction _ (momentEval_basisForm_isHomogeneous l)]
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.card_empty, pow_zero, one_mul, thetaS_momentEval,
      aeval_basisForm_of_nilp (nilpHyp_fS ∅ (by simp)) l hl, fS_empty]
  · intro S _ hS
    by_cases hU : ∃ e ∈ S, e.1 ≠ 0 ∧ e.2 ≠ 0
    · obtain ⟨e, he, h1, h2⟩ := hU
      have hpos : uPos (e.1.pred h1, e.2.pred h2) = e := by simp [uPos]
      rw [gaTR_thetaS_of_U S _ (hpos ▸ he), mul_zero]
    · push Not at hU
      have hT : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0 := by
        intro e he
        by_contra h
        push Not at h
        exact h.2 (hU e he h.1)
      rw [thetaS_momentEval, aeval_basisForm_of_nilp (nilpHyp_fS S hT) l hl,
        gaTR_Pprod_fS_of_T S hT (Finset.nonempty_iff_ne_empty.mpr hS) l hl, mul_zero]
  · intro h; exact absurd (Finset.empty_mem_powerset _) h

lemma vdm_sub_one (e : Fin 4 → ZMod p) : vdm (fun i => e i - 1) = vdm e := by
  simp only [vdm_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp only [vdm, Finset.univ_eq_empty, Finset.prod_empty]
  ring

/-- **Proposition 6.6.** For `l ∈ basisIndex` with `∑_i l_i = b + 10`,
`ℱ_(𝒫_l) = c_p det(binom(l_i - 1, j))/24`. -/
theorem prop66 (hp7 : 7 ≤ p) : Prop66Statement p := by
  intro l hl hsum
  obtain ⟨hle, -, -, -⟩ := basisIndex_facts hl
  have hhom := basisForm_hom_weight hl
  have hG : ∀ α ∈ (basisForm p l).support, weight α = 9 * (p - 1) := by
    intro α hα
    rw [weight_eq_finsuppWeight, hhom (MvPolynomial.mem_support_iff.mp hα), hsum]
    have := hp.out.two_le
    omega
  rw [trivial_seeds hG, phaseFormal_basisForm l hle, gaTR_Pprod hp7 l hle hsum]
  -- the binomial determinant
  have hdet : (Matrix.of fun i j : Fin 4 => (((l i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det =
      ((binomDet fun i => l i - 1 : ℤ) : ZMod p) := by
    rw [binomDet, ← eq_intCast (Int.castRingHom (ZMod p)), RingHom.map_det (Int.castRingHom (ZMod p))]
    congr 1
    ext i j
    simp
  have h12 : (12 : ZMod p) * ((binomDet fun i => l i - 1 : ℤ) : ZMod p) = vdm fun i => (l i : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) (twelve_mul_binomDet fun i => l i - 1)
    simp only [Int.cast_mul, Int.cast_ofNat] at this
    rw [this]
    have hc : (((vdm fun i => ((l i - 1 : ℕ) : ℤ)) : ℤ) : ZMod p) = vdm fun i => (l i : ZMod p) - 1 := by
      simp only [vdm, Int.cast_prod, Int.cast_sub, Int.cast_natCast]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.cast_sub (hle j).1, Nat.cast_sub (hle i).1, Nat.cast_one]
    rw [hc, vdm_sub_one]
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this
    omega
  have h12ne : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h24ne : (24 : ZMod p) ≠ 0 := by
    rw [show (24 : ZMod p) = 2 * 12 by norm_num]; exact mul_ne_zero h2 h12ne
  rw [hdet, neg_mul, neg_neg]
  have hB : ((binomDet fun i => l i - 1 : ℤ) : ZMod p) = (vdm fun i => (l i : ZMod p)) * 12⁻¹ := by
    rw [← h12]; field_simp
  rw [hB, show (288 : ZMod p) = 12 * 24 by norm_num, mul_inv]
  ring

end AlonTarsiFourP
