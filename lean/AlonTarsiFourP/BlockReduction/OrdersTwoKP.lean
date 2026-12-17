/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Residue.Constancy

/-!
# Corollary 4.8

**Corollary 4.8.** Let `k ≥ 3` and `p > 2k + 1`. Then `p^(2k^2 + 5k)` divides `D_(2kp)`.

Formalised from the statement of Theorem 4.6 for `d = 2k` (`DoubleStarStatement p (2k - 1)`) and Theorem 3.13
(`ProductFormulaMomentStatement p (2k)`): `H_(dp)` has weight `binom(d+1, 2) b`, which is less than the weight
`(d-1)^2 b` needed by the phases (Lemma 4.7), so `ℱ_H = 0`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma Hmom_weight {d : ℕ} (hd : d ≤ p - 1) (hprod : ProductFormulaMomentStatement p d) :
    ∀ α ∈ (Hmom p (d * p)).support, weight α = (d + 1).choose 2 * (p - 1) := by
  intro α hα
  rw [hprod] at hα
  have hα' : α ∈ (basisForm p (topIndex d)).support := by
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    intro h; apply hα; rw [coeff_C_mul, h, mul_zero]
  have hlt : ∀ i : Fin d, topIndex d i < ((i : ℕ) + 1) * p := by
    intro i; simp only [topIndex]; have := hp.out.one_lt; nlinarith
  have h := basisForm_isWeightedHomogeneous (p := p) (topIndex d) hlt
  rw [weight_eq_finsuppWeight, h (MvPolynomial.mem_support_iff.mp hα')]
  simp only [topIndex]
  have : ∀ i : Fin d, ((i : ℕ) + 1) * p - ((i : ℕ) + 1) = ((i : ℕ) + 1) * (p - 1) := by
    intro i; rw [Nat.mul_sub, mul_one]
  simp_rw [this, ← Finset.sum_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) d]
  clear hα hα' h this hlt hd hprod
  induction d with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]; ring

/-- **Corollary 4.8.** For `k ≥ 3` and `p > 2k + 1`, `p^(2k^2 + 5k)` divides `D_(2kp)`, from Theorem 4.6 at
`d = 2k` and Theorem 3.13. -/
theorem cor48 {k : ℕ} (hk : 3 ≤ k) (hpk : 2 * k + 1 < p) (h46 : DoubleStarStatement p (2 * k - 1))
    (hprod : ProductFormulaMomentStatement p (2 * k)) : (p : ℤ) ^ (2 * k ^ 2 + 5 * k) ∣ D (2 * k * p) := by
  classical
  have hd : 2 * k - 1 + 1 = 2 * k := by omega
  obtain ⟨hdvd, hcong⟩ := h46
  rw [← hd] at hprod
  -- `ℱ_H = 0` by the weights
  have hF : phaseF p (2 * k - 1) (Hmom p ((2 * k - 1 + 1) * p)) = 0 := by
    by_contra hne
    obtain ⟨ν, hν0⟩ := MvPolynomial.ne_zero_iff.mp hne
    have hν := MvPolynomial.mem_support_iff.mpr hν0
    obtain ⟨m, hm, hw, -⟩ := phase_weights (Hmom_weight (by omega) hprod) hν
    have hc2 : (2 * k - 1 + 1 + 1).choose 2 = (2 * k + 1).choose 2 := by rw [hd]
    have h1 : m * (p - 1) ≤ (2 * k + 1).choose 2 * (p - 1) := by rw [← hc2]; omega
    have h2 : m ≤ (2 * k + 1).choose 2 := Nat.le_of_mul_le_mul_right h1 (by have := hp.out.two_le; omega)
    have h3 : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
      rw [Nat.choose_two_right]
      have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
        rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have h4 : (2 * k - 1) ^ 2 ≤ m := hm
    rw [h3] at h2
    have h5 : (2 * k - 1) ^ 2 = 4 * k ^ 2 - 4 * k + 1 := by
      zify [show 1 ≤ 2 * k by omega, show 4 * k ≤ 4 * k ^ 2 by nlinarith]; ring
    nlinarith
  obtain ⟨𝓑, h𝓑⟩ := exists_binReps (p := p)
  have h0 := hcong 𝓑 h𝓑
  simp only [phaseFAt, hF, map_zero, mul_zero, Finset.sum_const_zero, neg_zero] at h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨c, hc⟩ := hdvd
  have hpos : (p : ℤ) ^ eExp (2 * k - 1 + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [hc, Int.mul_ediv_cancel_left _ hpos] at h0
  obtain ⟨c', hc'⟩ := h0
  have he : eExp (2 * k - 1 + 1) + 1 = 2 * k ^ 2 + 5 * k := by
    rw [hd, eExp, Nat.choose_two_right]
    have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    ring_nf; omega
  rw [show 2 * k * p = (2 * k - 1 + 1) * p by rw [hd], hc, hc', ← he, pow_succ]
  exact ⟨c', by ring⟩

end AlonTarsiFourP
