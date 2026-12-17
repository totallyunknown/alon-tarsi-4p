/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CayleyIdentities

/-!
# Corollary 3.19 (support sums)

**`supportSums : SupportSumsStatement p`** for odd `p`: for `s = db + r` with `0 ≤ d ≤ b`, `1 ≤ r ≤ b` and `|S| = d + 1`,
the sum of `h_s(m)` over the profiles with support `S` is `0` if `r < d` and `ε_d r!/d!` if `r ≥ d`.

The case `r ≥ d` is `supportSums_ge`. For `r < d`, `s = dp - a` with `a = d - r ≥ 1`, and `H_s` has weights at most
`q b - a b < q b` by Corollary 3.16 (b) (`wtLE_Hmom_sub`); so the top coefficient of `X_0^(b-r) H_s` on `S` vanishes
(`coeff_restrict_top`), and by `coeff_restrict_profiles` it is `(b-r)! (-1)^(s+d+1)` times the sum.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Corollary 3.19 for `r < d`.** -/
theorem supportSums_lt (hp2 : p ≠ 2) {s d r : ℕ} (hd : d ≤ p - 1) (hr1 : 1 ≤ r) (hrd : r < d)
    (hs : s = d * (p - 1) + r) (S : Finset (Fin p)) (hS : S.card = d + 1) :
    ∑ m ∈ (profiles p s).filter (fun m => seedSupport m = S), hcoef p s m = 0 := by
  classical
  have hp1 := hp.out.one_lt
  set k := p - 1 - r with hk
  set a := d - r with ha
  have hdp : d * p = d * (p - 1) + d := by
    rw [Nat.mul_sub_one]; have : d ≤ d * p := Nat.le_mul_of_pos_right _ (by omega); omega
  have hs' : s = d * p - a := by omega
  have hks : k + s = (d + 1) * (p - 1) := by rw [Nat.succ_mul]; omega
  have hseed := coeff_restrict_profiles hS hks (hcoef p s)
  rw [← H, filter_support_subset_eq hS (by omega)] at hseed
  set Q := X (i0 p) ^ k * Hmom p s with hQ
  have hwH := wtLE_Hmom_sub hp2 (d := d) (a := a) (by omega) (by omega) (by omega)
  rw [← hs'] at hwH
  have hwQ : WtLE ((((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) - a * ((p : ℤ) - 1)) Q := by
    have h1 : WtLE 0 (X (i0 p) ^ k : MvPolynomial (Fin p) (ZMod p)) := by
      rw [X_pow_eq_monomial]
      refine (wtLE_monomial _ _).mono ?_
      simp [Finsupp.weight_single, zw, i0]
    have := h1.mul hwH
    rwa [zero_add] at this
  have hb : (1 : ℤ) ≤ (p : ℤ) - 1 := by omega
  have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
  have hab : (1 : ℤ) ≤ (a : ℤ) * ((p : ℤ) - 1) := by nlinarith
  have hQw : ∀ α ∈ Q.support, weight α ≤ (d + 1).choose 2 * (p - 1) := fun α hα => by
    have := hwQ α hα
    rw [zw_weight_eq] at this
    rw [weight_eq_finsuppWeight]
    have : ((Finsupp.weight (momWeight p) α : ℕ) : ℤ) ≤ (((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  have hmom := coeff_restrict_top hS (by omega) hQw
  have hQtop : Q.coeff (topM p d) = 0 := by
    by_contra h
    have := hwQ _ (MvPolynomial.mem_support_iff.2 h)
    rw [zw_weight_eq, weight_topM hd] at this
    linarith
  rw [hQtop] at hmom
  have hcongr : (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ k * H p s - ofMoments p Q ∈
      truncIdeal (Fin p) (ZMod p) p := by
    rw [hQ, map_mul, map_pow, ofMoments_X0, ← mul_sub, ← neg_sub]
    exact Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2 (ofMoments_Hmom_sub _))
  rw [coeff_restrict_top_congr S hcongr, hmom] at hseed
  have hK : ((k ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hu : ((-1 : ZMod p) ^ (s + d + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  exact (mul_eq_zero.1 hseed.symm).resolve_left (mul_ne_zero hK hu)

/-- **Corollary 3.19 (support sums)** for odd `p`. -/
theorem supportSums (hp2 : p ≠ 2) : SupportSumsStatement p := by
  intro s d r _ _ hd hr1 hr hs S hS
  split_ifs with hrd
  · exact supportSums_lt hp2 hd hr1 hrd hs S hS
  · exact supportSums_ge hp2 hd hr1 hr (by omega) hs S hS

end AlonTarsiFourP
