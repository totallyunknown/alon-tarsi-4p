/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CayleyModP

/-!
# Corollary 3.16 (b)

For odd `p`, `0 ≤ a ≤ d < p`:

* `cayley_mod`: for a profile `m` of border `dp - a`, `∑_(c_1, ..., c_a) h_dp(m + e_(c_1) + ⋯ + e_(c_a)) = (-d)^a
  h_(dp-a)(m)`, the terms with an entry `≥ p` omitted. From `cayley_coeff` at `N = C(m)`, divided by `p^B(dp)`: the
  left side reduces to the translations (`orbit_cayley`), terms with an entry `≥ p` vanish (Corollary 2.3), and
  `c_a/p^a ≡ (-d)^a` with `B(dp - a) = B(dp) - a`.
* `DS_iterate_H`: `(∑_j ∂_(x_j))^a H_dp = (-d)^a H_(dp-a)` in the seed variables.
* `ofMoments_pderiv_top`: in moments `∑_j ∂_(x_j) = ∂_(Y_b)`, since `∑_j j^i/i!` is `0` for `i < b` and
  `-1/b! = 1` for `i = b`.
* `borders_b`: `∂_(Y_b)^a H_dp = (-d)^a H_(dp-a)` in the truncated moment ring, and `wtLE_Hmom_sub`: the weights of
  `H_(dp-a)` are at most `q b - a b`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX permExp sgn)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The coefficient identity modulo `p` -/

lemma isRegular_circ (m : Fin p → ℕ) : IsRegular (∑ j, m j) (circ m) := by
  constructor
  · intro i
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => rfl
  · intro j
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ fun i => by simp [circ]

lemma G_div_eq_hcoef {d : ℕ} (hd : d < p) (m : Fin p → ℕ) (hsum : ∑ j, m j = d * p) :
    (((G (d * p) (circ m) / (p : ℤ) ^ (d + 1).choose 2 : ℤ)) : ZMod p) =
      if m ∈ profiles p (d * p) then hcoef p (d * p) m else 0 := by
  split_ifs with hm
  · rw [hcoef, B_dp hd (by omega)]
  · have : ∃ j, p ≤ m j := by
      by_contra h
      push Not at h
      exact hm (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 (h j), hsum⟩)
    obtain ⟨j, hj⟩ := this
    have hreg := isRegular_circ m
    rw [hsum] at hreg
    have hdvd := pow_q_succ_dvd_G hd (by omega) (circ m) hreg 0 j (by simpa [circ] using hj)
    have hdvd' := pow_q_dvd_G (p := p) hd (by omega : d ≤ p) (circ m)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)),
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

lemma sum_eS (c : Fin p) : ∑ j, eS c j = 1 := by
  simp [eS]

/-- **The coefficient identity of Corollary 3.16 (b).** -/
theorem cayley_mod (hp2 : p ≠ 2) {d a : ℕ} (hd : d < p) (had : a ≤ d) (m : Fin p → ℕ)
    (hm : m ∈ profiles p (d * p - a)) :
    ∑ c : Fin a → Fin p, (if m + ∑ i, eS (c i) ∈ profiles p (d * p) then hcoef p (d * p) (m + ∑ i, eS (c i))
      else 0) = (-(d : ZMod p)) ^ a * hcoef p (d * p - a) m := by
  have hp1 := hp.out.one_lt
  set q := (d + 1).choose 2 with hq
  have hadp : a ≤ d * p := le_trans had (Nat.le_mul_of_pos_right _ (by omega))
  have haq : a ≤ q := by
    rw [hq, Nat.choose_two_right, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0; omega
    · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
  have hms : ∑ j, m j = d * p - a := (mem_filter.1 hm).2
  have hc := cayley_coeff (p := p) (d * p) a hadp (Ncirc m)
  have h1 := congrArg (fun z : ℤ => ((z / (p : ℤ) ^ q : ℤ) : ZMod p)) hc
  rw [orbit_cayley hp2 (d * p) q a m (fun T => pow_q_dvd_G hd (by omega : d ≤ p) T)] at h1
  have hsumc : ∀ c : Fin a → Fin p, ∑ j, (m + ∑ i, eS (c i)) j = d * p := by
    intro c
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [sum_add_distrib, hms, sum_comm]
    simp only [sum_eS, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hR : (((∏ i ∈ range a, ∏ j ∈ range p, ((d * p - i + j : ℕ) : ℤ)) * G (d * p - a) (tabOf (Ncirc m))) /
      (p : ℤ) ^ q : ℤ) = (-(d : ZMod p)) ^ a * hcoef p (d * p - a) m := by
    obtain ⟨cd, hcd⟩ := (cayleyConst_div (p := p) hd had).1
    have hcv := (cayleyConst_div (p := p) hd had).2
    rw [hcd, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))] at hcv
    have hB := B_dp_sub (p := p) hd had
    obtain ⟨gd, hgd⟩ := pow_B_dvd_G (p := p) (d * p - a) (circ m)
    rw [hB] at hgd
    rw [tabOf_Ncirc, hcd, hgd, show (p : ℤ) ^ a * cd * ((p : ℤ) ^ (q - a) * gd) = (p : ℤ) ^ q * (cd * gd) by
      rw [show (p : ℤ) ^ q = (p : ℤ) ^ a * (p : ℤ) ^ (q - a) by rw [← pow_add, Nat.add_sub_cancel' haq]]; ring,
      Int.mul_ediv_cancel_left _ (pow_ne_zero _
        (by exact_mod_cast hp.out.ne_zero)), Int.cast_mul, hcv, hcoef, hB, hgd,
      Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))]
  rw [← hR, ← h1]
  exact sum_congr rfl fun c _ => (G_div_eq_hcoef hd _ (hsumc c)).symm

end AlonTarsiFourP
