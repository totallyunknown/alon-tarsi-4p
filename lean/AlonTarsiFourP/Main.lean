/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Assembly.Final
import AlonTarsiFourP.Computation.Theorem12
import AlonTarsiFourP.UniversalSequence.UniversalSequence
import AlonTarsiFourP.CyclicForms.Alternating

/-!
# The main results without hypotheses on the theory

The final theorems of the paper, with Proposition 3.11 (`alternating`) inserted into the conditional forms:

* `theorem_1_1`: **Theorem 1.1**, `p^17 ∣ D_{4p}` and `D_{4p}/p^17 ≡ 864 c_p (mod p)` for every prime `p ≥ 7`;
* `theorem_1_2`: **Theorem 1.2**, the values of `c_p` and of `D_{4p}/p^17` modulo `p` for `7 ≤ p ≤ 31`, from the computed
  class values (`ClassValues7`, ..., `ClassValues31`, the only hypotheses, which are computer data);
* `corollary_1_3`: **Corollary 1.3**, `D_124 ≡ 27 · 31^17 (mod 31^18)`, `v_31(D_124) = 17`, `D_124 ≠ 0` and
  `L^e_124 ≠ L^o_124`, from the class values at `p = 31`;
* `corollary_4_8`: **Corollary 4.8**, `p^(2k^2+5k) ∣ D_{2kp}` for `k ≥ 3` and `p > 2k + 1`;
* `proposition_8_1`: **Proposition 8.1**, `c_p ≡ -T_{p-1}/45` and `D_{4p}/p^17 ≡ -(96/5) T_{p-1}`.
-/

namespace AlonTarsiFourP

/-- **Theorem 1.1.** For every prime `p ≥ 7`, `p^17` divides `D_{4p}` and `D_{4p}/p^17 ≡ 864 c_p (mod p)`. -/
theorem theorem_1_1 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) : MainCongruence p :=
  mainCongruence_of_alt hp7 (alternating (by omega) (by norm_num) (by omega))

/-- **Corollary 1.3.** From the computed class values at `p = 31`: `D_124 ≡ 27 · 31^17 (mod 31^18)`,
`v_31(D_124) = 17`, `D_124 ≠ 0`, and the numbers of even and odd Latin squares of order `124` differ. -/
theorem corollary_1_3 (hdata : ClassValues31) :
    D 124 ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] ∧ padicValInt 31 (D 124) = 17 ∧
      D 124 ≠ 0 ∧ AlonTarsiOrders.alonTarsiEvenOdd 124 ≠ 0 :=
  order124_of_alt (alternating (by norm_num) (by norm_num) (by norm_num)) hdata

/-- **Theorem 1.2.** From the computed class values at the eight primes `7 ≤ p ≤ 31`, the values of `c_p` and of
`D_{4p}/p^17` modulo `p`. -/
theorem theorem_1_2
    (d7 : ClassValues7) (d11 : ClassValues11) (d13 : ClassValues13) (d17 : ClassValues17) (d19 : ClassValues19)
    (d23 : ClassValues23) (d29 : ClassValues29) (d31 : ClassValues31) :
    (cp 7 = 0 ∧ (((D (4 * 7) / ((7 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 7) = 0) ∧
    (cp 11 = 3 ∧ (((D (4 * 11) / ((11 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 11) = 7) ∧
    (cp 13 = 11 ∧ (((D (4 * 13) / ((13 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 13) = 1) ∧
    (cp 17 = 0 ∧ (((D (4 * 17) / ((17 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 17) = 0) ∧
    (cp 19 = 16 ∧ (((D (4 * 19) / ((19 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 19) = 11) ∧
    (cp 23 = 7 ∧ (((D (4 * 23) / ((23 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 23) = 22) ∧
    (cp 29 = 18 ∧ (((D (4 * 29) / ((29 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 29) = 8) ∧
    (cp 31 = 1 ∧ (((D (4 * 31) / ((31 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 31) = 27) :=
  theorem12 (alternating (by norm_num) (by norm_num) (by norm_num))
    (alternating (by norm_num) (by norm_num) (by norm_num)) (alternating (by norm_num) (by norm_num) (by norm_num))
    (alternating (by norm_num) (by norm_num) (by norm_num)) (alternating (by norm_num) (by norm_num) (by norm_num))
    (alternating (by norm_num) (by norm_num) (by norm_num)) (alternating (by norm_num) (by norm_num) (by norm_num))
    (alternating (by norm_num) (by norm_num) (by norm_num)) d7 d11 d13 d17 d19 d23 d29 d31

/-- **Corollary 4.8.** For `k ≥ 3` and a prime `p > 2k + 1`, `p^(2k^2+5k)` divides `D_{2kp}`. -/
theorem corollary_4_8 {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) (hpk : 2 * k + 1 < p) :
    (p : ℤ) ^ (2 * k ^ 2 + 5 * k) ∣ D (2 * k * p) :=
  cor48_of_alt hk hpk (alternating (by omega) (by omega) (by omega))

/-- **Proposition 8.1.** For every prime `p ≥ 7`, `T_{p-1}` is an integer `z` with `c_p ≡ -z/45` and
`D_{4p}/p^17 ≡ -(96/5) z (mod p)`. -/
theorem proposition_8_1 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∃ z : ℤ, Tn (p - 1) = z ∧ cp p = -(z : ZMod p) / 45 ∧
      (((D (4 * p) / (p : ℤ) ^ 17 : ℤ)) : ZMod p) = -(96 / 5 : ZMod p) * z :=
  prop81_of_alt hp7 (alternating (by omega) (by norm_num) (by omega))

end AlonTarsiFourP
