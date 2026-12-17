/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Assembly.FromSections
import AlonTarsiFourP.BlockReduction.OrdersTwoKP
import AlonTarsiFourP.BlockReduction.DoubleStarTheorem
import AlonTarsiFourP.CyclicForms.Lowering

/-!
# Theorem 1.1, Corollary 1.3 and Corollary 4.8 with Theorem 4.6 proved

With Theorem 4.6 (`doubleStar`) the main results depend only on the product formula (Theorem 3.13), and through
`productFormula_of_alternating` only on Proposition 3.11 (`AlternatingStatement`):

* `mainCongruence` (**Theorem 1.1**) for every prime `p ≥ 7`;
* `order124_of_alt` (**Corollary 1.3**) from Proposition 3.11 at `p = 31` and the class values at `p = 31`;
* `cor48_of` (**Corollary 4.8**).
-/

namespace AlonTarsiFourP

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Theorem 1.1** from the product formula (Theorem 3.13). -/
theorem mainCongruence (hp7 : 7 ≤ p) (hprod : ProductFormulaMomentStatement p 4) : MainCongruence p :=
  main_congruence hp7 (doubleStar_four hp7) hprod

/-- **Theorem 1.1** from Proposition 3.11. -/
theorem mainCongruence_of_alt (hp7 : 7 ≤ p) (halt : AlternatingStatement p 4) : MainCongruence p :=
  mainCongruence hp7 (productFormula_of_alternating (by norm_num) (by omega) halt)

/-- **Corollary 1.3** from Proposition 3.11 at `p = 31` and the class values. -/
theorem order124_of_alt (halt : AlternatingStatement 31 4) (hdata : ClassValues31) :
    D 124 ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] ∧ padicValInt 31 (D 124) = 17 ∧
      D 124 ≠ 0 ∧ AlonTarsiOrders.alonTarsiEvenOdd 124 ≠ 0 :=
  order124_of_main (mainCongruence_of_alt (by norm_num) halt) hdata

/-- **Corollary 4.8** from the product formula at `d = 2k`. -/
theorem cor48_of {k : ℕ} (hk : 3 ≤ k) (hpk : 2 * k + 1 < p) (hprod : ProductFormulaMomentStatement p (2 * k)) :
    (p : ℤ) ^ (2 * k ^ 2 + 5 * k) ∣ D (2 * k * p) :=
  cor48 hk hpk (doubleStar ⟨by omega, by rw [show 2 * k - 1 + 1 = 2 * k by omega]; exact even_two_mul k,
    by omega⟩ (by omega)) hprod

/-- **Corollary 4.8** from Proposition 3.11 at `d = 2k`. -/
theorem cor48_of_alt {k : ℕ} (hk : 3 ≤ k) (hpk : 2 * k + 1 < p) (halt : AlternatingStatement p (2 * k)) :
    (p : ℤ) ^ (2 * k ^ 2 + 5 * k) ∣ D (2 * k * p) :=
  cor48_of hk hpk (productFormula_of_alternating (by omega) (by omega) halt)

end AlonTarsiFourP
