/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.PhaseFunctional
import AlonTarsiFourP.FourColours.WeightNine
import AlonTarsiFourP.Computation.Order124
import AlonTarsiFourP.FourColours.PiZero
import AlonTarsiFourP.CyclicForms.KernelBasis
import AlonTarsiFourP.CyclicForms.TopCoefficientBasis

/-!
# Theorem 1.1 and Corollary 1.3 from the remaining statements

With Proposition 6.6 (`prop66`), `(R + T)^p = R + T` (`rtFrobenius`) and `π_0 Π = -9 Π + G'` (`piZero`) proved,
and with Theorem 3.6 (`kernelBasis`) and Corollary 3.7 (`topCoeff`), Theorem 1.1 rests on Theorem 4.6
(`DoubleStarStatement p 3`) and Theorem 3.13 (`ProductFormulaMomentStatement p 4`).

* `main_congruence` (**Theorem 1.1**).
* `order124_of_statements` (**Corollary 1.3**), with the class values of Table 3 (`ClassValues31`).
-/

namespace AlonTarsiFourP

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Theorem 1.1.** For a prime `p ≥ 7`, `p^17 ∣ D_(4p)` and `D_(4p)/p^17 ≡ 864 c_p (mod p)`, from Theorem 4.6
and the statements of Section 3 named in the hypotheses. -/
theorem main_congruence (hp7 : 7 ≤ p) (h46 : DoubleStarStatement p 3) (hprod : ProductFormulaMomentStatement p 4) :
    MainCongruence p :=
  have hbasis : KernelBasisStatement p 4 := kernelBasis (by norm_num) (by omega)
  main_of_sections hp7 h46 (prop66 hp7) hbasis (topCoeff (by omega)) rtFrobenius (piZero hp7 hbasis) hprod

/-- **Corollary 1.3.** `D_124 ≡ 27 · 31^17 (mod 31^18)`, `v_31(D_124) = 17`, `D_124 ≠ 0` and the Alon-Tarsi
conjecture holds at order `124`, from the hypotheses of `main_congruence` at `p = 31` and the class values of
Table 3. -/
theorem order124_of_statements (h46 : DoubleStarStatement 31 3) (hprod : ProductFormulaMomentStatement 31 4)
    (hdata : ClassValues31) :
    D 124 ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] ∧ padicValInt 31 (D 124) = 17 ∧
      D 124 ≠ 0 ∧ AlonTarsiOrders.alonTarsiEvenOdd 124 ≠ 0 :=
  order124_of_main (main_congruence (by norm_num) h46 hprod) hdata

end AlonTarsiFourP
