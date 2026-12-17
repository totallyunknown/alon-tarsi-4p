/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 7`

* `Table7.classes7`: the 2 centred class representatives `B ⊂ 𝔽_7` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 7` of the computation (Section 7); `Table7.mult7`: the multiplicities `24/h_B`.
* `Table7.facts7`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 0`), by kernel evaluation.
* `ClassValues7`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp7_eq`: `c_7 = 0`, from the class values (Lemma 6.1 is proved).
* `values7`: Theorem 1.2 at `p = 7`, `c_7 = 0` and `D_28/7^17 ≡ 0 (mod 7)`, from Proposition 3.11 at
  `p = 7` and the class values.
-/

namespace AlonTarsiFourP

namespace Table7

/-- The centred class representatives at `p = 7` and the values `𝒞(B) mod 7`. -/
def classes7 : List (List ℕ × ℕ) :=
  [([0,1,2,4],0), ([1,2,5,6],0)]

/-- The multiplicities `24/h_B`, in the order of `classes7`. -/
def mult7 : List ℕ := [8, 12]

/-- The table facts at `p = 7`, by kernel evaluation. -/
theorem facts7 : TableFacts 7 classes7 mult7 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table7

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The class values at `p = 7` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_7` of the table, `𝒞(B) mod 7` has the listed value. -/
def ClassValues7 : Prop := ClassValuesP 7 Table7.classes7

/-- `c_7 = 0`, from the class values. -/
theorem cp7_eq (hdata : ClassValues7) : cp 7 = 0 := by
  rw [cp_of_table (by norm_num) Table7.facts7 hdata]
  decide

/-- **Theorem 1.2 at `p = 7`**: `c_7 = 0` and `D_28/7^17 ≡ 0 (mod 7)`, from Proposition 3.11 at
`p = 7` and the class values. -/
theorem values7 (halt : AlternatingStatement 7 4) (hdata : ClassValues7) :
    cp 7 = 0 ∧ (((D (4 * 7) / ((7 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 7) = 0 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp7_eq hdata, ?_⟩
  rw [h, cp7_eq hdata]
  decide

end AlonTarsiFourP
