/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 13`

* `Table13.classes13`: the 7 centred class representatives `B ⊂ 𝔽_13` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 13` of the computation (Section 7); `Table13.mult13`: the multiplicities `24/h_B`.
* `Table13.facts13`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 652`), by kernel evaluation.
* `ClassValues13`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp13_eq`: `c_13 = 11`, from the class values (Lemma 6.1 is proved).
* `values13`: Theorem 1.2 at `p = 13`, `c_13 = 11` and `D_52/13^17 ≡ 1 (mod 13)`, from Proposition 3.11 at
  `p = 13` and the class values.
-/

namespace AlonTarsiFourP

namespace Table13

/-- The centred class representatives at `p = 13` and the values `𝒞(B) mod 13`. -/
def classes13 : List (List ℕ × ℕ) :=
  [([0,1,2,10],2), ([0,1,3,9],5), ([1,2,3,7],12), ([1,2,11,12],1), ([1,3,4,5],7), ([1,3,10,12],5), ([1,5,8,12],6)]

/-- The multiplicities `24/h_B`, in the order of `classes13`. -/
def mult13 : List ℕ := [24, 8, 24, 12, 24, 12, 6]

/-- The table facts at `p = 13`, by kernel evaluation. -/
theorem facts13 : TableFacts 13 classes13 mult13 652 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table13

instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The class values at `p = 13` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_13` of the table, `𝒞(B) mod 13` has the listed value. -/
def ClassValues13 : Prop := ClassValuesP 13 Table13.classes13

/-- `c_13 = 11`, from the class values. -/
theorem cp13_eq (hdata : ClassValues13) : cp 13 = 11 := by
  rw [cp_of_table (by norm_num) Table13.facts13 hdata]
  decide

/-- **Theorem 1.2 at `p = 13`**: `c_13 = 11` and `D_52/13^17 ≡ 1 (mod 13)`, from Proposition 3.11 at
`p = 13` and the class values. -/
theorem values13 (halt : AlternatingStatement 13 4) (hdata : ClassValues13) :
    cp 13 = 11 ∧ (((D (4 * 13) / ((13 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 13) = 1 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp13_eq hdata, ?_⟩
  rw [h, cp13_eq hdata]
  decide

end AlonTarsiFourP
