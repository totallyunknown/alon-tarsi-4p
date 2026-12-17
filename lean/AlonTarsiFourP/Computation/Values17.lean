/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 17`

* `Table17.classes17`: the 11 centred class representatives `B ⊂ 𝔽_17` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 17` of the computation (Section 7); `Table17.mult17`: the multiplicities `24/h_B`.
* `Table17.facts17`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 1530`), by kernel evaluation.
* `ClassValues17`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp17_eq`: `c_17 = 0`, from the class values (Lemma 6.1 is proved).
* `values17`: Theorem 1.2 at `p = 17`, `c_17 = 0` and `D_68/17^17 ≡ 0 (mod 17)`, from Proposition 3.11 at
  `p = 17` and the class values.
-/

namespace AlonTarsiFourP

namespace Table17

/-- The centred class representatives at `p = 17` and the values `𝒞(B) mod 17`. -/
def classes17 : List (List ℕ × ℕ) :=
  [([0,1,2,14],1), ([0,1,3,13],9), ([1,2,3,11],1), ([1,2,4,10],10), ([1,2,6,8],11), ([1,2,15,16],0),
   ([1,3,5,8],12), ([1,3,14,16],13), ([1,4,13,16],7), ([1,4,14,15],4), ([1,5,12,16],15)]

/-- The multiplicities `24/h_B`, in the order of `classes17`. -/
def mult17 : List ℕ := [24, 24, 24, 24, 24, 12, 24, 12, 6, 24, 12]

/-- The table facts at `p = 17`, by kernel evaluation. -/
theorem facts17 : TableFacts 17 classes17 mult17 1530 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table17

instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The class values at `p = 17` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_17` of the table, `𝒞(B) mod 17` has the listed value. -/
def ClassValues17 : Prop := ClassValuesP 17 Table17.classes17

/-- `c_17 = 0`, from the class values. -/
theorem cp17_eq (hdata : ClassValues17) : cp 17 = 0 := by
  rw [cp_of_table (by norm_num) Table17.facts17 hdata]
  decide

/-- **Theorem 1.2 at `p = 17`**: `c_17 = 0` and `D_68/17^17 ≡ 0 (mod 17)`, from Proposition 3.11 at
`p = 17` and the class values. -/
theorem values17 (halt : AlternatingStatement 17 4) (hdata : ClassValues17) :
    cp 17 = 0 ∧ (((D (4 * 17) / ((17 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 17) = 0 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp17_eq hdata, ?_⟩
  rw [h, cp17_eq hdata]
  decide

end AlonTarsiFourP
