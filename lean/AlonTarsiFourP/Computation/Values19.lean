/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 19`

* `Table19.classes19`: the 14 centred class representatives `B ⊂ 𝔽_19` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 19` of the computation (Section 7); `Table19.mult19`: the multiplicities `24/h_B`.
* `Table19.facts19`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 2796`), by kernel evaluation.
* `ClassValues19`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp19_eq`: `c_19 = 16`, from the class values (Lemma 6.1 is proved).
* `values19`: Theorem 1.2 at `p = 19`, `c_19 = 16` and `D_76/19^17 ≡ 11 (mod 19)`, from Proposition 3.11 at
  `p = 19` and the class values.
-/

namespace AlonTarsiFourP

namespace Table19

/-- The centred class representatives at `p = 19` and the values `𝒞(B) mod 19`. -/
def classes19 : List (List ℕ × ℕ) :=
  [([0,1,2,16],7), ([0,1,3,15],12), ([0,1,7,11],3), ([1,2,3,13],16), ([1,2,4,12],3), ([1,2,5,11],17),
   ([1,2,7,9],14), ([1,2,17,18],3), ([1,3,7,8],6), ([1,3,16,18],12), ([1,4,5,9],8), ([1,4,15,18],16),
   ([1,6,14,17],10), ([1,7,12,18],14)]

/-- The multiplicities `24/h_B`, in the order of `classes19`. -/
def mult19 : List ℕ := [24, 24, 8, 24, 24, 24, 24, 12, 24, 12, 24, 12, 24, 12]

/-- The table facts at `p = 19`, by kernel evaluation. -/
theorem facts19 : TableFacts 19 classes19 mult19 2796 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table19

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The class values at `p = 19` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_19` of the table, `𝒞(B) mod 19` has the listed value. -/
def ClassValues19 : Prop := ClassValuesP 19 Table19.classes19

/-- `c_19 = 16`, from the class values. -/
theorem cp19_eq (hdata : ClassValues19) : cp 19 = 16 := by
  rw [cp_of_table (by norm_num) Table19.facts19 hdata]
  decide

/-- **Theorem 1.2 at `p = 19`**: `c_19 = 16` and `D_76/19^17 ≡ 11 (mod 19)`, from Proposition 3.11 at
`p = 19` and the class values. -/
theorem values19 (halt : AlternatingStatement 19 4) (hdata : ClassValues19) :
    cp 19 = 16 ∧ (((D (4 * 19) / ((19 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 19) = 11 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp19_eq hdata, ?_⟩
  rw [h, cp19_eq hdata]
  decide

end AlonTarsiFourP
