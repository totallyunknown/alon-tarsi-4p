/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 23`

* `Table23.classes23`: the 20 centred class representatives `B ⊂ 𝔽_23` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 23` of the computation (Section 7); `Table23.mult23`: the multiplicities `24/h_B`.
* `Table23.facts23`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 3972`), by kernel evaluation.
* `ClassValues23`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp23_eq`: `c_23 = 7`, from the class values (Lemma 6.1 is proved).
* `values23`: Theorem 1.2 at `p = 23`, `c_23 = 7` and `D_92/23^17 ≡ 22 (mod 23)`, from Proposition 3.11 at
  `p = 23` and the class values.
-/

namespace AlonTarsiFourP

namespace Table23

/-- The centred class representatives at `p = 23` and the values `𝒞(B) mod 23`. -/
def classes23 : List (List ℕ × ℕ) :=
  [([0,1,2,20],6), ([0,1,3,19],8), ([0,1,4,18],16), ([1,2,3,17],8), ([1,2,4,16],17), ([1,2,5,15],8),
   ([1,2,6,14],0), ([1,2,7,13],8), ([1,2,9,11],6), ([1,2,21,22],13), ([1,3,4,15],16), ([1,3,8,11],14),
   ([1,3,20,22],17), ([1,4,5,13],8), ([1,4,7,11],2), ([1,4,19,22],5), ([1,4,20,21],14), ([1,5,18,22],1),
   ([1,7,16,22],17), ([1,7,18,20],8)]

/-- The multiplicities `24/h_B`, in the order of `classes23`. -/
def mult23 : List ℕ := [24, 24, 24, 24, 24, 24, 24, 24, 24, 12, 24, 24, 12, 24, 24, 12, 24, 12, 12, 24]

/-- The table facts at `p = 23`, by kernel evaluation. -/
theorem facts23 : TableFacts 23 classes23 mult23 3972 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table23

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- The class values at `p = 23` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_23` of the table, `𝒞(B) mod 23` has the listed value. -/
def ClassValues23 : Prop := ClassValuesP 23 Table23.classes23

/-- `c_23 = 7`, from the class values. -/
theorem cp23_eq (hdata : ClassValues23) : cp 23 = 7 := by
  rw [cp_of_table (by norm_num) Table23.facts23 hdata]
  decide

/-- **Theorem 1.2 at `p = 23`**: `c_23 = 7` and `D_92/23^17 ≡ 22 (mod 23)`, from Proposition 3.11 at
`p = 23` and the class values. -/
theorem values23 (halt : AlternatingStatement 23 4) (hdata : ClassValues23) :
    cp 23 = 7 ∧ (((D (4 * 23) / ((23 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 23) = 22 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp23_eq hdata, ?_⟩
  rw [h, cp23_eq hdata]
  decide

end AlonTarsiFourP
