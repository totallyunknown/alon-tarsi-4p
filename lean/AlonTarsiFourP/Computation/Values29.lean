/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 29`

* `Table29.classes29`: the 33 centred class representatives `B ⊂ 𝔽_29` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 29` of the computation (Section 7); `Table29.mult29`: the multiplicities `24/h_B`.
* `Table29.facts29`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 10596`), by kernel evaluation.
* `ClassValues29`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp29_eq`: `c_29 = 18`, from the class values (Lemma 6.1 is proved).
* `values29`: Theorem 1.2 at `p = 29`, `c_29 = 18` and `D_116/29^17 ≡ 8 (mod 29)`, from Proposition 3.11 at
  `p = 29` and the class values.
-/

namespace AlonTarsiFourP

namespace Table29

/-- The centred class representatives at `p = 29` and the values `𝒞(B) mod 29`. -/
def classes29 : List (List ℕ × ℕ) :=
  [([0,1,2,26],21), ([0,1,3,25],4), ([0,1,4,24],3), ([0,1,8,20],6), ([1,2,3,23],15), ([1,2,4,22],28),
   ([1,2,5,21],27), ([1,2,6,20],27), ([1,2,7,19],9), ([1,2,8,18],24), ([1,2,9,17],18), ([1,2,10,16],2),
   ([1,2,12,14],11), ([1,2,27,28],27), ([1,3,4,21],13), ([1,3,5,20],17), ([1,3,8,17],20), ([1,3,11,14],9),
   ([1,3,12,13],19), ([1,3,26,28],17), ([1,4,5,19],24), ([1,4,7,17],8), ([1,4,25,28],26), ([1,4,26,27],18),
   ([1,5,7,16],9), ([1,5,9,14],3), ([1,5,11,12],4), ([1,5,24,28],0), ([1,7,24,26],25), ([1,8,21,28],22),
   ([1,9,20,28],28), ([1,12,17,28],10), ([1,12,18,27],15)]

/-- The multiplicities `24/h_B`, in the order of `classes29`. -/
def mult29 : List ℕ := [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 12, 24, 24, 24, 24, 24, 12, 24, 24, 12, 24, 24, 24, 24, 12, 24, 12, 12, 6, 24]

/-- The table facts at `p = 29`, by kernel evaluation. -/
theorem facts29 : TableFacts 29 classes29 mult29 10596 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table29

instance fact_prime_29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- The class values at `p = 29` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_29` of the table, `𝒞(B) mod 29` has the listed value. -/
def ClassValues29 : Prop := ClassValuesP 29 Table29.classes29

/-- `c_29 = 18`, from the class values. -/
theorem cp29_eq (hdata : ClassValues29) : cp 29 = 18 := by
  rw [cp_of_table (by norm_num) Table29.facts29 hdata]
  decide

/-- **Theorem 1.2 at `p = 29`**: `c_29 = 18` and `D_116/29^17 ≡ 8 (mod 29)`, from Proposition 3.11 at
`p = 29` and the class values. -/
theorem values29 (halt : AlternatingStatement 29 4) (hdata : ClassValues29) :
    cp 29 = 18 ∧ (((D (4 * 29) / ((29 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 29) = 8 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp29_eq hdata, ?_⟩
  rw [h, cp29_eq hdata]
  decide

end AlonTarsiFourP
