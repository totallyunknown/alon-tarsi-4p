/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ClassTable
import AlonTarsiFourP.Assembly.Final

/-!
# Theorem 1.2 at `p = 11`

* `Table11.classes11`: the 4 centred class representatives `B ⊂ 𝔽_11` of the four-element sets `{0, 1, x, y}`,
  with the values `𝒞(B) mod 11` of the computation (Section 7); `Table11.mult11`: the multiplicities `24/h_B`.
* `Table11.facts11`: the table facts (orbit lengths, partition of the pairs, normalising maps,
  `∑_B (24/h_B) 𝒞(B) = 492`), by kernel evaluation.
* `ClassValues11`: the class values, a computer result, as a named data hypothesis (as `ClassValues31`).
* `cp11_eq`: `c_11 = 3`, from the class values (Lemma 6.1 is proved).
* `values11`: Theorem 1.2 at `p = 11`, `c_11 = 3` and `D_44/11^17 ≡ 7 (mod 11)`, from Proposition 3.11 at
  `p = 11` and the class values.
-/

namespace AlonTarsiFourP

namespace Table11

/-- The centred class representatives at `p = 11` and the values `𝒞(B) mod 11`. -/
def classes11 : List (List ℕ × ℕ) :=
  [([0,1,2,8],6), ([1,2,3,5],9), ([1,2,9,10],10), ([1,3,8,10],1)]

/-- The multiplicities `24/h_B`, in the order of `classes11`. -/
def mult11 : List ℕ := [24, 24, 12, 12]

/-- The table facts at `p = 11`, by kernel evaluation. -/
theorem facts11 : TableFacts 11 classes11 mult11 492 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Table11

instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The class values at `p = 11` (part of Theorem 1.2), a computer result: for each centred class representative
`B ⊂ 𝔽_11` of the table, `𝒞(B) mod 11` has the listed value. -/
def ClassValues11 : Prop := ClassValuesP 11 Table11.classes11

/-- `c_11 = 3`, from the class values. -/
theorem cp11_eq (hdata : ClassValues11) : cp 11 = 3 := by
  rw [cp_of_table (by norm_num) Table11.facts11 hdata]
  decide

/-- **Theorem 1.2 at `p = 11`**: `c_11 = 3` and `D_44/11^17 ≡ 7 (mod 11)`, from Proposition 3.11 at
`p = 11` and the class values. -/
theorem values11 (halt : AlternatingStatement 11 4) (hdata : ClassValues11) :
    cp 11 = 3 ∧ (((D (4 * 11) / ((11 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 11) = 7 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  refine ⟨cp11_eq hdata, ?_⟩
  rw [h, cp11_eq hdata]
  decide

end AlonTarsiFourP
