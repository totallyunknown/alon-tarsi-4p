/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.Values7
import AlonTarsiFourP.Computation.Values11
import AlonTarsiFourP.Computation.Values13
import AlonTarsiFourP.Computation.Values17
import AlonTarsiFourP.Computation.Values19
import AlonTarsiFourP.Computation.Values23
import AlonTarsiFourP.Computation.Values29

/-!
# Theorem 1.2

For the primes `7 ≤ p ≤ 31` the values of `c_p` and of `D_4p/p^17 mod p` are

| `p` | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|
| `c_p` | 0 | 3 | 11 | 0 | 16 | 7 | 18 | 1 |
| `D_4p/p^17 mod p` | 0 | 7 | 1 | 0 | 11 | 22 | 8 | 27 |

(`values31` here, `values7`, …, `values29` in `Computation/Values*.lean`). The inputs are Proposition 3.11 at `p` (`AlternatingStatement p 4`) and the class values of the computation (`ClassValues p`), named data hypotheses.
-/

namespace AlonTarsiFourP

/-- **Theorem 1.2 at `p = 31`**: `c_31 = 1` and `D_124/31^17 ≡ 27 (mod 31)`. -/
theorem values31 (halt : AlternatingStatement 31 4) (hdata : ClassValues31) :
    cp 31 = 1 ∧ (((D (4 * 31) / ((31 : ℕ) : ℤ) ^ 17 : ℤ)) : ZMod 31) = 27 := by
  obtain ⟨-, h⟩ := mainCongruence_of_alt (by norm_num) halt
  have hc := cp31_eq_one (square_zero (by norm_num)) hdata
  refine ⟨hc, ?_⟩
  rw [h, hc]
  decide

/-- **Theorem 1.2**, all eight primes. -/
theorem theorem12
    (h7 : AlternatingStatement 7 4) (h11 : AlternatingStatement 11 4) (h13 : AlternatingStatement 13 4)
    (h17 : AlternatingStatement 17 4) (h19 : AlternatingStatement 19 4) (h23 : AlternatingStatement 23 4)
    (h29 : AlternatingStatement 29 4) (h31 : AlternatingStatement 31 4)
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
  ⟨values7 h7 d7, values11 h11 d11, values13 h13 d13, values17 h17 d17, values19 h19 d19, values23 h23 d23,
    values29 h29 d29, values31 h31 d31⟩

end AlonTarsiFourP
