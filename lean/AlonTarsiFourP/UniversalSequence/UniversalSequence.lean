/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.UniversalSequence.Sequence
import AlonTarsiFourP.Assembly.Final

/-!
# Proposition 8.1 (final form)

The numbers `T_n` are integers (`Tn_int`), and for every prime `p ≥ 7`, `c_p ≡ -T_(p-1)/45` and
`D_4p/p^17 ≡ -(96/5) T_(p-1) (mod p)` (`prop81_of_alt`, from Proposition 3.11 at `p`, through Theorem 1.1).
-/

namespace AlonTarsiFourP

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Proposition 8.1.** -/
theorem prop81_of_alt (hp7 : 7 ≤ p) (halt : AlternatingStatement p 4) :
    ∃ z : ℤ, Tn (p - 1) = z ∧ cp p = -(z : ZMod p) / 45 ∧
      (((D (4 * p) / (p : ℤ) ^ 17 : ℤ)) : ZMod p) = -(96 / 5 : ZMod p) * z := by
  obtain ⟨z, hz, hc, hd⟩ := prop81 hp7
  exact ⟨z, hz, hc, hd (mainCongruence_of_alt hp7 halt)⟩

end AlonTarsiFourP
