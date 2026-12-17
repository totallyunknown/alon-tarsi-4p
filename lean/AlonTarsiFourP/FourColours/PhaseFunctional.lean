/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.DoubleStar
import AlonTarsiFourP.Basic.Statements
import AlonTarsiFourP.FourColours.RaisingWeights

/-!
# The phase functional on the lowering kernel and the proof of Theorem 1.1 (Section 6.3)

* `PhaseTopStatement p`: the value `ℱ_Π = -(3/8) c_p` of Theorem 6.7 at the top form `Π = 𝒫_(1,2,3,4)(A)`.
* `phaseTop_value`: Theorem 6.7 at `Π` from the inputs of `phaseTop_of` (`FourColours/RaisingWeights.lean`).
* `main_of_sections`: Theorem 1.1 from Theorem 4.6, Proposition 6.6 and the statements of Section 3 used.
* `main_of`: **Theorem 1.1**, `p^17 ∣ D_(4p)` and `D_(4p)/p^17 ≡ 864 c_p (mod p)`, from Theorem 4.6 at `d = 4`,
  the value of Theorem 6.7 at `Π`, and Theorem 3.13 (`ProductFormulaMomentStatement p 4`, `H = 2304 Π`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The value of **Theorem 6.7** at the top form: `ℱ_Π = -(3/8) c_p` for `Π = 𝒫_(1,2,3,4)(A)`. -/
def PhaseTopStatement (p : ℕ) [Fact p.Prime] : Prop :=
  phaseF p 3 (basisForm p (topIndex 4)) = C (-3 * (8 : ZMod p)⁻¹ * cp p)

lemma eight_ne_zero (hp7 : 7 ≤ p) : (8 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((8 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hle : p ≤ 8 := Nat.le_of_dvd (by norm_num) h'
  have hpr := hp.out
  interval_cases p
  · norm_num at h'
  · norm_num at hpr

/-- **Theorem 1.1** from Theorem 4.6 (`d = 4`), the value of Theorem 6.7 at the top form and Theorem 3.13:
for a prime `p ≥ 7`, `p^17` divides `D_(4p)` and `D_(4p)/p^17 ≡ 864 c_p (mod p)`. -/
theorem main_of (hp7 : 7 ≤ p) (h46 : DoubleStarStatement p 3) (h67 : PhaseTopStatement p)
    (hprod : ProductFormulaMomentStatement p 4) : MainCongruence p := by
  obtain ⟨hdvd, hres⟩ := h46
  have he : eExp (3 + 1) = 17 := by decide
  have hn : (3 + 1) * p = 4 * p := by ring
  rw [he, hn] at hdvd
  refine ⟨hdvd, ?_⟩
  obtain ⟨𝓑, h𝓑⟩ := exists_binReps (p := p)
  have h := hres 𝓑 h𝓑
  rw [he, hn] at h
  rw [h]
  have hH : phaseF p 3 (Hmom p (4 * p)) = C (-864 * cp p) := by
    rw [hprod, phaseF_C_mul, h67, ← C_mul]
    congr 1
    have h8 := eight_ne_zero hp7
    have he4 : ((epsilon 4 : ℤ) : ZMod p) = 2304 := by
      rw [show epsilon 4 = 2304 by decide]; norm_num
    rw [he4]
    field_simp
    ring
  have hval : ∀ a : Fin 4 × Fin 4 → Finset (Fin p), phaseFAt p 3 (Hmom p (4 * p)) a = -864 * cp p := by
    intro a
    rw [phaseFAt, hH, eval_C]
  simp_rw [hval]
  rw [← Finset.sum_mul, ← Finset.prod_univ_sum]
  have hw := sum_binWeight h𝓑 (by omega)
  simp only [hw, Finset.prod_const_one]
  ring

/-- **Theorem 6.7** at the top form, as `PhaseTopStatement`. -/
theorem phaseTop_value (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4)
    (hfrob : RTFrobeniusStatement p) (hpi : PiZeroStatement p) (h66 : Prop66Statement p) :
    PhaseTopStatement p :=
  phaseTop_of hp7 hbasis htop hfrob hpi h66

/-- **Theorem 1.1** from Theorem 4.6 (`d = 4`), Proposition 6.6, and the statements of Section 3 that are used
(Theorem 3.6, Corollary 3.7, Theorem 3.13, `(R + T)^p = R + T`, and `π_0 Π = -9 Π + G'`). -/
theorem main_of_sections (hp7 : 7 ≤ p) (h46 : DoubleStarStatement p 3) (h66 : Prop66Statement p)
    (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4) (hfrob : RTFrobeniusStatement p)
    (hpi : PiZeroStatement p) (hprod : ProductFormulaMomentStatement p 4) : MainCongruence p :=
  main_of hp7 h46 (phaseTop_value hp7 hbasis htop hfrob hpi h66) hprod

end AlonTarsiFourP
