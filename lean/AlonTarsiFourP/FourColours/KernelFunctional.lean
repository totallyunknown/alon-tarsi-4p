/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Assembly.FromSections
import AlonTarsiFourP.FourColours.RTFrobenius

/-!
# Theorem 6.7 (first form, for every `G ∈ 𝒦_4`)

For every `G ∈ 𝒦_4`, `ℱ_G = c_p L(G)` with `L(G) = [Y_0^4 Y_1^b ⋯ Y_4^b] π_0 G`, `π_0 = 1 - (R + T)^b`
(`thm67`). The functional `Θ = ℱ - c_p L` vanishes on the basis forms (on `Π` by the argument of `phaseTop_of`, on the
others by Proposition 5.2, Lemma 4.7 and Proposition 6.6), hence on their span `𝒦_4` (Theorem 3.6).
-/

namespace AlonTarsiFourP

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℱ = c_p L` on all basis forms. -/
lemma vF_basisForm_all (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4)
    (hfrob : RTFrobeniusStatement p) (hpi : PiZeroStatement p) (h66 : Prop66Statement p) {l : Fin 4 → ℕ}
    (hl : l ∈ basisIndex p 4) : vF (basisForm p l) = cp p * LF (basisForm p l) := by
  by_cases hne : l = topIndex 4
  · subst hne
    have hP := phaseTop_of hp7 hbasis htop hfrob hpi h66
    have hv : vF (basisForm p (topIndex 4)) = -3 * (8 : ZMod p)⁻¹ * cp p := by
      rw [vF, hP, coeff_C, if_pos rfl]
    obtain ⟨G', -, hG'wt, hpiEq⟩ := hpi
    have htopPt : (basisForm p (topIndex 4)).coeff (topExp p 4) = (24 : ZMod p)⁻¹ := by
      rw [htop]; norm_num [Nat.factorial]
    have hG'top : G'.coeff (topExp p 4) = 0 := coeff_topExp_eq_zero (by omega) hG'wt (by linarith)
    have hL : LF (basisForm p (topIndex 4)) = -9 * (24 : ZMod p)⁻¹ := by
      rw [LF, hpiEq, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, htopPt, hG'top, add_zero]
    rw [hv, hL]
    have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt_p (p := p) (n := 2) (by norm_num) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt_p (p := p) (n := 3) (by norm_num) (by omega)
    have h8 : (8 : ZMod p) ≠ 0 := by rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
    have h24 : (24 : ZMod p) ≠ 0 := by
      rw [show (24 : ZMod p) = 2 ^ 3 * 3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h2) h3
    field_simp
    ring
  · exact vF_basisForm hp7 hbasis htop h66 hl hne

/-- **Theorem 6.7** (first form) from the statements used. -/
theorem thm67_of (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4)
    (hfrob : RTFrobeniusStatement p) (hpi : PiZeroStatement p) (h66 : Prop66Statement p)
    {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4) : phaseF p 3 G = C (cp p * LF G) := by
  set Θ : MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] ZMod p := vLin - (cp p) • LLin with hΘ
  have hΘapply : ∀ F, Θ F = vF F - cp p * LF F := by
    intro F; simp [hΘ, vLin_apply, LLin_apply]
  have hspan : kernelSpace p 4 ≤ LinearMap.ker Θ := by
    rw [← hbasis.2, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hΘapply,
      vF_basisForm_all hp7 hbasis htop hfrob hpi h66 (Finset.mem_coe.mp hl), sub_self]
  have h0 := LinearMap.mem_ker.mp (hspan hG)
  rw [hΘapply, sub_eq_zero] at h0
  rw [phaseF_const hbasis hG]
  exact congrArg C h0

/-- **Theorem 6.7** (first form): `ℱ_G = c_p L(G)` for every `G ∈ 𝒦_4` (`p ≥ 7`). -/
theorem thm67 (hp7 : 7 ≤ p) {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4) :
    phaseF p 3 G = C (cp p * LF G) := by
  have hbasis := kernelBasis (p := p) (d := 4) (by norm_num) (by omega)
  exact thm67_of hp7 hbasis (topCoeff (by omega)) rtFrobenius (piZero hp7 hbasis) (prop66 hp7) hG

end AlonTarsiFourP
