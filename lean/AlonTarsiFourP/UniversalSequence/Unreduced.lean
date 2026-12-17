/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.WeightNine

/-!
# Proposition 8.1, first step: `𝒫_l` evaluated without reduction

Let `Φ' = 𝒫_l(det(y_e E(r_e u) B̂_e(u)))`, the form `𝒫_l` applied to the moment series itself (not its reduced
representative). Then `[∏_e y_e^p r^b z^0] Φ' = τ ℛ 𝒫_l(f)` (`coeff_Pprod_detSeries`): by Lemma 6.2 both `Φ'` and
the evaluated basis form `Φ` reduce to `∑_S ± τ ℛ Θ_S`, and `Θ_S Φ = Θ_S Φ'` for `S ⊆ 𝖳` (evaluation of a basis form
at a nilpotent series), while for `S` meeting `𝖴` both terms vanish.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma P_detSeries_isHomogeneous (n : ℕ) : (P p n (detSeries p 3)).IsHomogeneous (4 * p) := by
  rw [P]
  have h1 := coeff_isHomogeneous_pow (detSeries_coeff_isHomogeneous (p := p)) (p - 1)
  have h2 : ∀ j, ((Polynomial.derivative (detSeries p 3)).coeff j).IsHomogeneous 4 := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (detSeries_coeff_isHomogeneous _).mul (by simpa using isHomogeneous_C _ ((j : CRing p 3) + 1))
  have h3 := coeff_isHomogeneous_mul h1 h2 (n - 1)
  rw [show (p - 1) * 4 + 4 = 4 * p by have := hp.out.one_lt; zify [this.le]; push_cast; ring] at h3
  have h4 : (-(algebraMap (ZMod p) (YRing p 3) ((n : ZMod p)⁻¹))).IsHomogeneous 0 := by
    rw [MvPolynomial.algebraMap_apply, ← map_neg]; exact isHomogeneous_C _ _
  simpa using h4.mul h3

lemma Pprod_detSeries_isHomogeneous (l : Fin 4 → ℕ) : (Pprod p l (detSeries p 3)).IsHomogeneous (16 * p) := by
  rw [Pprod]
  have := IsHomogeneous.prod (s := univ) (φ := fun i : Fin 4 => P p (((i : ℕ) + 1) * p - l i) (detSeries p 3))
    (n := fun _ => 4 * p) (fun i _ => P_detSeries_isHomogeneous _)
  simpa [Finset.sum_const, show 4 * (4 * p) = 16 * p by ring] using this

lemma gaTR_Pprod_fS_of_U (S : Finset (Fin 4 × Fin 4)) (u : Fin 3 × Fin 3) (hu : uPos u ∈ S) (l : Fin 4 → ℕ) :
    gaTR (Pprod p l (fS p S)) = 0 := by
  classical
  set c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p := fun v => if v = u then 0 else Pi.single v 1
  set κ := gaSubst (fun v => linPh (c v)) (fun v => linPh_pow _)
  have hκa : ∀ a, κ (algebraMap (ZMod p) (GA p) a) = algebraMap (ZMod p) (GA p) a := gaSubst_algebraMap _ _
  have hfix : (fS p S).map κ = fS p S := by
    rw [fS, map_det_poly]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.map_mul, Polynomial.map_C,
      map_expSeries_ringHom κ hκa]
    have h1 : κ (gYS S (i, j)) = gYS S (i, j) := by
      rw [gYS]; split_ifs
      · exact map_zero _
      · exact gaSubst_gY _ _ _
    by_cases he : (i, j) = uPos u
    · have h0 : gYS S (i, j) = (0 : GA p) := by rw [gYS, if_pos (he ▸ hu)]
      rw [h1, h0]; simp
    · have h2 : κ (gPh (i, j)) = gPh (i, j) := by
        rw [gPh]
        split_ifs with h
        · rw [gaSubst_gR]
          have hv : (i.pred h.1, j.pred h.2) ≠ u := by
            intro hv; apply he; rw [← hv]; simp [uPos]
          simp only [c, if_neg hv, linPh_single]
        · exact map_zero _
      rw [h1, h2]
  have hX : κ (Pprod p l (fS p S)) = Pprod p l (fS p S) := by
    rw [← Pprod_map, hfix]
  rw [← hX]
  exact gaTR_gaSubst_eq_zero c u (by simp [c]) _

/-- `[∏_e y_e^p r^b z^0] 𝒫_l(det(y_e E(r_e u) B̂_e(u))) = τ ℛ 𝒫_l(f)`. -/
theorem coeff_Pprod_detSeries (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    ((Pprod p l (detSeries p 3)).coeff (yTopExp p 3)).coeff (phaseTop p 3) = gaTR (Pprod p l (fser p)) := by
  classical
  rw [← phaseFormal_basisForm l hl, phaseFormal, extraction _ (Pprod_detSeries_isHomogeneous l),
    extraction _ (momentEval_basisForm_isHomogeneous l)]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  have hL : thetaS S (Pprod p l (detSeries p 3)) = Pprod p l (fS p S) := by
    rw [← Pprod_map, map_thetaS_detSeries]
  rw [hL]
  by_cases hU : ∃ e ∈ S, e.1 ≠ 0 ∧ e.2 ≠ 0
  · obtain ⟨e, he, h1, h2⟩ := hU
    have hpos : uPos (e.1.pred h1, e.2.pred h2) = e := by simp [uPos]
    rw [gaTR_thetaS_of_U S _ (hpos ▸ he), gaTR_Pprod_fS_of_U S _ (hpos ▸ he)]
  · push Not at hU
    have hT : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0 := by
      intro e he
      by_contra h
      push Not at h
      exact h.2 (hU e he h.1)
    rw [thetaS_momentEval, aeval_basisForm_of_nilp (nilpHyp_fS S hT) l hl]

end AlonTarsiFourP
