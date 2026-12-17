/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourDivisibility
import AlonTarsiFourP.FourColours.ColourQuotient

/-!
# The value `τ ℛ 𝒫_l(f)` (first formula of Proposition 6.6)

For `1 ≤ l_i ≤ b` with `∑_i l_i = b + 10`, in the group algebra `𝔄`,
`τ ℛ 𝒫_l(f) = -(Δ(l)/288) c_p` (`gaTR_Pprod`).

The proof follows the paper: by Lemma 3.4 (a), (b) (`nilpotentA`, `nilpotentB`) applied to `f` in `𝔄`,
`(∏_i l_i) 𝒫_l(f) = [u^(b𝟏 - l)] ∏_i 𝒩(u_i)/Δ^p`; with `𝒩 = f^b f' = ℱ'`, `∏_i ℱ'(u_i) = ∂_0 ⋯ ∂_3 ∏_i ℱ(u_i)`, and
`τ ℛ ∏_i ℱ(u_i) = -C_𝖴 = Δ^p Q` by (6.1); since `∂_i Δ^p = 0`, `τ ℛ` of the quotient is `∂_0 ⋯ ∂_3 Q`, whose
coefficient at `u^(b𝟏 - l)` is `∏_i (p - l_i) [u^(p𝟏 - l)] Q`; Proposition 6.5 gives the value.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- `∂_0 ∂_1 ∂_2 ∂_3`. -/
noncomputable def D4 {R : Type*} [CommRing R] (F : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  pderiv 0 (pderiv 1 (pderiv 2 (pderiv 3 F)))

lemma D4_prod_aeval {S : Type} [CommRing S] (f : Polynomial S) :
    D4 (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin 4) S) f) =
      ∏ i, Polynomial.aeval (X i : MvPolynomial (Fin 4) S) (Polynomial.derivative f) := by
  rw [D4, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_aeval_X_self,
    pderiv_aeval_X_ne _ (show (0 : Fin 4) ≠ 1 by decide), pderiv_aeval_X_ne _ (show (0 : Fin 4) ≠ 2 by decide),
    pderiv_aeval_X_ne _ (show (0 : Fin 4) ≠ 3 by decide), pderiv_aeval_X_ne _ (show (1 : Fin 4) ≠ 0 by decide),
    pderiv_aeval_X_ne _ (show (1 : Fin 4) ≠ 2 by decide), pderiv_aeval_X_ne _ (show (1 : Fin 4) ≠ 3 by decide),
    pderiv_aeval_X_ne _ (show (2 : Fin 4) ≠ 0 by decide), pderiv_aeval_X_ne _ (show (2 : Fin 4) ≠ 1 by decide),
    pderiv_aeval_X_ne _ (show (2 : Fin 4) ≠ 3 by decide), pderiv_aeval_X_ne _ (show (3 : Fin 4) ≠ 0 by decide),
    pderiv_aeval_X_ne _ (show (3 : Fin 4) ≠ 1 by decide), pderiv_aeval_X_ne _ (show (3 : Fin 4) ≠ 2 by decide),
    mul_zero, zero_add, add_zero, map_mul, map_zero]
  ring

lemma cmap_D4 (ℓ : GA p →ₗ[ZMod p] ZMod p) (F : MvPolynomial (Fin 4) (GA p)) : cmap ℓ (D4 F) = D4 (cmap ℓ F) := by
  simp only [D4, cmap_pderiv]

lemma D4_vdm_pow_mul {R : Type} [CommRing R] [Algebra (ZMod p) R] (Q : MvPolynomial (Fin 4) R) :
    D4 ((vandermonde 4 : MvPolynomial (Fin 4) R) ^ p * Q) = vandermonde 4 ^ p * D4 Q := by
  have h : ∀ i : Fin 4, ∀ G : MvPolynomial (Fin 4) R,
      pderiv i ((vandermonde 4 : MvPolynomial (Fin 4) R) ^ p * G) = vandermonde 4 ^ p * pderiv i G := by
    intro i G
    rw [Derivation.leibniz, show (vandermonde 4 : MvPolynomial (Fin 4) R) = vdm fun t => X t from rfl,
      pderiv_vdm_pow, smul_zero, add_zero, smul_eq_mul]
  simp only [D4, h]

lemma coeff_D4 {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 4) R) (m : Fin 4 →₀ ℕ) :
    (D4 Q).coeff m = Q.coeff (m + Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
      Finsupp.single 3 1) * ((m 0 + 1) * (m 1 + 1) * (m 2 + 1) * (m 3 + 1)) := by
  rw [D4, coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num
  ring

lemma map_vandermonde : map (algebraMap (ZMod p) (GA p)) (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) =
    vandermonde 4 := by
  simp [vandermonde, map_prod]

lemma cmap_prod_Fu_bPat : cmap (gaTR (p := p)) (∏ i, Fu p i) = C (-1) * colourPoly p univ := by
  have h1 : patS p univ = bPat p := by funext u; simp [patS, bPat]
  have h := cmap_prod_Fu_patS (p := p) univ
  have h2 : (gaTR : GA p →ₗ[ZMod p] ZMod p) = gaPatLin (patS_lt univ) := by
    unfold gaTR; congr 1 <;> simp [h1]
  rw [h2, h]
  congr 2
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **Proposition 6.6, first formula.** `τ ℛ 𝒫_l(f) = -(Δ(l)/288) c_p` for `1 ≤ l_i ≤ b`, `∑_i l_i = b + 10`. -/
theorem gaTR_Pprod (hp7 : 7 ≤ p) (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1)
    (hsum : ∑ i, l i = (p - 1) + 10) :
    gaTR (Pprod p l (fser p)) = -(cp p * vdm (fun i => (l i : ZMod p))) * (288 : ZMod p)⁻¹ := by
  have hodd : p ≠ 2 := by omega
  have hdiv := colourDiv hodd (square_zero hodd)
  -- Lemma 3.4 (a), (b) for `f`
  obtain ⟨Q', hQ'⟩ := (nilpotentA p hp.out (GA p) _ (fser p) fser_nilpHyp 4).1
  have hB := (nilpotentB p hp.out (GA p) _ (fser p) fser_nilpHyp 4).1 l Q' hl hQ'
  -- `τ ℛ` of the quotient is `∂_0 ⋯ ∂_3 Q`
  have hcalN : calN p (fser p) = Polynomial.derivative (calF p) := by rw [calF_derivative hodd]; rfl
  have hQ'' : cmap gaTR Q' = D4 (colourQ hdiv) := by
    have e1 : vandermonde 4 ^ p * cmap gaTR Q' = cmap gaTR (∏ i, Polynomial.aeval (X i) (calN p (fser p))) := by
      rw [hQ', ← map_vandermonde, ← map_pow, cmap_map_mul]
    rw [hcalN, ← D4_prod_aeval, cmap_D4] at e1
    have e2 : cmap gaTR (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin 4) (GA p)) (calF p)) =
        vandermonde 4 ^ p * colourQ hdiv := by
      rw [show (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin 4) (GA p)) (calF p)) = ∏ i, Fu p i from rfl,
        cmap_prod_Fu_bPat, colourPoly_univ_eq hdiv]
      simp
    rw [e2, D4_vdm_pow_mul] at e1
    exact mul_left_cancel₀ vdm_pow_ne_zero e1
  -- extract the coefficient
  have hc := congrArg (fun F => F.coeff (Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i)) hQ''
  simp only [coeff_cmap, hB, coeff_D4] at hc
  rw [show (gaTR : GA p →ₗ[ZMod p] ZMod p) (algebraMap (ZMod p) (GA p) (∏ i, (l i : ZMod p)) *
      Pprod p l (fser p)) = (∏ i, (l i : ZMod p)) * gaTR (Pprod p l (fser p)) from ell_algebraMap_mul _ _ _] at hc
  have hexp : Finsupp.equivFunOnFinite.symm (fun i => p - 1 - l i) + Finsupp.single 0 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 + Finsupp.single 3 1 = Finsupp.equivFunOnFinite.symm fun i => p - l i := by
    have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
    ext i
    fin_cases i <;> simp <;> omega
  have hval := colourQ_coeff hp7 hdiv (fun i => p - l i) (fun i => by have := hl i; omega) (by
    simp only [Fin.sum_univ_four] at hsum ⊢
    have := hl 0; have := hl 1; have := hl 2; have := hl 3
    omega)
  have hcast : ∀ i, (((Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i) i : ℕ) : ZMod p) + 1 = -(l i : ZMod p) := by
    intro i
    have := hl i
    have hp1 := hp.out.one_lt
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [show p - 1 - l i = p - (l i + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self]
    push_cast; ring
  have hvdm : vdm (fun i => ((p - l i : ℕ) : ZMod p)) = vdm (fun i => (l i : ZMod p)) := by
    rw [← vdm_sub_const 0 (fun i => (l i : ZMod p))]
    congr 1
    funext i
    rw [Nat.cast_sub ((hl i).2.trans (Nat.sub_le p 1)), ZMod.natCast_self]
  rw [hexp, hval, hvdm, hcast, hcast, hcast, hcast] at hc
  have hne : (∏ i, (l i : ZMod p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (hl i).1 h
    have := hl i
    omega
  apply mul_left_cancel₀ hne
  rw [hc, Fin.prod_univ_four]
  ring

end AlonTarsiFourP
