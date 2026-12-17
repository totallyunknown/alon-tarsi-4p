/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.QuotientCoefficients

/-!
# Proposition 6.5 for the colour quotient

The colour polynomial `C_𝖴` is symmetric and translation invariant, and `Δ^p` is alternating (`p` odd) and
translation invariant. Hence the quotient `Q = -C_𝖴/Δ^p` of (6.1) is alternating, translation invariant and of total
degree at most `9b - 6p = 3b - 6`, and the abstract Proposition 6.5 (`q_coeff`) applies with `c = c_p` by Lemma 6.4.

* `colourQ_coeff` (**Proposition 6.5**): `[u^e] Q = -(c_p/288) Δ(e)` for `e_i ≤ b`, `∑_i e_i = 3b - 6`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma rename_linForm (σ : Equiv.Perm (Fin 4)) (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (e : Fin 4 × Fin 4) :
    rename σ (linForm W e) = linForm (fun i => W (σ.symm i)) e := by
  simp only [linForm, map_sum, map_mul, rename_C, rename_X]
  exact Equiv.sum_comp σ (fun j => C (W (σ.symm j) e.1 e.2) * X j) |>.symm.trans (by simp) |>.symm

lemma colourPoly_rename (S : Finset (Fin 3 × Fin 3)) (σ : Equiv.Perm (Fin 4)) :
    rename σ (colourPoly p S) = colourPoly p S := by
  classical
  simp only [colourPoly, map_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun W => ?_
  have hsum : ∑ i, (Equiv.arrowCongr σ (Equiv.refl _) W) i = ∑ i, W i :=
    Equiv.sum_comp σ.symm W
  have hprod : ∏ i, resWeight p ((Equiv.arrowCongr σ (Equiv.refl _) W) i) = ∏ i, resWeight p (W i) :=
    Equiv.prod_comp σ.symm (fun i => resWeight p (W i))
  rw [hsum, hprod]
  split_ifs
  · simp only [map_mul, rename_C, map_prod, map_pow, rename_linForm]
    rfl
  · simp

lemma aeval_linForm_trans (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (hW : ∑ i, W i = 0) (e : Fin 4 × Fin 4) :
    aeval (fun i => X i - X 0) (linForm W e) = linForm W e := by
  simp only [linForm, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mul_sub, Finset.sum_sub_distrib]
  have : ∑ i, C (W i e.1 e.2) * (X 0 : MvPolynomial (Fin 4) (ZMod p)) = 0 := by
    rw [← Finset.sum_mul, ← map_sum]
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod p) => M e.1 e.2) hW
    simp only [Matrix.sum_apply, Matrix.zero_apply] at h
    rw [h, map_zero, zero_mul]
  rw [this, sub_zero]

lemma colourPoly_transInv (S : Finset (Fin 3 × Fin 3)) : IsTransInv (colourPoly p S) := by
  classical
  simp only [IsTransInv, colourPoly, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs with hW
  · simp only [map_mul, aeval_C, algebraMap_eq, map_prod, map_pow, aeval_linForm_trans W hW]
  · simp

lemma vandermonde_eq_vdm : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) = vdm fun i => X i := rfl

lemma vandermonde_transInv : IsTransInv (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) := by
  simp only [IsTransInv, vandermonde, map_prod, map_sub, aeval_X, sub_sub_sub_cancel_right]

lemma sign_pow_odd (hodd : p ≠ 2) (σ : Equiv.Perm (Fin 4)) :
    (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p))) ^ p = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) := by
  have hodd' : Odd p := hp.out.odd_of_ne_two hodd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [hodd'.neg_one_pow]

lemma vdm_pow_ne_zero : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p ≠ 0 := pow_ne_zero _ vandermonde_ne_zero

theorem colourQ_alt (hodd : p ≠ 2) (hdiv : ColourDivStatement p) : IsAltPoly (colourQ hdiv) := by
  intro σ
  have h := congrArg (rename σ) (colourPoly_univ_eq hdiv)
  rw [colourPoly_rename, colourPoly_univ_eq hdiv, map_neg, map_mul, map_pow, vandermonde_eq_vdm,
    rename_vdm_X, ← vandermonde_eq_vdm, mul_pow] at h
  have hs : ((Equiv.Perm.sign σ : ℤˣ) : MvPolynomial (Fin 4) (ZMod p)) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) := rfl
  rw [hs, sign_pow_odd hodd, neg_inj] at h
  have hsq : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) *
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have h2 : vandermonde 4 ^ p * colourQ hdiv =
      vandermonde 4 ^ p * (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) * rename σ (colourQ hdiv)) := by
    rw [h]; ring
  have h3 := mul_left_cancel₀ vdm_pow_ne_zero h2
  calc rename σ (colourQ hdiv) = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) *
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) * rename σ (colourQ hdiv) := by rw [hsq, one_mul]
    _ = _ := by rw [mul_assoc, ← h3]

theorem colourQ_transInv (hdiv : ColourDivStatement p) : IsTransInv (colourQ hdiv) := by
  have h := congrArg (aeval (fun i : Fin 4 => (X i - X 0 : MvPolynomial (Fin 4) (ZMod p)))) (colourPoly_univ_eq hdiv)
  rw [colourPoly_transInv univ, map_neg, map_mul, map_pow, vandermonde_transInv, colourPoly_univ_eq hdiv,
    neg_inj] at h
  exact (mul_left_cancel₀ vdm_pow_ne_zero h).symm

theorem colourQ_totalDegree (hp7 : 7 ≤ p) (hdiv : ColourDivStatement p) :
    (colourQ hdiv).totalDegree ≤ 3 * (p - 1) - 6 := by
  by_cases hQ0 : colourQ hdiv = 0
  · rw [hQ0, totalDegree_zero]; exact Nat.zero_le _
  have hdeg := totalDegree_colourPoly (p := p) univ
  rw [colourPoly_univ_eq hdiv, totalDegree_neg, totalDegree_mul_of_isDomain vdm_pow_ne_zero hQ0,
    (vandermonde_isHomogeneous.pow p).totalDegree vdm_pow_ne_zero] at hdeg
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hdeg
  have : 6 * p + (colourQ hdiv).totalDegree ≤ 9 * (p - 1) := by simpa [mul_comm] using hdeg
  omega

/-- **Proposition 6.5.** For every `e` with `0 ≤ e_i < p` and `∑_i e_i = 3b - 6`,
`[u^e] Q = -(c_p/288) Δ(e)`, for the quotient `Q = -C_𝖴/Δ^p` of (6.1), assuming the divisibility of the colour
polynomials (`ColourDivStatement`). -/
theorem colourQ_coeff (hp7 : 7 ≤ p) (hdiv : ColourDivStatement p) (e : Fin 4 → ℕ) (he : ∀ i, e i < p)
    (hsum : ∑ i, e i = 3 * (p - 1) - 6) :
    (colourQ hdiv).coeff (Finsupp.equivFunOnFinite.symm e) =
      -(cp p * vdm (fun i => (e i : ZMod p))) * (288 : ZMod p)⁻¹ := by
  have hodd : p ≠ 2 := by omega
  rw [q_coeff (by omega) (colourQ_alt hodd hdiv) (colourQ_transInv hdiv) (colourQ_totalDegree hp7 hdiv) e
    (fun i => by have := he i; omega) hsum, ← colour_sum hp7 hdiv]

end AlonTarsiFourP
