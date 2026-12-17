/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.UniversalSequence.Unreduced

/-!
# Proposition 8.1, second step: dehomogenisation

The flat ring `𝔽_p[y_u, r_u : u ∈ 𝖴]` (`FRing`) receives `flatY : YRing → FRing`, which sets the variables of the
double star to `1`, sends `y_(u+1) ↦ y_u`, `r_u ↦ r_u` and the seed moments to `0`. If every monomial of `Φ` with inner
exponents `p` is `∏_e y_e^p` (for instance if all row and column sums are `4p`), then
`[y^p r^b] flatY(Φ) = [∏_e y_e^p r^b z^0] Φ` (`flatY_coeff`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The variables `y_u` (`Sum.inl`) and `r_u` (`Sum.inr`), `u ∈ 𝖴`. -/
abbrev FVar := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

/-- The flat ring `𝔽_p[y_u, r_u]`. -/
abbrev FRing (p : ℕ) := MvPolynomial FVar (ZMod p)

/-- Phases to phases, seed moments to `0`. -/
noncomputable def flatC : CRing p 3 →ₐ[ZMod p] FRing p := aeval (Sum.elim (fun u => X (Sum.inr u)) (fun _ => 0))

/-- The image of `y_e`: `1` on the double star. -/
noncomputable def yvB (e : Fin 4 × Fin 4) : FRing p :=
  if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then X (Sum.inl (e.1.pred h.1, e.2.pred h.2)) else 1

/-- The dehomogenisation `YRing → FRing`. -/
noncomputable def flatY : YRing p 3 →+* FRing p := eval₂Hom (flatC (p := p)).toRingHom yvB

/-- The inner exponents. -/
noncomputable def innerF (a : Fin 4 × Fin 4 →₀ ℕ) : Fin 3 × Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u => a (uPos u)

/-- The phase exponents. -/
noncomputable def rPart (c : PVar p 3 →₀ ℕ) : Fin 3 × Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u => c (Sum.inl u)

/-- The exponent of `y^p r^b`. -/
noncomputable def mStar (p : ℕ) : FVar →₀ ℕ :=
  Finsupp.sumElim (Finsupp.equivFunOnFinite.symm fun _ => p) (Finsupp.equivFunOnFinite.symm fun _ => p - 1)

lemma prod_yv (a : Fin 4 × Fin 4 →₀ ℕ) :
    ∏ e, (yvB e : FRing p) ^ a e = monomial (Finsupp.sumElim (innerF a) 0) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, mul_one]
  rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
  have h0 : ∀ j : Fin 4, (yvB ((0 : Fin 4), j) : FRing p) ^ a (0, j) = 1 := fun j => by simp [yvB]
  rw [Finset.prod_eq_one (fun j _ => h0 j), one_mul, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  have h1 : (yvB (i.succ, (0 : Fin 4)) : FRing p) ^ a (i.succ, 0) = 1 := by simp [yvB]
  rw [h1, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [yvB, innerF, uPos, Fin.succ_ne_zero]

lemma flatC_monomial (c : PVar p 3 →₀ ℕ) (x : ZMod p) :
    flatC (monomial c x) = if ∀ z, c (Sum.inr z) = 0 then monomial (Finsupp.sumElim 0 (rPart c)) x else 0 := by
  rw [flatC, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs with h
  · rw [show (∏ z, (0 : FRing p) ^ c (Sum.inr z)) = 1 from Finset.prod_eq_one fun z _ => by rw [h z, pow_zero],
      mul_one, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
    simp [rPart, MvPolynomial.algebraMap_eq]
  · push Not at h
    obtain ⟨z, hz⟩ := h
    rw [show (∏ z, (0 : FRing p) ^ c (Sum.inr z)) = 0 from Finset.prod_eq_zero (Finset.mem_univ z) (zero_pow hz),
      mul_zero, mul_zero]

lemma sumElim_eq_mStar (x y : Fin 3 × Fin 3 →₀ ℕ) :
    Finsupp.sumElim x y = mStar p ↔ (∀ u, x u = p) ∧ ∀ u, y u = p - 1 := by
  constructor
  · intro h
    exact ⟨fun u => by simpa [mStar] using congrArg (fun f => f (Sum.inl u)) h,
      fun u => by simpa [mStar] using congrArg (fun f => f (Sum.inr u)) h⟩
  · rintro ⟨hx, hy⟩
    ext v
    rcases v with u | u <;> simp [mStar, hx, hy]

/-- **Dehomogenisation.** If every monomial of `Φ` with inner exponents `p` is `∏_e y_e^p`, then
`[y^p r^b] flatY(Φ) = [∏_e y_e^p r^b z^0] Φ`. -/
theorem flatY_coeff (Φ : YRing p 3) (hΦ : ∀ a ∈ Φ.support, (∀ u, a (uPos u) = p) → a = yTopExp p 3) :
    (flatY Φ).coeff (mStar p) = (Φ.coeff (yTopExp p 3)).coeff (phaseTop p 3) := by
  classical
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ a ∈ Φ.support, (flatY (monomial a (Φ.coeff a))).coeff (mStar p) =
      if ∀ u, a (uPos u) = p then (Φ.coeff a).coeff (phaseTop p 3) else 0 := by
    intro a _
    rw [flatY, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), prod_yv]
    set q := Φ.coeff a
    conv_lhs => rw [q.as_sum]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_mul, coeff_sum, flatC_monomial]
    have hc : ∀ c ∈ q.support, ((if ∀ z, c (Sum.inr z) = 0 then monomial (Finsupp.sumElim 0 (rPart c)) (q.coeff c)
        else 0) * monomial (Finsupp.sumElim (innerF a) 0) 1 : FRing p).coeff (mStar p) =
        if c = phaseTop p 3 ∧ ∀ u, a (uPos u) = p then q.coeff c else 0 := by
      intro c _
      split_ifs with h1 h2 h2
      · rw [monomial_mul_monomial, mul_one, ← Finsupp.sumElim_add, zero_add, add_zero, coeff_monomial, if_pos]
        refine (sumElim_eq_mStar _ _).mpr ⟨fun u => ?_, fun u => ?_⟩
        · simpa [innerF] using h2.2 u
        · have := ((phaseTop_iff c).mp h2.1).2 u
          simpa [rPart] using this
      · rw [monomial_mul_monomial, mul_one, ← Finsupp.sumElim_add, zero_add, add_zero, coeff_monomial, if_neg]
        intro h
        obtain ⟨hx, hy⟩ := (sumElim_eq_mStar _ _).mp h
        apply h2
        refine ⟨(phaseTop_iff c).mpr ⟨h1, fun u => by simpa [rPart] using hy u⟩, fun u => by
          simpa [innerF] using hx u⟩
      · exact absurd ((phaseTop_iff c).mp h2.1).1 h1
      · rw [zero_mul]; rfl
    rw [Finset.sum_congr rfl hc]
    by_cases ha : ∀ u, a (uPos u) = p
    · simp only [and_iff_left ha, if_pos ha]
      rw [Finset.sum_ite_eq']
      split_ifs with hs
      · rfl
      · exact (notMem_support_iff.mp hs).symm
    · rw [if_neg ha]
      exact Finset.sum_eq_zero fun c _ => if_neg fun h => ha h.2
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single (yTopExp p 3)]
  · rw [if_pos (fun u => by simp [yTopExp])]
  · intro a ha hne
    rw [if_neg (fun h => hne (hΦ a ha h))]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

end AlonTarsiFourP
