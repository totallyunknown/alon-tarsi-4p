/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.Series

/-!
# Substitutions of the phases in `𝔄`

* `gaSubst w`: the endomorphism of `𝔄` fixing the `Y_e` and sending `r_u ↦ w_u`, for `w_u^p = 0`.
* `gaTR_gaSubst_eq_zero`: if the `w_u` are linear forms in the phases and `w_(u_1) = 0` for one `u_1`, then
  `τ ℛ (gaSubst w x) = 0` for every `x`: the image has phase degree at most `8b < 9b`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The substitution `Y_e ↦ Y_e`, `r_u ↦ w_u` on `𝔄`. -/
noncomputable def gaSubst (w : Fin 3 × Fin 3 → GA p) (hw : ∀ u, w u ^ p = 0) : GA p →+* GA p :=
  Ideal.Quotient.lift (R := MvPolynomial GVar (ZMod p)) (gaIdeal p)
    (MvPolynomial.eval₂Hom (algebraMap (ZMod p) (GA p)) (Sum.elim gY w)) (by
    intro F hF
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom (algebraMap (ZMod p) (GA p)) (Sum.elim gY w)))
      ).mpr ?_ hF
    rintro x (⟨e, rfl⟩ | ⟨u, rfl⟩)
    · simp [gY_pow]
    · simp [hw u])

lemma gaSubst_mk (w : Fin 3 × Fin 3 → GA p) (hw : ∀ u, w u ^ p = 0) (F : MvPolynomial GVar (ZMod p)) :
    gaSubst w hw (gaMk p F) = MvPolynomial.eval₂Hom (algebraMap (ZMod p) (GA p)) (Sum.elim gY w) F := rfl

lemma gaSubst_gY (w : Fin 3 × Fin 3 → GA p) (hw : ∀ u, w u ^ p = 0) (e : Fin 4 × Fin 4) :
    gaSubst w hw (gY e) = gY e := by
  rw [gY, gaSubst_mk]; simp; rfl

lemma gaSubst_gR (w : Fin 3 × Fin 3 → GA p) (hw : ∀ u, w u ^ p = 0) (u : Fin 3 × Fin 3) :
    gaSubst w hw (gR u) = w u := by
  rw [gR, gaSubst_mk]; simp

lemma gaSubst_algebraMap (w : Fin 3 × Fin 3 → GA p) (hw : ∀ u, w u ^ p = 0) (a : ZMod p) :
    gaSubst w hw (algebraMap (ZMod p) (GA p) a) = algebraMap (ZMod p) (GA p) a := by
  rw [algebraMap_GA, gaSubst_mk]; simp; rfl

/-- A linear form in the phases. -/
noncomputable def linPh (c : Fin 3 × Fin 3 → ZMod p) : GA p := ∑ v, algebraMap (ZMod p) (GA p) (c v) * gR v

lemma linPh_pow (c : Fin 3 × Fin 3 → ZMod p) : (linPh c : GA p) ^ p = 0 := by
  rw [linPh, sum_pow_char]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [mul_pow, gR_pow, mul_zero]

/-- The phase weight: `0` on the `Y_e`, `1` on the phases. -/
def phWt : GVar → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma trPat_eq_zero_of_hom {F : MvPolynomial GVar (ZMod p)} {D : ℕ} (hF : IsWeightedHomogeneous phWt F D)
    (hD : D ≠ 9 * (p - 1)) : trPat (bPat p) F = 0 := by
  classical
  rw [trPat]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [if_neg]
  rintro ⟨-, h2⟩
  apply hD
  rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_sum_type]
  simp only [phWt, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
  simp only [h2, bPat, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

/-- **Vanishing after a degenerate linear substitution.** If `w_u = ∑_v c_(u v) r_v` and `w_(u_1) = 0`, then
`τ ℛ (gaSubst w x) = 0`. -/
theorem gaTR_gaSubst_eq_zero (c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p) (u₁ : Fin 3 × Fin 3) (hc : c u₁ = 0)
    (x : GA p) : gaTR (gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _) x) = 0 := by
  classical
  obtain ⟨F, rfl⟩ := gaMk_surjective x
  -- the substitution on polynomials
  set σ : GVar → MvPolynomial GVar (ZMod p) :=
    Sum.elim (fun e => X (Sum.inl e)) (fun u => ∑ v, C (c u v) * X (Sum.inr v))
  have hh : MvPolynomial.eval₂Hom (algebraMap (ZMod p) (GA p)) (Sum.elim gY fun u => linPh (c u)) =
      (gaMk p).comp (aeval σ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp [algebraMap_GA]
    · rcases v with e | u
      · simp [σ, gY]
      · simp [σ, linPh, map_sum, algebraMap_GA, gR]
  have hlift : ∀ G : MvPolynomial GVar (ZMod p),
      gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _) (gaMk p G) = gaMk p (aeval σ G) :=
    fun G => RingHom.congr_fun hh G
  have hmono : ∀ m : GVar →₀ ℕ, gaTR (gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _)
      (gaMk p (monomial m (1 : ZMod p)))) = 0 := by
    intro m
    by_cases hbig : ∃ u, p ≤ m (Sum.inr u)
    · obtain ⟨u, hu⟩ := hbig
      have h0 : gaMk p (monomial m (1 : ZMod p)) = 0 := by
        rw [gaMk_eq_zero_iff]
        have : monomial m (1 : ZMod p) = monomial (m - Finsupp.single (Sum.inr u) p) 1 * X (Sum.inr u) ^ p := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
          exact Finsupp.single_le_iff.mpr hu
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨u, rfl⟩))
      rw [h0, map_zero, map_zero]
    · push Not at hbig
      rw [hlift, gaTR, gaPatLin_mk, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      by_cases hu1 : m (Sum.inr u₁) = 0
      · refine trPat_eq_zero_of_hom (D := ∑ u, m (Sum.inr u)) ?_ ?_
        · have := IsWeightedHomogeneous.prod (R := ZMod p) (M := ℕ) (w := phWt) univ (fun v => σ v ^ m v)
            (fun v => phWt v * m v) (fun v _ => ?_)
          · convert this using 1
            rw [Fintype.sum_sum_type]
            simp [phWt]
          · have h1 : IsWeightedHomogeneous phWt (σ v) (phWt v) := by
              rcases v with e | u
              · exact isWeightedHomogeneous_X _ _ _
              · refine IsWeightedHomogeneous.sum _ _ _ fun v _ => ?_
                exact (isWeightedHomogeneous_X (R := ZMod p) phWt (Sum.inr v)).C_mul _
            have := h1.pow (m v)
            rwa [smul_eq_mul, mul_comm] at this
        · have hle : ∑ u, m (Sum.inr u) ≤ 8 * (p - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁), hu1, zero_add]
            calc ∑ u ∈ univ.erase u₁, m (Sum.inr u) ≤ ∑ u ∈ univ.erase u₁, (p - 1) :=
                  Finset.sum_le_sum fun u _ => Nat.le_sub_one_of_lt (hbig u)
              _ = 8 * (p - 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
          have := hp.out.two_le
          omega
      · have hz : σ (Sum.inr u₁) = 0 := by simp [σ, hc]
        rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr u₁)) (by rw [hz, zero_pow hu1]), ← trPatLin_apply,
          map_zero]
  rw [F.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [show monomial m (F.coeff m) = C (F.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one], map_mul,
    map_mul, show gaMk p (C (F.coeff m)) = algebraMap (ZMod p) (GA p) (F.coeff m) from rfl, gaSubst_algebraMap,
    ← Algebra.smul_def, map_smul, hmono, smul_zero]

end AlonTarsiFourP
