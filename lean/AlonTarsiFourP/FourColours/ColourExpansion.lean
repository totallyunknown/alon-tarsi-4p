/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ResidueExpansion
import AlonTarsiFourP.FourColours.ColourSum
import Mathlib.NumberTheory.Wilson

/-!
# The four-colour expansion of `∏_i ℱ(u_i)` (Section 6.2, Step 2)

In `𝔄[u_0, …, u_3]`,
`∏_i ℱ(u_i) = ∑_(W_0, …, W_3) ∏_i A(W_i) Y^(∑ W_i) ∏_e E((∑_i u_i W_(i,e)) r_e)` (`prod_Fu`), because exponentials of
multiples of one phase multiply. Applying the functional `τ ℛ_ν` coefficientwise (`cmap`) extracts `∑_i W_i = 0`
and `r^ν`; for the pattern `ν_S` (exponent `b` on `S`, `0` elsewhere) this gives `(-1)^|S| C_S(u)`
(`cmap_prod_Fu_patS`), with `1/b! = -1`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Coefficientwise functionals -/

/-- A linear functional `ℓ : 𝔄 → 𝔽_p`, applied to the coefficients of a polynomial in `u`. -/
noncomputable def cmap (ℓ : GA p →ₗ[ZMod p] ZMod p) (F : MvPolynomial (Fin 4) (GA p)) :
    MvPolynomial (Fin 4) (ZMod p) :=
  ∑ m ∈ F.support, monomial m (ℓ (F.coeff m))

lemma coeff_cmap (ℓ : GA p →ₗ[ZMod p] ZMod p) (F : MvPolynomial (Fin 4) (GA p)) (m : Fin 4 →₀ ℕ) :
    (cmap ℓ F).coeff m = ℓ (F.coeff m) := by
  classical
  rw [cmap, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

lemma cmap_add (ℓ : GA p →ₗ[ZMod p] ZMod p) (F G : MvPolynomial (Fin 4) (GA p)) :
    cmap ℓ (F + G) = cmap ℓ F + cmap ℓ G := by
  ext m; simp [coeff_cmap]

lemma cmap_sum (ℓ : GA p →ₗ[ZMod p] ZMod p) {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin 4) (GA p)) :
    cmap ℓ (∑ i ∈ s, F i) = ∑ i ∈ s, cmap ℓ (F i) := by
  ext m; simp [coeff_cmap, coeff_sum]

lemma ell_algebraMap_mul (ℓ : GA p →ₗ[ZMod p] ZMod p) (c : ZMod p) (g : GA p) :
    ℓ (algebraMap (ZMod p) (GA p) c * g) = c * ℓ g := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- `ℓ` commutes with multiplication by polynomials over `𝔽_p`. -/
lemma cmap_map_mul (ℓ : GA p →ₗ[ZMod p] ZMod p) (P : MvPolynomial (Fin 4) (ZMod p))
    (F : MvPolynomial (Fin 4) (GA p)) : cmap ℓ (map (algebraMap (ZMod p) (GA p)) P * F) = P * cmap ℓ F := by
  ext m
  rw [coeff_cmap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, ell_algebraMap_mul, coeff_cmap]

lemma cmap_map_mul_C (ℓ : GA p →ₗ[ZMod p] ZMod p) (P : MvPolynomial (Fin 4) (ZMod p)) (g : GA p) :
    cmap ℓ (map (algebraMap (ZMod p) (GA p)) P * C g) = C (ℓ g) * P := by
  ext m
  rw [coeff_cmap, mul_comm, coeff_C_mul, coeff_map, mul_comm, ell_algebraMap_mul, coeff_C_mul, mul_comm]

lemma cmap_pderiv (ℓ : GA p →ₗ[ZMod p] ZMod p) (i : Fin 4) (F : MvPolynomial (Fin 4) (GA p)) :
    cmap ℓ (pderiv i F) = pderiv i (cmap ℓ F) := by
  ext m
  have key : ∀ (x : GA p) (n : ℕ), ℓ (x * (n : GA p)) = ℓ x * n := by
    intro x n; rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  rw [coeff_cmap, coeff_pderiv, coeff_pderiv, coeff_cmap]
  have h1 : ((m i : GA p) + 1) = ((m i + 1 : ℕ) : GA p) := by push_cast; rfl
  have h2 : ((m i : ZMod p) + 1) = ((m i + 1 : ℕ) : ZMod p) := by push_cast; rfl
  rw [h1, h2, key]

/-! ### Exponentials of nilpotent elements -/

/-- `E(x) = ∑_(j < p) x^j / j!`. -/
noncomputable def expE (p : ℕ) {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) : R :=
  ∑ j : Fin p, algebraMap (ZMod p) R (((j : ℕ).factorial : ZMod p)⁻¹) * x ^ (j : ℕ)

lemma expE_eq_eval {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    expE p x = (expSeries p x).eval 1 := by
  simp [expE, expSeries, Polynomial.eval_finset_sum]

lemma expE_mul_nil {R : Type*} [CommRing R] [Algebra (ZMod p) R] {c : R} (hc : c ^ p = 0) (a b : R) :
    expE p (a * c) * expE p (b * c) = expE p ((a + b) * c) := by
  rw [expE_eq_eval, expE_eq_eval, ← Polynomial.eval_mul, expSeries_mul_nil hc, expE_eq_eval]

lemma expE_zero {R : Type*} [CommRing R] [Algebra (ZMod p) R] : expE p (0 : R) = 1 := by
  rw [expE_eq_eval, expSeries_zero, Polynomial.eval_one]

lemma aeval_expSeries (c : GA p) (s : MvPolynomial (Fin 4) (GA p)) :
    Polynomial.aeval s (expSeries p c) = expE p (C c * s) := by
  rw [expSeries, expE, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow, ← mul_assoc]
  congr 1
  rw [MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.algebraMap_apply]

/-! ### The product `∏_i ℱ(u_i)` -/

/-- `ℱ(u_i)` in `𝔄[u_0, …, u_3]`. -/
noncomputable def Fu (p : ℕ) [Fact p.Prime] (i : Fin 4) : MvPolynomial (Fin 4) (GA p) :=
  Polynomial.aeval (X i : MvPolynomial (Fin 4) (GA p)) (calF p)

lemma Fu_expand (i : Fin 4) : Fu p i = ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p),
    C (algebraMap (ZMod p) (GA p) (resWeight p W) * gYW W) *
      ∏ e : Fin 4 × Fin 4, expE p (C (algebraMap (ZMod p) (GA p) (W e.1 e.2) * gPh e) * X i) := by
  rw [Fu, calF_expand, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [termW, ← mul_assoc, ← Polynomial.C_mul, map_mul, Polynomial.aeval_C, map_prod]
  simp_rw [aeval_expSeries]
  rfl

lemma gYW_zero : gYW (0 : Matrix (Fin 4) (Fin 4) (ZMod p)) = 1 := by simp [gYW]

lemma prod_gYW (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) : ∏ i, gYW (W i) = gYW (∑ i, W i) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four, gYW_mul, gYW_mul, gYW_mul]

lemma prod_expE_four {c : MvPolynomial (Fin 4) (GA p)} (hc : c ^ p = 0) (x : Fin 4 → MvPolynomial (Fin 4) (GA p)) :
    ∏ i, expE p (x i * c) = expE p ((∑ i, x i) * c) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four, expE_mul_nil hc, expE_mul_nil hc, expE_mul_nil hc]

lemma map_linForm (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (e : Fin 4 × Fin 4) :
    map (algebraMap (ZMod p) (GA p)) (linForm W e) = ∑ i, C (algebraMap (ZMod p) (GA p) (W i e.1 e.2)) * X i := by
  simp [linForm]

/-- **The four-colour expansion.**
`∏_i ℱ(u_i) = ∑_(W_0, …, W_3) ∏_i A(W_i) Y^(∑ W_i) ∏_e E((∑_i u_i W_(i,e)) r_e)`. -/
theorem prod_Fu : ∏ i, Fu p i = ∑ W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p),
    C (algebraMap (ZMod p) (GA p) (∏ i, resWeight p (W i)) * gYW (∑ i, W i)) *
      ∏ e : Fin 4 × Fin 4, expE p (map (algebraMap (ZMod p) (GA p)) (linForm W e) * C (gPh e)) := by
  classical
  have h1 : ∏ i, Fu p i = ∏ i : Fin 4, ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p),
      C (algebraMap (ZMod p) (GA p) (resWeight p W) * gYW W) *
        ∏ e : Fin 4 × Fin 4, expE p (C (algebraMap (ZMod p) (GA p) (W e.1 e.2) * gPh e) * X i) :=
    Finset.prod_congr rfl fun i _ => Fu_expand i
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib, map_prod, prod_gYW, Finset.prod_comm]
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun e _ => ?_)
  have hc : (C (gPh e) : MvPolynomial (Fin 4) (GA p)) ^ p = 0 := by rw [← C_pow, gPh_pow, C_0]
  rw [map_linForm, ← prod_expE_four hc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [C_mul, mul_right_comm]

/-! ### Extraction of a phase pattern -/

lemma prod_expE_split (L : Fin 4 × Fin 4 → MvPolynomial (Fin 4) (GA p)) :
    ∏ e : Fin 4 × Fin 4, expE p (L e * C (gPh e)) = ∏ u : Fin 3 × Fin 3, expE p (L (uPos u) * C (gR u)) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_succ]
  have h0 : ∀ j : Fin 4, expE p (L (0, j) * C (gPh (0, j))) = 1 := fun j => by
    simp [gPh, expE_zero]
  rw [Finset.prod_eq_one (fun j _ => h0 j), one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  have h1 : expE p (L (i.succ, 0) * C (gPh (i.succ, 0))) = 1 := by simp [gPh, expE_zero]
  rw [h1, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [gPh, uPos, Fin.succ_ne_zero]

lemma isPatExp_iff {ν : Fin 3 × Fin 3 → ℕ} (w : Matrix (Fin 4) (Fin 4) (ZMod p)) (J : Fin 3 × Fin 3 → ℕ) :
    IsPatExp p ν (Finsupp.equivFunOnFinite.symm (Sum.elim (fun e : Fin 4 × Fin 4 => (w e.1 e.2).val) J)) ↔
      w = 0 ∧ J = ν := by
  simp only [IsPatExp, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, funext h2⟩
    ext i j
    have h := h1 (i, j)
    have hlt := ZMod.val_lt (w i j)
    have : (w i j).val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    rw [ZMod.val_eq_zero] at this
    exact this
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun e => by simp, fun u => rfl⟩

lemma gaPat_monomial {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (w : Matrix (Fin 4) (Fin 4) (ZMod p))
    (J : Fin 3 × Fin 3 → ℕ) :
    gaPatLin hν (gYW w * ∏ u, gR u ^ J u) = if w = 0 ∧ J = ν then 1 else 0 := by
  classical
  set m : GVar →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun e : Fin 4 × Fin 4 => (w e.1 e.2).val) J)
  have hmk : gYW w * ∏ u, gR u ^ J u = gaMk p (monomial m 1) := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fintype.prod_sum_type, gYW]
    simp only [m, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, map_pow]
    rfl
  rw [hmk, gaPatLin_mk, trPat, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]
  simp only [m, isPatExp_iff]

lemma algebraMap_mvpoly (a : ZMod p) :
    algebraMap (ZMod p) (MvPolynomial (Fin 4) (GA p)) a = map (algebraMap (ZMod p) (GA p)) (C a) := by
  rw [map_C, MvPolynomial.algebraMap_apply]

/-- Extraction of the pattern `ν` from `Y^w ∏_u E(L_u r_u)`. -/
lemma cmap_pat {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (w : Matrix (Fin 4) (Fin 4) (ZMod p))
    (L : Fin 3 × Fin 3 → MvPolynomial (Fin 4) (ZMod p)) :
    cmap (gaPatLin hν) (C (gYW w) * ∏ u, expE p (map (algebraMap (ZMod p) (GA p)) (L u) * C (gR u))) =
      if w = 0 then ∏ u, C (((ν u).factorial : ZMod p)⁻¹) * L u ^ ν u else 0 := by
  classical
  have hexp : ∀ u, expE p (map (algebraMap (ZMod p) (GA p)) (L u) * C (gR u)) =
      ∑ j : Fin p, map (algebraMap (ZMod p) (GA p)) (C (((j : ℕ).factorial : ZMod p)⁻¹) * L u ^ (j : ℕ)) *
        C (gR u ^ (j : ℕ)) := by
    intro u
    rw [expE]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraMap_mvpoly, mul_pow, map_mul, map_pow, C_pow]
    ring
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, cmap_sum]
  have hterm : ∀ J : Fin 3 × Fin 3 → Fin p,
      C (gYW w) * ∏ u, map (algebraMap (ZMod p) (GA p)) (C (((J u : ℕ).factorial : ZMod p)⁻¹) * L u ^ (J u : ℕ)) *
        C (gR u ^ (J u : ℕ)) =
      map (algebraMap (ZMod p) (GA p)) (∏ u, C (((J u : ℕ).factorial : ZMod p)⁻¹) * L u ^ (J u : ℕ)) *
        C (gYW w * ∏ u, gR u ^ (J u : ℕ)) := by
    intro J
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, C_mul]
    ring
  simp_rw [hterm, cmap_map_mul_C, gaPat_monomial]
  set Jν : Fin 3 × Fin 3 → Fin p := fun u => ⟨ν u, hν u⟩
  rw [Finset.sum_eq_single Jν]
  · by_cases hw : w = 0
    · simp only [hw, true_and, if_true, Jν, C_1, one_mul]
    · simp [hw]
  · intro J _ hJ
    have : ¬ (fun u => (J u : ℕ)) = ν := by
      intro h
      apply hJ
      funext u
      exact Fin.ext (congrFun h u)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `τ ℛ_ν ∏_i ℱ(u_i)`, coefficientwise. -/
theorem cmap_prod_Fu {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) :
    cmap (gaPatLin hν) (∏ i, Fu p i) = ∑ W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p),
      if ∑ i, W i = 0 then C (∏ i, resWeight p (W i)) *
        ∏ u, C (((ν u).factorial : ZMod p)⁻¹) * linForm W (uPos u) ^ ν u else 0 := by
  rw [prod_Fu, cmap_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [prod_expE_split (fun e => map (algebraMap (ZMod p) (GA p)) (linForm W e)), C_mul, mul_assoc,
    show (C (algebraMap (ZMod p) (GA p) (∏ i, resWeight p (W i))) : MvPolynomial (Fin 4) (GA p)) =
      map (algebraMap (ZMod p) (GA p)) (C (∏ i, resWeight p (W i))) by rw [map_C],
    cmap_map_mul, cmap_pat]
  split_ifs <;> simp

/-- The pattern `ν_S`: exponent `b` on `S`, `0` elsewhere. -/
def patS (p : ℕ) (S : Finset (Fin 3 × Fin 3)) : Fin 3 × Fin 3 → ℕ := fun u => if u ∈ S then p - 1 else 0

lemma patS_lt (S : Finset (Fin 3 × Fin 3)) : ∀ u, patS p S u < p := fun u => by
  have := hp.out.one_lt
  simp only [patS]; split_ifs <;> omega

/-- **The colour polynomials from the product.** `τ ℛ_(ν_S) ∏_i ℱ(u_i) = (-1)^|S| C_S(u)`. -/
theorem cmap_prod_Fu_patS (S : Finset (Fin 3 × Fin 3)) :
    cmap (gaPatLin (patS_lt S)) (∏ i, Fu p i) = C ((-1) ^ S.card) * colourPoly p S := by
  classical
  rw [cmap_prod_Fu, colourPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs with hW
  · have hfac : (((p - 1).factorial : ℕ) : ZMod p)⁻¹ = -1 := by rw [ZMod.wilsons_lemma, inv_neg, inv_one]
    have hprod : ∏ u, C (((patS p S u).factorial : ZMod p)⁻¹) * linForm W (uPos u) ^ patS p S u =
        ∏ u ∈ S, C (-1) * linForm W (uPos u) ^ (p - 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
      rw [Finset.prod_eq_one (s := univ.filter (· ∉ S)) (fun u hu => by
        simp only [Finset.mem_filter] at hu; simp [patS, hu.2]), mul_one]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun u hu => ?_
      simp only [patS, if_pos hu, hfac]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
    ring
  · rw [mul_zero]

end AlonTarsiFourP
