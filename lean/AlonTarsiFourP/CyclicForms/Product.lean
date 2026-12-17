/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Pairing
import AlonTarsiFourP.CyclicForms.Support

/-!
# The product formula (Theorem 3.13)

* `AlternatingStatement p d` (**Proposition 3.11**): on the seeds supported on `{0, ..., d}`,
  `[x^(b𝟙)] H_dp φ = C_d (L_1 ⊗ ⋯ ⊗ L_d)(Δ(t) φ(e(t)))` for `φ` homogeneous of degree `b - d`.
* `epsilon_Cconst`: `C_d = ε_d (-1)^C(d,2) ∏_(j<d) j!` (equation (3.4)), via
  `(d!)^d = (∏_i i binom(d,i)) (∏_(j<d) j!)^2` (`factorial_pow_eq`).
* `ofMoments_toMoments`: the moments are coordinates (`Vmat` is invertible).
* `productFormula` (**Theorem 3.13**, moment form): `H_dp = ε_d 𝒫_(1,...,d)(A)`, from the lowering equations
  (3.2) (`LoweringStatement`) and Proposition 3.11 (`AlternatingStatement`), with Theorem 3.6 (membership),
  Corollary 3.3 (`support`) and Lemma 3.12 (`pairingLemma`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Proposition 3.11 (statement) -/

/-- **Proposition 3.11.** For every `φ(x_0, ..., x_d)` homogeneous of degree `b - d`,
`[x_0^b ⋯ x_d^b] H_dp(x) φ(x) = C_d (L_1 ⊗ ⋯ ⊗ L_d)(Δ(t) φ(e(t)))` on the seeds supported on `{0, ..., d}`. -/
def AlternatingStatement (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ phi : MvPolynomial (Fin (d + 1)) (ZMod p), phi.IsHomogeneous (p - 1 - d) →
    (phi * rho p d (H p (d * p))).coeff (topExpo (Fin (d + 1)) p) =
      (Cconst d : ZMod p) * Ltensor p (topIndex d) (Gpoly p d phi)

/-! ## The constants of (3.4) -/

section Constants

lemma superfactorial_reflect (d : ℕ) : ∏ i ∈ range d, (d - 1 - i)! = ∏ j ∈ range d, j ! :=
  prod_range_reflect (fun j => j !) d

lemma mul_choose_mul (d i : ℕ) (hi : i < d) : (i + 1) * d.choose (i + 1) * i ! * (d - 1 - i)! = d ! := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ d by omega)
  rw [show d - (i + 1) = d - 1 - i by omega, Nat.factorial_succ] at h
  rw [← h]; ring

/-- `(d!)^d = (∏_(i=1)^d i binom(d,i)) (∏_(j<d) j!)^2`. -/
lemma factorial_pow_eq (d : ℕ) :
    d ! ^ d = (∏ i ∈ range d, (i + 1) * d.choose (i + 1)) * (∏ j ∈ range d, j !) ^ 2 := by
  rw [show d ! ^ d = ∏ _i ∈ range d, Nat.factorial d by rw [prod_const, card_range]]
  rw [prod_congr rfl (fun i hi => (mul_choose_mul d i (mem_range.1 hi)).symm), prod_mul_distrib,
    prod_mul_distrib, superfactorial_reflect, sq]
  ring

lemma epsilon_Cconst (d : ℕ) :
    ((Cconst d : ℕ) : ZMod p) = (epsilon d : ZMod p) * (-1) ^ d.choose 2 *
      ((∏ j ∈ range d, j ! : ℕ) : ZMod p) := by
  set P : ℕ := ∏ i ∈ range d, (i + 1) * d.choose (i + 1)
  set sfac : ℕ := ∏ j ∈ range d, Nat.factorial j
  have hsf : 0 < sfac := prod_pos fun j _ => Nat.factorial_pos j
  have h1 : d ! ^ d / sfac ^ 2 = P := by
    rw [factorial_pow_eq, Nat.mul_div_cancel _ (pow_pos hsf 2)]
  have h2 : Cconst d = P * sfac := by
    rw [Cconst, factorial_pow_eq, sq, ← mul_assoc, Nat.mul_div_cancel _ hsf]
  rw [epsilon, h1, h2]
  push_cast
  have : ((-1 : ZMod p)) ^ d.choose 2 * (-1) ^ d.choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(P : ZMod p) * (sfac : ZMod p)) * this

end Constants

/-! ## Moment coordinates -/

section Coordinates

lemma det_Vmat_ne_zero : (Vmat p).det ≠ 0 := by
  have h : Vmat p = Matrix.diagonal (fun i : Fin p => ((i : ℕ)! : ZMod p)⁻¹) *
      (Matrix.vandermonde fun j : Fin p => ((j : ℕ) : ZMod p)).transpose := by
    ext i k
    simp [Vmat, Matrix.diagonal_mul, Matrix.vandermonde]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => inv_ne_zero (factorial_ne_zero_zmod i.2))
    (Matrix.det_vandermonde_ne_zero_iff.2 fun a b hab => Fin.ext ?_)
  have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hab
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this

lemma momentY_eq (i : Fin p) : momentY p (i : ℕ) = ∑ k, C (Vmat p i k) * X k := by
  rw [momentY, momentX, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul]; rfl

lemma ofMoments_toMoments (F : MvPolynomial (Fin p) (ZMod p)) : ofMoments p (toMoments p F) = F := by
  have : (ofMoments p).comp (toMoments p) = AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, toMoments, aeval_X, map_sum, AlgHom.id_apply]
    simp only [map_mul, algHom_C, MvPolynomial.algebraMap_eq, ofMoments, aeval_X, momentY_eq, mul_sum]
    rw [sum_comm]
    have hinv := Matrix.nonsing_inv_mul (Vmat p) (isUnit_iff_ne_zero.2 det_Vmat_ne_zero)
    rw [sum_eq_single j]
    · simp only [← mul_assoc, ← map_mul]
      rw [← sum_mul, ← map_sum]
      rw [show ∑ i, (Vmat p)⁻¹ j i * Vmat p i j = ((Vmat p)⁻¹ * Vmat p) j j from rfl, hinv,
        Matrix.one_apply_eq, map_one, one_mul]
    · intro k _ hk
      simp only [← mul_assoc, ← map_mul]
      rw [← sum_mul, ← map_sum]
      rw [show ∑ i, (Vmat p)⁻¹ j i * Vmat p i k = ((Vmat p)⁻¹ * Vmat p) j k from rfl, hinv,
        Matrix.one_apply_ne (Ne.symm hk), map_zero, zero_mul]
    · simp
  rw [← AlgHom.comp_apply, this, AlgHom.id_apply]

lemma linear_pow_mem {k : ℕ} (c : Fin k → ZMod p) :
    (∑ m, C (c m) * X m : MvPolynomial (Fin k) (ZMod p)) ^ p ∈ truncIdeal (Fin k) (ZMod p) p := by
  rw [sum_pow_char]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [mul_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)

lemma ofMoments_truncIdeal :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, ofMoments p F ∈ truncIdeal (Fin p) (ZMod p) p := by
  intro F hF
  have : Ideal.map (ofMoments p) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin p) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_pow, ofMoments, aeval_X, momentY_eq]
    exact linear_pow_mem _
  exact this (Ideal.mem_map_of_mem _ hF)

lemma trunc_sub_mem {σ : Type*} (F : MvPolynomial σ (ZMod p)) :
    trunc p F - F ∈ truncIdeal σ (ZMod p) p := by
  rw [mem_truncIdeal_iff, map_sub, trunc_trunc, sub_self]

variable {d : ℕ}

lemma mkT_rho_ofMoments_trunc (F : MvPolynomial (Fin p) (ZMod p)) :
    mkT (Fin (d + 1)) p (rho p d (ofMoments p (trunc p F))) = mkT (Fin (d + 1)) p (rho p d (ofMoments p F)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact rho_truncIdeal _ (ofMoments_truncIdeal _ (trunc_sub_mem F))

lemma map_ofMoments_momentSeries :
    (momentSeries p).map (ofMoments p).toRingHom = seedMomentSeries p := by
  simp only [momentSeries, seedMomentSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ofMoments, aeval_X]

lemma mkT_rho_ofMoments_basisForm {k : ℕ} (l : Fin k → ℕ) :
    mkT (Fin (d + 1)) p (rho p d (ofMoments p (basisForm p l))) =
      Pprod p l ((seedSeriesD p d).map (mkT (Fin (d + 1)) p)) := by
  rw [basisForm, mkT_rho_ofMoments_trunc]
  have h1 := Pprod_map (p := p) (ofMoments p).toRingHom l (momentSeries p)
  rw [map_ofMoments_momentSeries] at h1
  have h2 := Pprod_map (p := p) (rho p d).toRingHom l (seedMomentSeries p)
  have h3 := Pprod_map (p := p) (mkT (Fin (d + 1)) p) l (seedSeriesD p d)
  rw [seedSeriesD] at h3 ⊢
  rw [h3, h2, h1]
  rfl

lemma mkT_rho_ofMoments_Hmom (s : ℕ) :
    mkT (Fin (d + 1)) p (rho p d (ofMoments p (Hmom p s))) = mkT (Fin (d + 1)) p (rho p d (H p s)) := by
  rw [Hmom, mkT_rho_ofMoments_trunc, ofMoments_toMoments]

end Coordinates

/-! ## Homogeneity of `H` -/

section Hom

lemma isHomogeneous_H (s : ℕ) : (H p s).IsHomogeneous s := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hsum : ∑ j, m j = s := (mem_filter.1 hm).2
  have := (isHomogeneous_C (Fin p) (hcoef p s m)).mul (isHomogeneous_monomial (R := ZMod p)
    (σ := Fin p) (d := toExp m) (n := s) (∏ j, ((m j)! : ZMod p))⁻¹ (by
      rw [Finsupp.degree_eq_sum]; simpa using hsum))
  rw [zero_add] at this
  exact this

lemma isHomogeneous_Hmom (s : ℕ) : (Hmom p s).IsHomogeneous s := by
  refine isHomogeneous_trunc ?_
  have := (isHomogeneous_H (p := p) s).aeval (fun j => ∑ i, C ((Vmat p)⁻¹ j i) * X i) (n := 1) fun j =>
    IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C (Fin p) ((Vmat p)⁻¹ j i)).mul (isHomogeneous_X (ZMod p) i)
  rwa [one_mul] at this

lemma Hmom_mem_kernelSpace {d : ℕ} (hlow : LoweringStatement p (d * p)) : Hmom p (d * p) ∈ kernelSpace p d := by
  rw [mem_kernelSpace_iff]
  exact ⟨isHomogeneous_Hmom _, isReduced_trunc _, fun k hk1 hk => hlow k hk1 hk⟩

end Hom

/-! ## Theorem 3.13 -/

section Product

variable {d : ℕ}

lemma rename_castLE_truncIdeal (hd : d + 1 ≤ p) :
    ∀ F ∈ truncIdeal (Fin (d + 1)) (ZMod p) p, rename (Fin.castLE hd) F ∈ truncIdeal (Fin p) (ZMod p) p := by
  intro F hF
  have : Ideal.map (rename (Fin.castLE hd)) (truncIdeal (Fin (d + 1)) (ZMod p) p) ≤ truncIdeal (Fin p) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_pow, rename_X]
    exact Ideal.subset_span ⟨_, rfl⟩
  exact this (Ideal.mem_map_of_mem _ hF)

lemma restrictSeeds_eq (F : MvPolynomial (Fin p) (ZMod p)) :
    restrictSeeds p (univ.filter fun j : Fin p => (j : ℕ) ≤ d) F = restrictMoments p d F := by
  have : restrictSeeds p (univ.filter fun j : Fin p => (j : ℕ) ≤ d) = restrictMoments p d := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [restrictSeeds, restrictMoments]
  rw [this]

lemma isHomogeneous_rho {F : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    (rho p d F).IsHomogeneous n := by
  have := hF.aeval (fun i : Fin p => if h : (i : ℕ) < d + 1 then (X ⟨i, h⟩ : MvPolynomial (Fin (d + 1)) (ZMod p))
    else 0) (n := 1) fun i => by
      split_ifs
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
  rwa [one_mul] at this

lemma isHomogeneous_ofMoments {F : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    (ofMoments p F).IsHomogeneous n := by
  have := hF.aeval (fun i : Fin p => momentY p (i : ℕ)) (n := 1) fun i => by
    rw [momentY_eq]
    exact IsHomogeneous.sum _ _ _ fun k _ => by
      simpa using (isHomogeneous_C (Fin p) (Vmat p i k)).mul (isHomogeneous_X (ZMod p) k)
  rwa [one_mul] at this

lemma lam0_sub (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) (x y : TruncRing (Fin (d + 1)) p) :
    lam0 phi (x - y) = lam0 phi x - lam0 phi y := by
  rw [← mkT_repT x, ← mkT_repT y, ← map_sub, lam0_mkT, lam0_mkT, lam0_mkT, mul_sub, MvPolynomial.coeff_sub]

lemma prod_topIndex_factorial (d : ℕ) :
    ∏ i : Fin d, (((topIndex d i - 1) ! : ℕ) : ZMod p) = ((∏ j ∈ range d, j ! : ℕ) : ZMod p) := by
  rw [Nat.cast_prod, ← Fin.prod_univ_eq_prod_range (fun j => ((j ! : ℕ) : ZMod p)) d]
  refine prod_congr rfl fun i _ => ?_
  simp [topIndex]

/-- **Theorem 3.13** (moment form), from the lowering equations (3.2) and Proposition 3.11:
`H_dp = ε_d 𝒫_(1,...,d)(A)` in the truncated moment ring. -/
theorem productFormula (hd1 : 1 ≤ d) (hd : d ≤ p - 1) (hlow : LoweringStatement p (d * p))
    (halt : AlternatingStatement p d) : ProductFormulaMomentStatement p d := by
  classical
  have hp1 := hp.out.one_lt
  have hdp : d + 1 ≤ p := by omega
  have hl : ∀ i, 1 ≤ topIndex d i ∧ topIndex d i ≤ p - 1 := fun i => by simp only [topIndex]; omega
  have hPi : basisForm p (topIndex d) ∈ kernelSpace p d := basisForm_mem_kernelSpace _ hl
  set ε : ZMod p := (epsilon d : ZMod p)
  have hF : Hmom p (d * p) - C ε * basisForm p (topIndex d) ∈ kernelSpace p d := by
    refine Submodule.sub_mem _ (Hmom_mem_kernelSpace hlow) ?_
    rw [C_mul']; exact Submodule.smul_mem _ _ hPi
  rw [ProductFormulaMomentStatement, ← sub_eq_zero]
  by_contra hF0
  set S := univ.filter fun j : Fin p => (j : ℕ) ≤ d with hSdef
  have hS : S.card = d + 1 := by rw [hSdef, filter_le_eq_map hdp, card_map, card_univ, Fintype.card_fin]
  apply support hd1 hd _ hF hF0 S hS
  -- the polynomial `G = H - ε Π` on the seeds supported on `{0, ..., d}`
  set G := rho p d (H p (d * p)) - C ε * rho p d (ofMoments p (basisForm p (topIndex d))) with hG
  have hGhom : G.IsHomogeneous (d * p) := by
    refine (isHomogeneous_rho (isHomogeneous_H _)).sub ?_
    have := (isHomogeneous_C (Fin (d + 1)) ε).mul (isHomogeneous_rho (d := d)
      (isHomogeneous_ofMoments (mem_kernelSpace_iff.1 hPi).1))
    rwa [zero_add] at this
  have hpair : ∀ phi : MvPolynomial (Fin (d + 1)) (ZMod p), phi.IsHomogeneous (p - 1 - d) →
      (phi * G).coeff (topExpo (Fin (d + 1)) p) = 0 := by
    intro phi hphi
    have hC : mkT (Fin (d + 1)) p (C ε) = algebraMap (ZMod p) (TruncRing (Fin (d + 1)) p) ε := by
      rw [← MvPolynomial.algebraMap_eq]; rfl
    rw [← lam0_mkT, hG, map_sub, map_mul, hC, mkT_rho_ofMoments_basisForm, lam0_sub, lam0_algebraMap_mul,
      lam0_mkT, halt phi hphi, pairingLemma hd1 hd hphi _ hl, prod_topIndex_factorial, epsilon_Cconst]
    ring
  have hGmem : G ∈ truncIdeal (Fin (d + 1)) (ZMod p) p := by
    rw [mem_truncIdeal_iff_gen]
    ext e
    rw [coeff_trunc, MvPolynomial.coeff_zero]
    split_ifs with he
    · by_cases hdeg : ∑ i, e i = d * p
      · have hle : topExpo (Fin (d + 1)) p - e ≤ topExpo (Fin (d + 1)) p := tsub_le_self
        have hephi : (monomial (topExpo (Fin (d + 1)) p - e) (1 : ZMod p)).IsHomogeneous (p - 1 - d) := by
          refine isHomogeneous_monomial _ ?_
          rw [Finsupp.degree_eq_sum]
          simp only [Finsupp.tsub_apply, topExpo_apply]
          have h1 : ∑ i : Fin (d + 1), (p - 1 - e i) + ∑ i, e i = ∑ _i : Fin (d + 1), (p - 1) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ => by have := he i; omega
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hdeg] at h1
          have h2 : (d + 1) * (p - 1) = d * p + (p - 1 - d) := by
            obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
            subst hq
            simp only [Nat.add_sub_cancel]
            rw [add_mul, one_mul, mul_add, mul_one]
            omega
          omega
        have := hpair _ hephi
        rw [coeff_monomial_mul', if_pos hle, one_mul, tsub_tsub_cancel_of_le
          (fun i => by have := he i; simp only [topExpo_apply]; omega)] at this
        exact this
      · by_contra hne
        apply hdeg
        have := hGhom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
        simpa using this
    · rfl
  have hK : rho p d (ofMoments p (Hmom p (d * p) - C ε * basisForm p (topIndex d))) ∈
      truncIdeal (Fin (d + 1)) (ZMod p) p := by
    have h1 : rho p d (ofMoments p (Hmom p (d * p) - C ε * basisForm p (topIndex d))) - G =
        rho p d (ofMoments p (Hmom p (d * p))) - rho p d (H p (d * p)) := by
      rw [hG, map_sub, map_sub, map_mul, map_mul, algHom_C, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      ring
    have h2 : rho p d (ofMoments p (Hmom p (d * p))) - rho p d (H p (d * p)) ∈
        truncIdeal (Fin (d + 1)) (ZMod p) p := by
      rw [← Ideal.Quotient.eq]; exact mkT_rho_ofMoments_Hmom _
    have := Ideal.add_mem _ h2 hGmem
    rwa [← h1, sub_add_cancel] at this
  rw [← mem_truncIdeal_iff, restrictSeeds_eq, ← rename_rho hdp]
  exact rename_castLE_truncIdeal hdp _ hK

/-- **Corollary 3.14.** `R H_dp = 0`, from Theorem 3.13 and `R Π = 0`. -/
theorem raisingH (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) (hprod : ProductFormulaMomentStatement p d) :
    RaisingStatement p d := by
  rw [RaisingStatement, hprod, der_C_mul, C_mul', map_smul, trunc_raising_basisForm_top hp2 hd, smul_zero]

end Product

end AlonTarsiFourP
