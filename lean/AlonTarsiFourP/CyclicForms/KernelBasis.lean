/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.InterpolationLeading

/-!
# The basis of the lowering kernel (Theorem 3.6)

**Theorem 3.6** (`kernelBasis`): for `1 ≤ d ≤ b` the forms `𝒫_l(A)`, `1 ≤ l_1 < ⋯ < l_d ≤ b`, form a basis of
`𝒦_d`.

## Proof

The forms lie in `𝒦_d` (`basisForm_mem_kernelSpace`). For an index vector `l'` let `Λ_l'` be the linear form
`F ↦ [Y^(b𝟙)] Y^(a(l')) F(Y_0, ..., Y_d, 0, ..., 0)` (`lamL`). By Lemma 3.4 (b) and Lemma 3.5 (`pairing`),
`Λ_l'(𝒫_l) = ± (∏ l_i)⁻¹ [u^(b - l)] Δ(u) ∏_r h_r(u)^(a(l')_r)`, and the leading exponent of the polynomial on the
right is `b - l'` (`muExp_aOf`, `supDegree_T`). Hence the square matrix `(Λ_l'(𝒫_l))` is triangular for the
lexicographic order of `b - l` with nonzero diagonal (`triangular`), so it is invertible. The forms `Λ_l'` separate
`𝒦_d`: the lexicographically smallest monomial of a nonzero `F ∈ 𝒦_d` (Proposition 3.2) is `Y^(b𝟙 - a)` on
`Y_0, ..., Y_d` with `|a| = b - d`, and every such `a` is an `a(l')` (`exists_aOf`). This replaces the dimension count
of the paper.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Restriction

variable {d : ℕ}

variable (p d) in
/-- The restriction `Y_(d+1) = ⋯ = Y_b = 0`, into the polynomial ring in `Y_0, ..., Y_d`. -/
noncomputable def rho : MvPolynomial (Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin (d + 1)) (ZMod p) :=
  aeval fun i : Fin p => if h : (i : ℕ) < d + 1 then X ⟨i, h⟩ else 0

lemma rename_rho (hd : d + 1 ≤ p) (F : MvPolynomial (Fin p) (ZMod p)) :
    rename (Fin.castLE hd) (rho p d F) = restrictMoments p d F := by
  have : (rename (Fin.castLE hd)).comp (rho p d) = restrictMoments p d := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, rho, restrictMoments, aeval_X]
    by_cases h : (i : ℕ) < d + 1
    · rw [dif_pos h, if_pos (by omega), rename_X]; congr 1
    · rw [dif_neg h, if_neg (by omega), map_zero]
  rw [← this]; rfl

lemma coeff_rho (hd : d + 1 ≤ p) (F : MvPolynomial (Fin p) (ZMod p)) (e : Fin (d + 1) →₀ ℕ) :
    (rho p d F).coeff e = (restrictMoments p d F).coeff (Finsupp.mapDomain (Fin.castLE hd) e) := by
  rw [← rename_rho hd, coeff_rename_mapDomain _ (Fin.castLE_injective hd)]

lemma map_rho_momentSeries (hd : d + 1 ≤ p) :
    (momentSeries p).map (rho p d).toRingHom = liftSeries p d := by
  classical
  simp only [momentSeries, liftSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rho, aeval_X]
  have h : ∀ i : Fin p, Polynomial.C (if h : (i : ℕ) < d + 1 then
      (X ⟨i, h⟩ : MvPolynomial (Fin (d + 1)) (ZMod p)) else 0) * Polynomial.X ^ (i : ℕ) =
      if (i : ℕ) ≤ d then Polynomial.C (if h : (i : ℕ) < d + 1 then
        (X ⟨i, h⟩ : MvPolynomial (Fin (d + 1)) (ZMod p)) else 0) * Polynomial.X ^ (i : ℕ) else 0 := by
    intro i; split_ifs with h1 h2 <;> first | rfl | omega | simp
  rw [sum_congr rfl fun i _ => h i, ← sum_filter, filter_le_eq_map hd, sum_map]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.castLEEmb_apply, Fin.coe_castLE, j.2, dif_pos]

lemma rho_Pprod (hd : d + 1 ≤ p) (l : Fin d → ℕ) :
    rho p d (Pprod p l (momentSeries p)) = Pprod p l (liftSeries p d) := by
  have := Pprod_map (p := p) (rho p d).toRingHom l (momentSeries p)
  rw [map_rho_momentSeries hd] at this
  exact this.symm

lemma rho_truncIdeal : ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, rho p d F ∈ truncIdeal (Fin (d + 1)) (ZMod p) p := by
  intro F hF
  have : Ideal.map (rho p d) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin (d + 1)) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_pow, rho, aeval_X]
    split_ifs
    · exact Ideal.subset_span ⟨_, rfl⟩
    · rw [zero_pow hp.out.ne_zero]; exact Ideal.zero_mem _
  exact this (Ideal.mem_map_of_mem _ hF)

end Restriction

/-! ## The separating linear forms -/

section Forms

variable {d : ℕ}

variable (p d) in
/-- `Λ_l'(F) = [Y^(b𝟙)] Y^(a(l')) F(Y_0, ..., Y_d, 0, ..., 0)`. -/
noncomputable def lamL (l' : Fin d → ℕ) : MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] ZMod p :=
  lcoeff (ZMod p) (topExpo (Fin (d + 1)) p) ∘ₗ LinearMap.mulLeft (ZMod p) (monomial (aOf p l') 1) ∘ₗ
    (rho p d).toLinearMap

lemma lamL_apply (l' : Fin d → ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    lamL p d l' F = (monomial (aOf p l') 1 * rho p d F).coeff (topExpo (Fin (d + 1)) p) := rfl

lemma lamL_trunc (l' : Fin d → ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    lamL p d l' (trunc p F) = lamL p d l' F := by
  rw [← sub_eq_zero, ← map_sub]
  have hmem : trunc p F - F ∈ truncIdeal (Fin p) (ZMod p) p := by
    rw [mem_truncIdeal_iff, map_sub, trunc_trunc, sub_self]
  have h2 := Ideal.mul_mem_left _ (monomial (aOf p l') (1 : ZMod p)) (rho_truncIdeal _ hmem)
  rw [mem_truncIdeal_iff_gen] at h2
  have := congrArg (fun G : MvPolynomial (Fin (d + 1)) (ZMod p) => G.coeff (topExpo (Fin (d + 1)) p)) h2
  simp only [coeff_trunc, if_pos topExpo_reduced] at this
  rw [lamL_apply]
  exact this

lemma lamL_basisForm (hd : d + 1 ≤ p) (l' l : Fin d → ℕ) :
    lamL p d l' (basisForm p l) = lam0 (monomial (aOf p l') 1) (Pprod p l (momentSeriesD p d)) := by
  rw [basisForm, lamL_trunc, lamL_apply, rho_Pprod hd, ← lam0_mkT, ← Pprod_map, map_liftSeries]

lemma prod_l_ne_zero {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) : (∏ i, (l i : ZMod p)) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => natCast_ne_zero_of_lt ((mem_basisIndex.1 hl).1 i).1
    (by have := ((mem_basisIndex.1 hl).1 i).2; have := hp.out.one_lt; omega)

/-- The pairing matrix: `Λ_l'(𝒫_l) = (∏ l_i)⁻¹ (-1)^q [u^(b - l)] T_(a(l'))`. -/
lemma lamL_basisForm_eq (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {l' l : Fin d → ℕ} (hl' : l' ∈ basisIndex p d)
    (hl : l ∈ basisIndex p d) :
    lamL p d l' (basisForm p l) =
      (∏ i, (l i : ZMod p))⁻¹ * ((-1) ^ (d + 1).choose 2 * (Tpoly (p := p) (aOf p l')).coeff (nuExp p l)) := by
  have hp1 := hp.out.one_lt
  rw [lamL_basisForm (by omega), eq_inv_mul_iff_mul_eq₀ (prod_l_ne_zero hl)]
  have hb : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1 := (mem_basisIndex.1 hl).1
  rw [pairing hd (isHomogeneous_aOf hl' (by omega)) l hb]
  have hcoe : ((-1 : MvPolynomial (Fin d) (ZMod p)) ^ (d + 1).choose 2) = C ((-1) ^ (d + 1).choose 2) := by simp
  rw [hcoe, mul_assoc, coeff_C_mul, Tpoly, nuExp]

lemma nuExp_injective {l l' : Fin d → ℕ} (hl : l ∈ basisIndex p d) (hl' : l' ∈ basisIndex p d)
    (h : nuExp p l = nuExp p l') : l = l' := by
  funext i
  have := congrArg (fun f : Fin d →₀ ℕ => f i) h
  simp only [nuExp, Finsupp.coe_equivFunOnFinite_symm] at this
  have h1 := (mem_basisIndex.1 hl).1 i
  have h2 := (mem_basisIndex.1 hl').1 i
  omega

/-- The pairing matrix is triangular with nonzero diagonal: a combination of the `𝒫_l` killed by every `Λ_l'`
is trivial. -/
lemma triangular (hd1 : 1 ≤ d) (hd : d ≤ p - 1) (c : basisIndex p d → ZMod p)
    (hc : ∀ l' : basisIndex p d, ∑ l : basisIndex p d, lamL p d (l' : Fin d → ℕ) (basisForm p (l : Fin d → ℕ)) * c l = 0) : c = 0 := by
  classical
  by_contra hne
  have hS : (univ.filter fun l : basisIndex p d => c l ≠ 0).Nonempty := by
    by_contra hS
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hS
    exact hne (funext fun l => by simpa using hS (mem_univ l))
  obtain ⟨l0, hl0, hmin⟩ := exists_min_image _ (fun l : basisIndex p d => toLex (nuExp p (l : Fin d → ℕ))) hS
  have h := hc l0
  rw [sum_eq_single l0] at h
  · rw [lamL_basisForm_eq hd1 hd l0.2 l0.2, ← muExp_aOf l0.2] at h
    have h1 := prod_l_ne_zero l0.2
    have h2 := coeff_T_muExp_ne_zero (p := p) (aOf p (l0 : Fin d → ℕ))
    have h3 : ((-1 : ZMod p) ^ (d + 1).choose 2) ≠ 0 := ((isUnit_one.neg).pow _).ne_zero
    exact (mem_filter.1 hl0).2 ((mul_eq_zero.1 h).resolve_left
      (mul_ne_zero (inv_ne_zero h1) (mul_ne_zero h3 h2)))
  · intro l _ hl
    by_cases hcl : c l = 0
    · rw [hcl, mul_zero]
    have hle := hmin l (mem_filter.2 ⟨mem_univ _, hcl⟩)
    have hne' : nuExp p (l0 : Fin d → ℕ) ≠ nuExp p (l : Fin d → ℕ) := fun h =>
      hl (Subtype.ext (nuExp_injective l.2 l0.2 h.symm))
    have hlt : toLex (muExp (aOf p (l0 : Fin d → ℕ))) < toLex (nuExp p (l : Fin d → ℕ)) := by
      rw [muExp_aOf l0.2]
      exact lt_of_le_of_ne hle (fun h => hne' (toLex.injective h))
    rw [lamL_basisForm_eq hd1 hd l0.2 l.2, coeff_T_eq_zero_of_lt _ hlt, mul_zero, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ l0) h

end Forms

/-! ## Separation and the theorem -/

section Theorem

variable {d : ℕ}

lemma sum_fin_castLE (hd : d + 1 ≤ p) (β : Fin p → ℕ) (hβ : ∀ t : Fin p, d < (t : ℕ) → β t = 0) :
    ∑ t : Fin p, β t = ∑ r : Fin (d + 1), β (Fin.castLE hd r) := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun t : Fin p => (t : ℕ) ≤ d)]
  rw [sum_eq_zero (s := univ.filter fun t : Fin p => ¬ (t : ℕ) ≤ d) fun t ht => hβ t (by
    simp only [mem_filter, mem_univ, true_and] at ht; omega), add_zero, filter_le_eq_map hd, sum_map]
  rfl

/-- The forms `Λ_l'` separate `𝒦_d`. -/
lemma separation (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {F : MvPolynomial (Fin p) (ZMod p)}
    (hF : F ∈ kernelSpace p d) (h0 : ∀ l' ∈ basisIndex p d, lamL p d l' F = 0) : F = 0 := by
  classical
  have hp1 := hp.out.one_lt
  have hdp : d + 1 ≤ p := by omega
  by_contra hF0
  obtain ⟨β, hβ, -, hβd, -⟩ := lexMin_support hd1 hd hF hF0
  obtain ⟨hhom, hred, -⟩ := mem_kernelSpace_iff.1 hF
  have hsupp : toExp β ∈ F.support := MvPolynomial.mem_support_iff.2 hβ
  have hβp : ∀ t, β t < p := fun t => hred _ hsupp t
  have hdeg : ∑ t : Fin p, β t = d * p := by
    have := hhom hβ
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  set a : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r => p - 1 - β (Fin.castLE hdp r) with ha
  have hsum : ∑ r : Fin (d + 1), a r = p - 1 - d := by
    have h1 : ∑ r : Fin (d + 1), a r + ∑ r : Fin (d + 1), β (Fin.castLE hdp r) =
        ∑ _r : Fin (d + 1), (p - 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      simp only [ha, Finsupp.coe_equivFunOnFinite_symm]
      have := hβp (Fin.castLE hdp r)
      omega
    rw [← sum_fin_castLE hdp β hβd, hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (d + 1) * (p - 1) = d * p + (p - 1 - d) := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      subst hq
      simp only [Nat.add_sub_cancel]
      rw [add_mul, one_mul, mul_add, mul_one]
      omega
    omega
  obtain ⟨l', hl', hal⟩ := exists_aOf (by omega) hd a hsum
  have := h0 l' hl'
  rw [lamL_apply, hal, coeff_monomial_mul'] at this
  have hle : a ≤ topExpo (Fin (d + 1)) p := fun r => by
    simp only [ha, Finsupp.coe_equivFunOnFinite_symm, topExpo_apply]; omega
  rw [if_pos hle, one_mul, coeff_rho hdp] at this
  have hexp : Finsupp.mapDomain (Fin.castLE hdp) (topExpo (Fin (d + 1)) p - a) = toExp β := by
    ext t
    by_cases ht : (t : ℕ) ≤ d
    · have : t = Fin.castLE hdp ⟨t, by omega⟩ := Fin.ext rfl
      rw [this, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hdp)]
      simp only [Finsupp.tsub_apply, topExpo_apply, ha, Finsupp.coe_equivFunOnFinite_symm, toExp_apply]
      have := hβp (Fin.castLE hdp ⟨t, by omega⟩)
      omega
    · rw [Finsupp.mapDomain_notin_range, toExp_apply, hβd t (by omega)]
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [Fin.coe_castLE] at this
      omega
  rw [hexp, coeff_restrictMoments F β hβd] at this
  exact hβ this

/-- **Theorem 3.6.** For `1 ≤ d ≤ b` the forms `𝒫_l(A)` with `1 ≤ l_1 < ⋯ < l_d ≤ b` form a basis of the lowering
kernel `𝒦_d`. -/
theorem kernelBasis (hd1 : 1 ≤ d) (hd : d ≤ p - 1) : KernelBasisStatement p d := by
  classical
  set I := basisIndex p d
  let M : Matrix I I (ZMod p) := fun l' l => lamL p d (l' : Fin d → ℕ) (basisForm p (l : Fin d → ℕ))
  have hinj : Function.Injective M.mulVec := by
    intro c c' h
    have := triangular hd1 hd (c - c') fun l' => by
      have := congrFun h l'
      simp only [Matrix.mulVec, dotProduct, M] at this
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
      rw [this, sub_self]
    exact sub_eq_zero.1 this
  have hsurj : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hmem : ∀ l : I, basisForm p (l : Fin d → ℕ) ∈ kernelSpace p d := fun l =>
    basisForm_mem_kernelSpace _ (mem_basisIndex.1 l.2).1
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := triangular hd1 hd g fun l' => by
      have := congrArg (lamL p d (l' : Fin d → ℕ)) hg
      rw [map_sum, map_zero] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
    exact congrFun this
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact hmem ⟨l, hl⟩
    · intro F hF
      obtain ⟨c, hc⟩ := hsurj fun l' : I => lamL p d (l' : Fin d → ℕ) F
      have hG : F - ∑ l : I, c l • basisForm p (l : Fin d → ℕ) ∈ kernelSpace p d :=
        Submodule.sub_mem _ hF (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hmem l))
      have hG0 := separation hd1 hd hG fun l' hl' => by
        have := congrFun hc ⟨l', hl'⟩
        simp only [Matrix.mulVec, dotProduct, M] at this
        rw [map_sub, map_sum, ← this, sub_eq_zero]
        exact sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [sub_eq_zero] at hG0
      rw [hG0]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, l.2, rfl⟩)

end Theorem

end AlonTarsiFourP
