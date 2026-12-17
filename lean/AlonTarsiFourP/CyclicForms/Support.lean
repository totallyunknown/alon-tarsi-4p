/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.KernelBasis

/-!
# Corollary 3.3 (support)

**Corollary 3.3** (`support : SupportStatement p d`): a nonzero `F ∈ 𝒦_d` does not vanish on the seeds supported on
any set `S` of `d + 1` positions.

## Proof

Enumerate `S = {s_0 < ⋯ < s_d}`. On the seeds supported on `S` the moments `Y_0, ..., Y_d` are coordinates `z_k`
(the matrix `M_(ik) = s_k^i/i!` is invertible, `det_Mmat_ne_zero`), and the higher moments are linear forms in them.
The substitution `Φ` (`Phi`) of these coordinates maps the ideal of `p`-th powers into itself. For the
lexicographically smallest monomial `Y^β` of `F` (Proposition 3.2, `β` supported on `0, ..., d`), the coefficient of
`z^β` in `Φ(F)` is the coefficient of `Y^β` in `F` (`coeff_Phi_lexMin`): a monomial `Y^α` of `F` contributes to
`z^β` only if `α_k ≤ β_k` for `k ≤ d` and `|α| = |β|`, which forces `α = β` by the minimality of `β`. This replaces
the weight argument of the paper.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Support

variable {d : ℕ} {S : Finset (Fin p)} (hS : S.card = d + 1)

include hS

/-- The enumeration `s_0 < ⋯ < s_d` of `S`. -/
noncomputable def sEnum : Fin (d + 1) → Fin p := S.orderEmbOfFin hS

lemma sEnum_injective : Function.Injective (sEnum hS) := (S.orderEmbOfFin hS).injective

lemma sum_S_eq {M : Type*} [AddCommMonoid M] (f : Fin p → M) :
    ∑ j ∈ S, f j = ∑ k : Fin (d + 1), f (sEnum hS k) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ S hS]
  rw [sum_map]; rfl

/-- `M_(ik) = s_k^i / i!` for `i, k ≤ d`. -/
noncomputable def Mmat : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  Matrix.of fun i k => ((i : ℕ)! : ZMod p)⁻¹ * (((sEnum hS k : ℕ) : ZMod p)) ^ (i : ℕ)

lemma det_Mmat_ne_zero (hd : d + 1 ≤ p) : (Mmat hS).det ≠ 0 := by
  have h : Mmat hS = Matrix.diagonal (fun i : Fin (d + 1) => ((i : ℕ)! : ZMod p)⁻¹) *
      (Matrix.vandermonde fun k => ((sEnum hS k : ℕ) : ZMod p)).transpose := by
    ext i k
    simp [Mmat, Matrix.diagonal_mul, Matrix.vandermonde]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => inv_ne_zero (factorial_ne_zero_zmod (by omega)))
    (Matrix.det_vandermonde_ne_zero_iff.2 fun a b hab => sEnum_injective hS (Fin.ext ?_))
  have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hab
  rwa [Nat.mod_eq_of_lt (sEnum hS a).2, Nat.mod_eq_of_lt (sEnum hS b).2] at this

/-- The seed variables in the coordinates `z_k = Y_k`: `x_(s_k) = ∑_m (M⁻¹)_(km) z_m`. -/
noncomputable def Lmap : MvPolynomial (Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin (d + 1)) (ZMod p) :=
  aeval fun j => if j ∈ S then ∑ m, C ((Mmat hS)⁻¹ (Function.invFun (sEnum hS) j) m) * X m else 0

/-- The substitution `Y_i ↦ Y_i(x)` on the seeds supported on `S`, in the coordinates `z`. -/
noncomputable def Phi : MvPolynomial (Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin (d + 1)) (ZMod p) :=
  ((Lmap hS).comp (restrictSeeds p S)).comp (ofMoments p)

/-- The coefficient matrix `A = V M⁻¹` of the higher moments. -/
noncomputable def Amat : Matrix (Fin p) (Fin (d + 1)) (ZMod p) :=
  (Matrix.of fun (i : Fin p) (k : Fin (d + 1)) =>
    ((i : ℕ)! : ZMod p)⁻¹ * (((sEnum hS k : ℕ) : ZMod p)) ^ (i : ℕ)) * (Mmat hS)⁻¹

lemma Phi_X (i : Fin p) : Phi hS (X i) = ∑ m, C (Amat hS i m) * X m := by
  classical
  rw [Phi, AlgHom.comp_apply, AlgHom.comp_apply, ofMoments, aeval_X, momentY, momentX, map_mul, map_mul,
    map_sum, map_sum]
  have h1 : ∀ j : Fin p, Lmap hS (restrictSeeds p S (C (((j : ℕ) : ZMod p) ^ (i : ℕ)) * X j)) =
      if j ∈ S then C (((j : ℕ) : ZMod p) ^ (i : ℕ)) *
        ∑ m, C ((Mmat hS)⁻¹ (Function.invFun (sEnum hS) j) m) * X m else 0 := by
    intro j
    rw [map_mul, map_mul, restrictSeeds, aeval_X, algHom_C, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    split_ifs with hj
    · rw [Lmap, aeval_X, if_pos hj]
    · rw [map_zero, mul_zero]
  simp only [h1]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_S_eq hS]
  simp only [Function.leftInverse_invFun (sEnum_injective hS) _, restrictSeeds, Lmap, algHom_C,
    MvPolynomial.algebraMap_eq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [Amat, Matrix.mul_apply, Matrix.of_apply, map_sum, sum_mul, map_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma Amat_castLE (hd : d + 1 ≤ p) (i : Fin (d + 1)) (m : Fin (d + 1)) :
    Amat hS (Fin.castLE hd i) m = if i = m then 1 else 0 := by
  have : Amat hS (Fin.castLE hd i) m = (Mmat hS * (Mmat hS)⁻¹) i m := by
    simp only [Amat, Matrix.mul_apply, Matrix.of_apply, Fin.coe_castLE, Mmat]
  rw [this, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_Mmat_ne_zero hS hd)), Matrix.one_apply]

lemma Phi_X_castLE (hd : d + 1 ≤ p) (i : Fin (d + 1)) : Phi hS (X (Fin.castLE hd i)) = X i := by
  classical
  rw [Phi_X, sum_eq_single i (fun m _ hm => by rw [Amat_castLE hS hd, if_neg (Ne.symm hm), map_zero, zero_mul])
    (by simp), Amat_castLE hS hd, if_pos rfl, map_one, one_mul]

lemma isHomogeneous_Phi_X (i : Fin p) : (Phi hS (X i)).IsHomogeneous 1 := by
  rw [Phi_X]
  exact IsHomogeneous.sum _ _ _ fun m _ => by
    simpa using (isHomogeneous_C (Fin (d + 1)) (Amat hS i m)).mul (isHomogeneous_X (ZMod p) m)

lemma Phi_truncIdeal :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, Phi hS F ∈ truncIdeal (Fin (d + 1)) (ZMod p) p := by
  intro F hF
  have : Ideal.map (Phi hS) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin (d + 1)) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_pow, Phi_X, sum_pow_char]
    refine Ideal.sum_mem _ fun m _ => ?_
    rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  exact this (Ideal.mem_map_of_mem _ hF)

lemma Lmap_truncIdeal :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, Lmap hS F ∈ truncIdeal (Fin (d + 1)) (ZMod p) p := by
  intro F hF
  have : Ideal.map (Lmap hS) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin (d + 1)) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [map_pow, Lmap, aeval_X]
    split_ifs
    · rw [sum_pow_char]
      refine Ideal.sum_mem _ fun m _ => ?_
      rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
    · rw [zero_pow hp.out.ne_zero]; exact Ideal.zero_mem _
  exact this (Ideal.mem_map_of_mem _ hF)

end Support

section Coeff

variable {d : ℕ} {S : Finset (Fin p)} (hS : S.card = d + 1)

include hS

lemma Phi_monomial (α : Fin p →₀ ℕ) (c : ZMod p) :
    Phi hS (monomial α c) = C c * ∏ i, Phi hS (X i) ^ α i := by
  rw [monomial_eq, map_mul, algHom_C, MvPolynomial.algebraMap_eq, map_finsuppProd,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_pow]

lemma sum_split (hd : d + 1 ≤ p) (α : Fin p → ℕ) :
    ∑ i : Fin p, α i = ∑ k : Fin (d + 1), α (Fin.castLE hd k) +
      ∑ i ∈ univ.filter (fun i : Fin p => ¬ (i : ℕ) ≤ d), α i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin p => (i : ℕ) ≤ d), filter_le_eq_map hd, sum_map]
  rfl

omit hS in
lemma coeff_X_pow_mul_ne_zero {k : ℕ} {i : Fin k} {n : ℕ} {Q : MvPolynomial (Fin k) (ZMod p)} {m : Fin k →₀ ℕ}
    (h : (X i ^ n * Q).coeff m ≠ 0) : n ≤ m i := by
  rw [X_pow_eq_monomial, coeff_monomial_mul'] at h
  by_contra hn
  exact h (if_neg (fun hle => hn (Finsupp.single_le_iff.1 hle)))

/-- Only the monomial `Y^β` of `F` contributes to `z^β` in `Φ(F)`. -/
lemma eq_of_coeff_Phi_ne_zero (hd : d + 1 ≤ p) {F : MvPolynomial (Fin p) (ZMod p)} {β : Fin p → ℕ}
    (hlex : ∀ e, cf F e ≠ 0 → toLex β ≤ toLex e) {α : Fin p →₀ ℕ} (hα : F.coeff α ≠ 0)
    (hc : (∏ i, Phi hS (X i) ^ α i).coeff
      (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hd k)) ≠ 0) :
    ⇑α = β := by
  classical
  have hhom : (∏ i, Phi hS (X i) ^ α i).IsHomogeneous (∑ i, α i) :=
    IsHomogeneous.prod (univ : Finset (Fin p)) (fun i => Phi hS (X i) ^ α i) (fun i => α i)
      fun i _ => by simpa using (isHomogeneous_Phi_X hS i).pow (α i)
  have hdeg := hhom hc
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.coe_equivFunOnFinite_symm] at hdeg
  have hbound : ∀ k : Fin (d + 1), α (Fin.castLE hd k) ≤ β (Fin.castLE hd k) := by
    intro k
    have hsplit := Fintype.prod_eq_mul_prod_compl (Fin.castLE hd k) (fun i => Phi hS (X i) ^ α i)
    rw [hsplit, Phi_X_castLE hS hd] at hc
    simpa using coeff_X_pow_mul_ne_zero hc
  have hle := hlex (⇑α) (by rw [cf, show toExp (⇑α) = α from Finsupp.ext fun _ => rfl]; exact hα)
  by_contra hne
  have hlt : toLex β < toLex (⇑α) := lt_of_le_of_ne hle (fun h => hne (toLex.injective h).symm)
  obtain ⟨t, ht, htlt⟩ := hlt
  simp only [Pi.toLex_apply] at ht htlt
  by_cases htd : (t : ℕ) ≤ d
  · have := hbound ⟨t, by omega⟩
    have e1 : Fin.castLE hd ⟨t, by omega⟩ = t := Fin.ext rfl
    rw [e1] at this
    omega
  · have hagree : ∀ k : Fin (d + 1), α (Fin.castLE hd k) = β (Fin.castLE hd k) := fun k =>
      (ht (Fin.castLE hd k) (by rw [Fin.lt_def, Fin.coe_castLE]; omega)).symm
    have h1 := sum_split hS hd (⇑α)
    have h2 : ∑ k : Fin (d + 1), β (Fin.castLE hd k) = ∑ k : Fin (d + 1), α (Fin.castLE hd k) :=
      sum_congr rfl fun k _ => (hagree k).symm
    rw [h2] at hdeg
    have h3 : ∑ i ∈ univ.filter (fun i : Fin p => ¬ (i : ℕ) ≤ d), α i = 0 := by omega
    have h4 := (sum_eq_zero_iff.1 h3) t (by simp only [mem_filter, mem_univ, true_and]; omega)
    omega

/-- The coefficient of `z^β` in `Φ(F)` for the lexicographically smallest monomial `Y^β` of `F`. -/
lemma coeff_Phi_lexMin (hd : d + 1 ≤ p) {F : MvPolynomial (Fin p) (ZMod p)} {β : Fin p → ℕ}
    (hlex : ∀ e, cf F e ≠ 0 → toLex β ≤ toLex e) (hβd : ∀ t : Fin p, d < (t : ℕ) → β t = 0) :
    (Phi hS F).coeff (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hd k)) = cf F β := by
  classical
  set βz : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hd k) with hβz
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp only [Phi_monomial, MvPolynomial.coeff_C_mul]
  have hmain : (∏ i, Phi hS (X i) ^ (toExp β) i) = monomial βz 1 := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin p => (i : ℕ) ≤ d), filter_le_eq_map hd, prod_map,
      prod_eq_one (s := univ.filter fun i : Fin p => ¬ (i : ℕ) ≤ d) (fun i hi => by
        rw [toExp_apply, hβd i (by simp only [mem_filter, mem_univ, true_and] at hi; omega), pow_zero]), mul_one]
    simp only [Fin.castLEEmb_apply, Phi_X_castLE hS hd, toExp_apply, X_pow_eq_monomial]
    rw [← monomial_sum_one]
    rw [show (∑ i : Fin (d + 1), Finsupp.single i (β (Fin.castLE hd i))) = βz from Finsupp.ext fun k => by
      rw [Finsupp.finsetSum_apply]; simp [hβz, Finsupp.single_apply]]
  have hrest : ∀ α ∈ F.support, α ≠ toExp β → F.coeff α * (∏ i, Phi hS (X i) ^ α i).coeff βz = 0 := by
    intro α hα hne
    by_contra hc
    have := eq_of_coeff_Phi_ne_zero hS hd hlex (MvPolynomial.mem_support_iff.1 hα) (right_ne_zero_of_mul hc)
    exact hne (Finsupp.ext fun t => by rw [toExp_apply, ← this])
  by_cases hβ : toExp β ∈ F.support
  · rw [sum_eq_single (toExp β) hrest (fun h => absurd hβ h), hmain, coeff_monomial, if_pos rfl, mul_one]
    rfl
  · have h0 : cf F β = 0 := by
      rw [cf]; exact MvPolynomial.notMem_support_iff.1 hβ
    rw [h0]
    exact sum_eq_zero fun α hα => hrest α hα (fun h => hβ (h ▸ hα))

end Coeff

/-- **Corollary 3.3.** A nonzero element of `𝒦_d` does not vanish on the seeds supported on any set of `d + 1`
positions. -/
theorem support {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) : SupportStatement p d := by
  intro F hF hF0 S hS h0
  have hp1 := hp.out.one_lt
  have hdp : d + 1 ≤ p := by omega
  obtain ⟨β, hβ, hlex, hβd, -⟩ := lexMin_support hd1 hd hF hF0
  obtain ⟨-, hred, -⟩ := mem_kernelSpace_iff.1 hF
  have hβp : ∀ t, β t < p := fun t => hred _ (MvPolynomial.mem_support_iff.2 hβ) t
  have hmem : restrictSeeds p S (ofMoments p F) ∈ truncIdeal (Fin p) (ZMod p) p := (mem_truncIdeal_iff _).2 h0
  have h1 := Lmap_truncIdeal hS _ hmem
  rw [mem_truncIdeal_iff_gen] at h1
  have h2 := congrArg (fun G : MvPolynomial (Fin (d + 1)) (ZMod p) =>
    G.coeff (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hdp k))) h1
  simp only [coeff_trunc, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [if_pos (show IsReducedExp p (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => β (Fin.castLE hdp k))
    from fun k => hβp _)] at h2
  have hPhi : Phi hS F = Lmap hS (restrictSeeds p S (ofMoments p F)) := by
    simp only [Phi, AlgHom.comp_apply]
  rw [← hPhi, coeff_Phi_lexMin hS hdp hlex hβd] at h2
  exact hβ h2

end AlonTarsiFourP
