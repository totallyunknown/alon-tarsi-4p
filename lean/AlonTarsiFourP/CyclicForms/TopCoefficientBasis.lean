/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.TopPairing
import AlonTarsiFourP.CyclicForms.Triangular

/-!
# The top coefficient of `𝒫_(1,...,d)(A)` (Corollary 3.7)

* `sign_revPerm`: the reversal of `Fin d` has sign `(-1)^C(d,2)`.
* `coeff_vdm_X_rev`: the coefficient of `u_1^(d-1) u_2^(d-2) ⋯ u_d^0` in `Δ(u) = ∏_{i<j} (u_j - u_i)` is
  `(-1)^C(d,2)`.
* `coeff_rename_restrict`: restricting the moment variables to `Y_0, ..., Y_d` (`restrictMoments`) is the same as
  renaming from the polynomial ring in `d + 1` variables, on the coefficients.
* `topCoeff` (**Corollary 3.7**): `[Y_0^d Y_1^b ⋯ Y_d^b] 𝒫_(1,...,d)(A) = (-1)^d/d!`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The reversal and the Vandermonde coefficient -/

section Vandermonde

lemma card_Ioi_sum (d : ℕ) : ∑ i : Fin d, (Ioi i).card = d.choose 2 := by
  rw [← sum_fin_val d]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]
  omega

lemma vdm_comp_rev {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) (hc : ∀ i : Fin d, c i = ((i : ℕ) : R)) :
    vdm (c ∘ Fin.revPerm) = (-1) ^ d.choose 2 * vdm c := by
  rw [vdm, vdm, ← card_Ioi_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.1 hj
  have hij' : (i : ℕ) < j := hij
  simp only [Function.comp_apply, Fin.revPerm_apply, hc, Fin.val_rev]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The reversal of `Fin d` has sign `(-1)^C(d,2)`. -/
lemma sign_revPerm (d : ℕ) : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤˣ) : ℤ) = (-1) ^ d.choose 2 := by
  have h1 := vdm_comp_perm (fun i : Fin d => ((i : ℕ) : ℤ)) Fin.revPerm
  rw [vdm_comp_rev _ fun i => rfl] at h1
  have hne : vdm (fun i : Fin d => ((i : ℕ) : ℤ)) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_
    have := Finset.mem_Ioi.1 hj
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h => (ne_of_gt this) (Fin.ext h)
  have := mul_right_cancel₀ hne h1
  rw [this]
  simp

variable {R : Type*} [CommRing R]

lemma vdm_X_eq_sum {k : ℕ} :
    vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) R)) =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : MvPolynomial (Fin k) R) * monomial (permExpo 1 σ) 1 := by
  rw [vdm_eq_det, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.vandermonde_apply]
  rw [permExpo, monomial_sum_one]
  refine prod_congr rfl fun i _ => ?_
  rw [X_pow_eq_monomial, one_mul]

/-- The coefficient of `∏_t u_t^(d-1-t)` in `Δ(u)` is `(-1)^C(d,2)`. -/
lemma coeff_vdm_X_rev (d : ℕ) :
    (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).coeff
      (Finsupp.equivFunOnFinite.symm fun t : Fin d => d - 1 - t) = (-1) ^ d.choose 2 := by
  classical
  rw [vdm_X_eq_sum, coeff_sum]
  have hcoe : ∀ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : MvPolynomial (Fin d) R) =
      C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) := fun σ => by simp
  simp only [hcoe, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single Fin.revPerm]
  · rw [if_pos, sign_revPerm]
    · push_cast; rfl
    · ext t
      rw [permExpo_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      omega
  · intro σ _ hσ
    rw [if_neg]
    intro h
    apply hσ
    have h2 : σ.symm = Fin.revPerm := by
      ext t
      have := congrArg (fun f : Fin d →₀ ℕ => f t) h
      simp only [permExpo_apply, Finsupp.coe_equivFunOnFinite_symm, one_mul] at this
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [← Fin.revPerm_symm, ← h2, Equiv.symm_symm]
  · simp

end Vandermonde

/-! ## Restriction to `Y_0, ..., Y_d` -/

section Restrict

variable {d : ℕ}

lemma filter_le_eq_map (hd : d + 1 ≤ p) :
    (univ.filter fun i : Fin p => (i : ℕ) ≤ d) = univ.map (Fin.castLEEmb hd) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
  constructor
  · intro h; exact ⟨⟨i, by omega⟩, Fin.ext rfl⟩
  · rintro ⟨j, rfl⟩; simp only [Fin.coe_castLE]; omega

lemma map_restrict_momentSeries (hd : d + 1 ≤ p) :
    (momentSeries p).map (restrictMoments p d).toRingHom =
      (liftSeries p d).map (rename (Fin.castLE hd)).toRingHom := by
  classical
  simp only [momentSeries, liftSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, restrictMoments, aeval_X,
    rename_X]
  have h : ∀ i : Fin p, Polynomial.C (if (i : ℕ) ≤ d then (X i : MvPolynomial (Fin p) (ZMod p)) else 0) *
      Polynomial.X ^ (i : ℕ) = if (i : ℕ) ≤ d then Polynomial.C (X i) * Polynomial.X ^ (i : ℕ) else 0 := by
    intro i; split_ifs <;> simp
  rw [sum_congr rfl fun i _ => h i, ← sum_filter, filter_le_eq_map hd, sum_map]
  rfl

lemma topExp_eq_mapDomain (hd : d + 1 ≤ p) :
    topExp p d = Finsupp.mapDomain (Fin.castLE hd)
      (Finsupp.equivFunOnFinite.symm fun j : Fin (d + 1) => if (j : ℕ) = 0 then d else p - 1) := by
  ext i
  by_cases hi : (i : ℕ) ≤ d
  · have : i = Fin.castLE hd ⟨i, by omega⟩ := Fin.ext rfl
    rw [this, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hd)]
    simp only [topExp, Finsupp.coe_equivFunOnFinite_symm, Fin.coe_castLE]
    split_ifs <;> omega
  · rw [Finsupp.mapDomain_notin_range]
    · simp only [topExp, Finsupp.coe_equivFunOnFinite_symm]
      rw [if_neg (by omega), if_neg hi]
    · rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [Fin.coe_castLE] at this
      omega

/-- The coefficient of `Y_0^d Y_1^b ⋯ Y_d^b` in `𝒫_l(A)` is the coefficient of the same monomial in `𝒫_l` of
the moment series in `d + 1` variables. -/
lemma basisForm_coeff_topExp (hd : d + 1 ≤ p) (l : Fin d → ℕ) :
    (basisForm p l).coeff (topExp p d) = (Pprod p l (liftSeries p d)).coeff
      (Finsupp.equivFunOnFinite.symm fun j : Fin (d + 1) => if (j : ℕ) = 0 then d else p - 1) := by
  have hp1 := hp.out.one_lt
  have hred : IsReducedExp p (topExp p d) := fun i => by
    simp only [topExp, Finsupp.coe_equivFunOnFinite_symm]; split_ifs <;> omega
  rw [basisForm, coeff_trunc, if_pos hred]
  have hz : ∀ t : Fin p, d < (t : ℕ) → (fun i : Fin p => if (i : ℕ) = 0 then d else if (i : ℕ) ≤ d then p - 1 else 0) t = 0 :=
    fun t ht => by simp only; rw [if_neg (by omega), if_neg (by omega)]
  have h1 := coeff_restrictMoments (Pprod p l (momentSeries p)) _ hz
  rw [cf] at h1
  change _ = (Pprod p l (momentSeries p)).coeff (topExp p d) at h1
  rw [← h1]
  have h2 : restrictMoments p d (Pprod p l (momentSeries p)) = rename (Fin.castLE hd) (Pprod p l (liftSeries p d)) := by
    have := Pprod_map (p := p) (restrictMoments p d).toRingHom l (momentSeries p)
    rw [map_restrict_momentSeries hd, Pprod_map] at this
    exact this.symm
  rw [h2]
  change (rename (Fin.castLE hd) (Pprod p l (liftSeries p d))).coeff (topExp p d) = _
  rw [topExp_eq_mapDomain hd, coeff_rename_mapDomain _ (Fin.castLE_injective hd)]

end Restrict

/-! ## Corollary 3.7 -/

section TopCoeff

variable {d : ℕ}

lemma sum_single_const {k : ℕ} (n : ℕ) (t : Fin k) : (∑ i : Fin k, Finsupp.single i n) t = n := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma prod_X_pow_eq {k : ℕ} (n : ℕ) :
    (∏ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p))) ^ n = monomial (∑ i : Fin k, Finsupp.single i n) 1 := by
  rw [← prod_pow, monomial_sum_one]
  exact prod_congr rfl fun i _ => X_pow_eq_monomial

lemma prod_topIndex (d : ℕ) : ∏ i : Fin d, ((topIndex d i : ℕ) : ZMod p) = ((d ! : ℕ) : ZMod p) := by
  rw [← Nat.cast_prod]
  congr 1
  rw [show (∏ i : Fin d, topIndex d i) = ∏ i : Fin d, ((i : ℕ) + 1) from rfl,
    Fin.prod_univ_eq_prod_range (fun i => i + 1) d, prod_range_add_one_eq_factorial]

/-- **Corollary 3.7.** `[Y_0^d Y_1^b ⋯ Y_d^b] 𝒫_(1,...,d)(A) = (-1)^d/d!`. -/
theorem topCoeff (hd : d ≤ p - 1) : TopCoeffStatement p d := by
  classical
  have hp1 := hp.out.one_lt
  have hd' : d + 1 ≤ p := by omega
  have hl : ∀ i, 1 ≤ topIndex d i ∧ topIndex d i ≤ p - 1 := fun i => by
    simp only [topIndex]; omega
  have hpair := pairing hd (isHomogeneous_X_pow (0 : Fin (d + 1)) (p - 1 - d)) (topIndex d) hl
  -- the left side
  rw [prod_topIndex, ← map_liftSeries, Pprod_map, lam0_mkT, X_pow_eq_monomial, coeff_monomial_mul'] at hpair
  have hle : Finsupp.single (0 : Fin (d + 1)) (p - 1 - d) ≤ topExpo (Fin (d + 1)) p := by
    intro t; rw [topExpo_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub : topExpo (Fin (d + 1)) p - Finsupp.single (0 : Fin (d + 1)) (p - 1 - d) =
      Finsupp.equivFunOnFinite.symm fun j : Fin (d + 1) => if (j : ℕ) = 0 then d else p - 1 := by
    ext t
    rw [Finsupp.tsub_apply, topExpo_apply, Finsupp.single_apply]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    by_cases ht : (t : ℕ) = 0
    · rw [if_pos (Fin.ext ht).symm, if_pos ht]; omega
    · rw [if_neg (fun h => ht (by rw [← h]; rfl)), if_neg ht]; omega
  rw [if_pos hle, one_mul, hsub, ← basisForm_coeff_topExp hd'] at hpair
  -- the right side
  rw [← X_pow_eq_monomial, map_pow, aeval_X, Fin.val_zero, hPoly_coeff_zero, prod_X_pow_eq] at hpair
  have hcoe : ((-1 : MvPolynomial (Fin d) (ZMod p)) ^ (d + 1).choose 2) = C ((-1) ^ (d + 1).choose 2) := by simp
  rw [hcoe, mul_assoc, coeff_C_mul] at hpair
  have hle2 : (∑ i : Fin d, Finsupp.single i (p - 1 - d)) ≤
      Finsupp.equivFunOnFinite.symm fun i : Fin d => p - 1 - topIndex d i := by
    intro t
    rw [sum_single_const]
    simp only [Finsupp.coe_equivFunOnFinite_symm, topIndex]
    omega
  have hsub2 : (Finsupp.equivFunOnFinite.symm fun i : Fin d => p - 1 - topIndex d i) -
      ∑ i : Fin d, Finsupp.single i (p - 1 - d) = Finsupp.equivFunOnFinite.symm fun t : Fin d => d - 1 - t := by
    ext t
    rw [Finsupp.tsub_apply, sum_single_const]
    simp only [Finsupp.coe_equivFunOnFinite_symm, topIndex]
    omega
  rw [coeff_mul_monomial', if_pos hle2, mul_one, hsub2, coeff_vdm_X_rev] at hpair
  -- solve
  have hf : ((d ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  rw [TopCoeffStatement, eq_mul_inv_iff_mul_eq₀ hf, mul_comm, hpair, ← pow_add, choose_succ_two,
    show d.choose 2 + d + d.choose 2 = d + 2 * d.choose 2 by ring, pow_add, pow_mul]
  simp

end TopCoeff

/-! ## The forms `𝒫_l(A)` lie in the lowering kernel -/

section Membership

variable {d : ℕ}

/-- All coefficients of a polynomial over `MvPolynomial σ R` are homogeneous of degree `k`. -/
def CoeffHom {σ R : Type*} [CommSemiring R] (k : ℕ) (f : Polynomial (MvPolynomial σ R)) : Prop :=
  ∀ n, (f.coeff n).IsHomogeneous k

lemma CoeffHom.mul {σ R : Type*} [CommSemiring R] {a b : ℕ} {f g : Polynomial (MvPolynomial σ R)}
    (hf : CoeffHom a f) (hg : CoeffHom b g) : CoeffHom (a + b) (f * g) := fun n => by
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ => (hf x.1).mul (hg x.2)

lemma CoeffHom.pow {σ R : Type*} [CommSemiring R] {a : ℕ} {f : Polynomial (MvPolynomial σ R)}
    (hf : CoeffHom a f) (n : ℕ) : CoeffHom (a * n) (f ^ n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hf

lemma CoeffHom.derivative {σ R : Type*} [CommSemiring R] {a : ℕ} {f : Polynomial (MvPolynomial σ R)}
    (hf : CoeffHom a f) : CoeffHom a (Polynomial.derivative f) := fun n => by
  rw [Polynomial.coeff_derivative]
  have := (hf (n + 1)).mul (isHomogeneous_C σ (((n : R) + 1)))
  have hc : (C ((n : R) + 1) : MvPolynomial σ R) = (n : MvPolynomial σ R) + 1 := by simp
  rwa [add_zero, hc] at this

lemma coeffHom_momentSeries : CoeffHom 1 (momentSeries p) := fun n => by
  classical
  rw [momentSeries, Polynomial.finset_sum_coeff]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

lemma isHomogeneous_Pprod_momentSeries (l : Fin d → ℕ) :
    (Pprod p l (momentSeries p)).IsHomogeneous (d * p) := by
  have hp1 := hp.out.one_lt
  have hN : CoeffHom p ((momentSeries p) ^ (p - 1) * Polynomial.derivative (momentSeries p)) := by
    have := (coeffHom_momentSeries.pow (p - 1)).mul (coeffHom_momentSeries (p := p)).derivative
    rwa [one_mul, Nat.sub_add_cancel hp1.le] at this
  have hP : ∀ n, (P p n (momentSeries p)).IsHomogeneous p := fun n => by
    rw [P, MvPolynomial.algebraMap_eq, ← map_neg]
    have := (isHomogeneous_C (Fin p) (-((n : ZMod p)⁻¹))).mul (hN (n - 1))
    rwa [zero_add] at this
  have := IsHomogeneous.prod (univ : Finset (Fin d)) (fun i => P p (((i : ℕ) + 1) * p - l i) (momentSeries p))
    (fun _ => p) fun i _ => hP _
  rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this

lemma lowering_augIdeal (k : ℕ) :
    ∀ x ∈ augIdeal (Fin p) p, descend (lowering p k) x ∈ augIdeal (Fin p) p := by
  refine derivation_mem_span _ _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  rw [descend_mkT, lowering_X]
  split_ifs
  · exact Ideal.subset_span ⟨_, rfl⟩
  · rw [map_zero]; exact Ideal.zero_mem _

lemma lowering_momentSeriesT (k : ℕ) (n : ℕ) (hn : n < p) :
    descend (lowering p k) ((momentSeriesT p).coeff n) = (Polynomial.X ^ k * momentSeriesT p).coeff n := by
  rw [momentSeriesT_coeff, dif_pos hn, descend_mkT, lowering_X, Polynomial.coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [dif_pos (show k ≤ ((⟨n, hn⟩ : Fin p) : ℕ) from h), if_pos h, momentSeriesT_coeff, dif_pos (by omega)]
  · rw [dif_neg (show ¬ k ≤ ((⟨n, hn⟩ : Fin p) : ℕ) from h), if_neg h, map_zero]

/-- The forms `𝒫_l(A)`, `1 ≤ l_i ≤ b`, lie in `𝒦_d` (first step of the proof of Theorem 3.6). -/
theorem basisForm_mem_kernelSpace (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    basisForm p l ∈ kernelSpace p d := by
  rw [mem_kernelSpace_iff]
  refine ⟨isHomogeneous_trunc (isHomogeneous_Pprod_momentSeries l), isReduced_trunc _, fun k _ _ => ?_⟩
  rw [← mem_truncIdeal_iff, ← Ideal.Quotient.eq_zero_iff_mem]
  change mkT (Fin p) p _ = 0
  rw [← descend_mkT, mkT_basisForm]
  exact nilpotentE p hp.out _ _ _ momentSeriesT_nilp (descend (lowering p k)) k (lowering_augIdeal k)
    (lowering_momentSeriesT k) d l hl

end Membership

end AlonTarsiFourP
