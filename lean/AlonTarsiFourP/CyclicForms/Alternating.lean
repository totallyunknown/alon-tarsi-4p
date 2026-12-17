/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.AlternatingStepTwo
import AlonTarsiFourP.CyclicForms.Lowering

/-!
# Proposition 3.11 and Theorem 3.13

* `rho_H_eq`: for a homogeneous norm reduction `(x_0 + ⋯ + x_d)^(dp) = B_0 + ∑_j Ψ_j B_j^*`, the restriction of
  `H_dp` to the seeds on `{0, …, d}` is `B_0/p^q` modulo `p` (Prop. 3.10).
* `alternating` (**Prop. 3.11**): `AlternatingStatement p d` for `p` odd and `1 ≤ d < p`.
* `productFormula_unconditional` (**Thm. 3.13**): `ProductFormulaMomentStatement p d`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

/-- An integral lift of a polynomial over `𝔽_p`. -/
noncomputable def liftZ {σ : Type*} (F : MvPolynomial σ (ZMod p)) : MvPolynomial σ ℤ :=
  ∑ a ∈ F.support, monomial a ((F.coeff a).val : ℤ)

lemma coeff_liftZ {σ : Type*} (F : MvPolynomial σ (ZMod p)) (a : σ →₀ ℕ) :
    (liftZ F).coeff a = ((F.coeff a).val : ℤ) := by
  classical
  rw [liftZ, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, ZMod.val_zero, Nat.cast_zero]

lemma map_liftZ {σ : Type*} (F : MvPolynomial σ (ZMod p)) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (liftZ F) = F := by
  ext a
  rw [MvPolynomial.coeff_map, coeff_liftZ]
  simp

lemma isHomogeneous_liftZ {σ : Type*} {F : MvPolynomial σ (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    (liftZ F).IsHomogeneous n := by
  intro a ha
  apply hF
  rw [coeff_liftZ] at ha
  intro h
  apply ha
  rw [h, ZMod.val_zero, Nat.cast_zero]

lemma weight_one_eq_degree {σ : Type*} (y : σ →₀ ℕ) : (Finsupp.weight (1 : σ → ℕ)) y = y.degree := by
  rw [Finsupp.degree_eq_weight_one (R := ℕ)]; rfl

/-- The homogeneous component of `G F` for `G` homogeneous. -/
lemma homogeneousComponent_mul_of_isHomogeneous {σ R : Type*} [CommRing R] {G : MvPolynomial σ R} {n N : ℕ}
    (hG : G.IsHomogeneous n) (hN : n ≤ N) (F : MvPolynomial σ R) :
    homogeneousComponent N (G * F) = G * homogeneousComponent (N - n) F := by
  classical
  ext μ
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · refine sum_congr rfl fun x hx => ?_
    rw [coeff_homogeneousComponent]
    by_cases hGx : G.coeff x.1 = 0
    · rw [hGx, zero_mul, zero_mul]
    · have h1 := hG hGx
      rw [weight_one_eq_degree] at h1
      have h2 := HasAntidiagonal.mem_antidiagonal.1 hx
      have : x.2.degree = N - n := by
        have := congrArg Finsupp.degree h2
        rw [map_add] at this
        omega
      rw [if_pos this]
  · symm
    refine sum_eq_zero fun x hx => ?_
    rw [coeff_homogeneousComponent]
    by_cases hGx : G.coeff x.1 = 0
    · rw [hGx, zero_mul]
    · have h1 := hG hGx
      rw [weight_one_eq_degree] at h1
      have h2 := HasAntidiagonal.mem_antidiagonal.1 hx
      rw [if_neg, mul_zero]
      intro h
      apply hμ
      have := congrArg Finsupp.degree h2
      rw [map_add] at this
      omega

lemma isHomogeneous_Psi (hd : d < p) (j : ℕ) : (Psi p d j).IsHomogeneous p := by
  intro b hb
  rw [weight_one_eq_degree, Finsupp.degree_eq_sum]
  obtain ⟨σ, g, hc, -, rfl⟩ := exists_of_mem_support_Psi j (MvPolynomial.mem_support_iff.2 hb)
  rw [sum_weight_countG g (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

lemma coeff_rho_H (hdp : d < p) (s : ℕ) (μ : Fin (d + 1) →₀ ℕ) :
    (rho p d (H p s)).coeff μ = (H p s).coeff (toExp (mext (p := p) (fun k => μ k))) := by
  classical
  have hd : d + 1 ≤ p := hdp
  rw [coeff_rho hd]
  have hmap : Finsupp.mapDomain (Fin.castLE hd) μ = toExp (mext (p := p) (fun k => μ k)) := by
    ext t
    by_cases ht : t.val < d + 1
    · have : t = Fin.castLE hd ⟨t.val, ht⟩ := Fin.ext rfl
      rw [this, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hd), toExp_apply]
      simp only [mext, Fin.coe_castLE]
      rw [dif_pos ht]
    · rw [Finsupp.mapDomain_notin_range]
      · simp [mext, ht]
      · rintro ⟨u, hu⟩; apply ht; rw [← hu]; exact u.isLt
  rw [hmap, coeff_restrictMoments _ _ (fun t ht => by simp only [mext]; rw [dif_neg (by omega)])]
  rfl

lemma coeff_H_of_not_mem {s : ℕ} {m : Fin p → ℕ} (hm : m ∉ profiles p s) : (H p s).coeff (toExp m) = 0 := by
  classical
  rw [H, MvPolynomial.coeff_sum]
  refine sum_eq_zero fun μ hμ => ?_
  rw [divMonomial, coeff_C_mul, coeff_monomial, if_neg, mul_zero]
  intro h
  apply hm
  have : μ = m := funext fun j => by have := congrArg (fun f => f j) h; simpa using this
  rw [← this]; exact hμ

lemma prod_factorial_mext (hdp : d < p) (μ : Fin (d + 1) → ℕ) :
    ∏ j : Fin p, ((mext (p := p) μ j)! : ZMod p) = ∏ k, ((μ k)! : ZMod p) := by
  simp only [mext]
  rw [Fin.prod_univ_eq_prod_range (fun j => ((if h : j < d + 1 then μ ⟨j, h⟩ else 0)! : ZMod p)) p]
  rw [← prod_subset (range_subset_range.2 (show d + 1 ≤ p by omega))]
  · rw [← Fin.prod_univ_eq_prod_range (fun j => ((if h : j < d + 1 then μ ⟨j, h⟩ else 0)! : ZMod p)) (d + 1)]
    refine prod_congr rfl fun k _ => ?_
    rw [dif_pos k.isLt]
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [dif_neg (by omega)]; simp

/-- **Prop. 3.11.** -/
theorem alternating (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hdp : d < p) : AlternatingStatement p d := by
  classical
  intro phi hphi
  set s := d * p with hs
  set q := (d + 1).choose 2 with hq
  have hps : p ≤ s := by rw [hs]; nlinarith
  obtain ⟨B0, Bst, hid, hred⟩ := norm_reduction hp2 hdp ((∑ k, X k : MvPolynomial (Fin (d + 1)) ℤ) ^ s)
  set B0h := homogeneousComponent s B0 with hB0h
  set Bsth : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j => homogeneousComponent (s - p) (Bst j) with hBsth
  have hsumX : ((∑ k, X k : MvPolynomial (Fin (d + 1)) ℤ) ^ s).IsHomogeneous s := by
    have h1 : (∑ k, X k : MvPolynomial (Fin (d + 1)) ℤ).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_X ℤ k
    simpa using h1.pow s
  have hidh : (∑ k, X k : MvPolynomial (Fin (d + 1)) ℤ) ^ s = B0h + ∑ j : Fin (d + 1), Psi p d j * Bsth j := by
    have := congrArg (homogeneousComponent s) hid
    rw [homogeneousComponent_eq_self hsumX, map_add, map_sum] at this
    rw [this]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    exact homogeneousComponent_mul_of_isHomogeneous (isHomogeneous_Psi hdp j) hps _
  have hredh : IsRedP (p := p) B0h := by
    intro a ha
    rw [hB0h, support_homogeneousComponent, mem_filter] at ha
    exact hred a ha.1
  have hhomB0 : B0h.IsHomogeneous s := homogeneousComponent_isHomogeneous _ _
  have hnorm := normProp hp2 hd1 hdp hidh hredh
  have hexp : ∀ μ : Fin (d + 1) →₀ ℕ, toExp (fun k => μ k) = μ := fun μ => by ext; rfl
  have hdivB : ∀ μ ∈ B0h.support, (p : ℤ) ^ q ∣ B0h.coeff μ := by
    intro μ hμ
    have hsμ : ∑ k, μ k = s := by
      have := hhomB0 (MvPolynomial.mem_support_iff.1 hμ)
      rwa [weight_one_eq_degree, Finsupp.degree_eq_sum] at this
    have := (hnorm (fun k => μ k) (hredh μ hμ) hsμ).1
    rwa [hexp] at this
  have hB' := C_mul_divPoly hdivB
  set B0' := divPoly B0h ((p : ℤ) ^ q) with hB0'
  -- `rho(H) = B_0/p^q`
  have hrho : rho p d (H p s) = MvPolynomial.map (Int.castRingHom (ZMod p)) B0' := by
    ext μ
    rw [coeff_rho_H hdp, MvPolynomial.coeff_map, hB0', coeff_divPoly]
    by_cases hμ : (∀ k, μ k < p) ∧ ∑ k, μ k = s
    · have hprof : mext (p := p) (fun k => μ k) ∈ profiles p s := by
        rw [profiles, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j => mem_range.2 ?_, by rw [sum_mext hdp, hμ.2]⟩
        simp only [mext]; split_ifs
        · exact hμ.1 _
        · exact hp.out.pos
      rw [coeff_H_toExp hprof, (hnorm (fun k => μ k) hμ.1 hμ.2).2, prod_factorial_mext hdp, hexp]
      have hne : (∏ k, ((μ k)! : ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun k _ => factorial_ne_zero_zmod (hμ.1 k)
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rfl
    · have hzero : B0h.coeff μ = 0 := by
        by_contra h
        apply hμ
        refine ⟨hredh μ (MvPolynomial.mem_support_iff.2 h), ?_⟩
        have := hhomB0 h
        rwa [weight_one_eq_degree, Finsupp.degree_eq_sum] at this
      rw [hzero, Int.zero_ediv, map_zero]
      apply coeff_H_of_not_mem
      intro hprof
      apply hμ
      rw [profiles, mem_filter, Fintype.mem_piFinset] at hprof
      refine ⟨fun k => ?_, ?_⟩
      · have := mem_range.1 (hprof.1 ⟨k.val, by omega⟩)
        simpa [mext, Nat.lt_succ_iff.1 k.isLt] using this
      · rw [← hprof.2, sum_mext hdp]
  -- the left side as a coefficient of an integral polynomial
  set φZ := liftZ phi with hφZ
  have hφZh : φZ.IsHomogeneous (p - 1 - d) := isHomogeneous_liftZ hphi
  have hLHS : (phi * rho p d (H p s)).coeff (topExpo (Fin (d + 1)) p) =
      ((φZ * B0').coeff (topExpo (Fin (d + 1)) p) : ZMod p) := by
    rw [hrho, ← map_liftZ phi, ← map_mul, MvPolynomial.coeff_map]
    rfl
  have hdeg : (p - 1 - d) + s = (d + 1) * (p - 1) := by
    rw [hs]
    have : (d + 1) * (p - 1) = d * p + p - d - 1 := by rw [Nat.mul_sub, mul_one, add_mul, one_mul]; omega
    rw [this]; omega
  have hhomP : (φZ * B0').IsHomogeneous ((d + 1) * (p - 1)) := by
    rw [← hdeg]
    have hB0'h : B0'.IsHomogeneous s := by
      intro a ha
      apply hhomB0
      intro h
      apply ha
      rw [hB0', coeff_divPoly, h, Int.zero_ediv]
    exact hφZh.mul hB0'h
  rw [hLHS, ← Iop_modp hp2 hd1 hdp hhomP]
  -- `𝓘((∑ x)^s φ) = p^q 𝓘(B_0' φ)`
  have hIop : Iop p d ((∑ k, X k) ^ s * φZ) = (p : ℤ) ^ q * Iop p d (φZ * B0') := by
    rw [hidh, add_mul, Iop_add, sum_mul, Iop_sum]
    have hz : ∀ j : Fin (d + 1), Iop p d (Psi p d j * Bsth j * φZ) = 0 := by
      intro j
      rw [mul_assoc]
      by_cases hj : j.val = 0
      · rw [show (j : ℕ) = 0 from hj]
        apply Iop_Psi_zero_mul hp2 hd1 hdp
        have h1 : (Bsth j).IsHomogeneous (s - p) := homogeneousComponent_isHomogeneous _ _
        have h2 := h1.mul hφZh
        convert h2 using 1
        rw [hs]
        have : (d + 1) * (p - 1) = d * p + p - d - 1 := by rw [Nat.mul_sub, mul_one, add_mul, one_mul]; omega
        rw [this]; omega
      · exact Iop_Psi_mul hp2 hdp (by omega) _
    rw [sum_eq_zero fun j _ => hz j, add_zero, ← hB', mul_assoc, Iop_C_mul, mul_comm B0']
  obtain ⟨_, h2⟩ := step2 hd1 hdp hφZh
  rw [hIop, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), map_liftZ] at h2
  exact h2

/-- **Theorem 3.13** (moment form), unconditional for `p` odd and `1 ≤ d ≤ b`. -/
theorem productFormula_unconditional (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hd : d ≤ p - 1) :
    ProductFormulaMomentStatement p d :=
  productFormula_of_alternating hd1 hd (alternating hp2 hd1 (by have := hp.out.two_le; omega))

/-- **Corollary 3.14** for `H`, unconditional. -/
theorem raising_unconditional (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hd : d ≤ p - 1) : RaisingStatement p d :=
  raisingH hp2 hd (productFormula_unconditional hp2 hd1 hd)

end AlonTarsiFourP
