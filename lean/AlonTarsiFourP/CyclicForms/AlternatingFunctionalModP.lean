/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.AlternatingFunctional

/-!
# `𝓘` modulo `p` (Prop. 3.11, Step 1)

* `Iop_top_modp`: `𝓘(x_0^b ⋯ x_d^b) ≡ 1 (mod p)`: the target exponent is the leading exponent of
  `Δ(t) ∏_j e_j(t)^b` in the lexicographic order with `t_d` largest; via the reversal of the variables this is the
  leading term `supDegree_T` of `CyclicForms/InterpolationLeading.lean`.
* `Iop_modp`: modulo `p`, `𝓘` is the extraction of `x_0^b ⋯ x_d^b` on homogeneous polynomials of degree `(d+1)b`
  (it vanishes on multiples of `x_j^p ≡ Ψ_j`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AddMonoidAlgebra
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

lemma map_AltA (P : MvPolynomial (Fin (d + 1)) ℤ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (AltA d P) = AltA d (MvPolynomial.map (Int.castRingHom (ZMod p)) P) := by
  have hv : MvPolynomial.map (Int.castRingHom (ZMod p)) (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ))) =
      vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) := by
    simp only [vdm, map_prod, map_sub, map_X]
  have he : (MvPolynomial.map (Int.castRingHom (ZMod p))).comp
      (aeval (fun r : Fin (d + 1) => esymm (Fin d) ℤ (r : ℕ))).toRingHom =
      (aeval (fun r : Fin (d + 1) => esymm (Fin d) (ZMod p) (r : ℕ))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom (ZMod p))) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun r => ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_X, esymm, map_sum,
      map_prod]
  rw [AltA, AltA, map_mul, hv]
  congr 1
  exact congrArg (fun f => f P) he

lemma Iop_cast (P : MvPolynomial (Fin (d + 1)) ℤ) :
    ((Iop p d P : ℤ) : ZMod p) = (AltA d (MvPolynomial.map (Int.castRingHom (ZMod p)) P)).coeff (tgtI p d) := by
  rw [Iop, ← map_AltA, MvPolynomial.coeff_map]; rfl

lemma accumulate_const (b : ℕ) (j : Fin d) : Fin.accumulate d d (fun _ => b) j = (d - j.val) * b := by
  simp only [Fin.accumulate_apply, sum_const, smul_eq_mul]
  congr 1
  rw [show (univ.filter fun i : Fin d => j.val ≤ i.val) = Ici j by
    ext i; rw [mem_filter, mem_Ici, Fin.le_def]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩, Fin.card_Ici]

lemma coeff_intCast_mul_R {σ R : Type*} [CommRing R] (c : ℤ) (G : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    ((c : MvPolynomial σ R) * G).coeff μ = (c : R) * G.coeff μ := by
  rw [show (c : MvPolynomial σ R) = C (c : R) by simp, coeff_C_mul]

lemma even_sum_mul_pm1 (hp2 : p ≠ 2) (f : Fin (d + 1) → ℕ) : Even (∑ r : Fin (d + 1), f r * (p - 1)) := by
  have he : Even (p - 1) := hp.out.even_sub_one hp2
  exact Finset.even_sum _ fun r _ => he.mul_left _

lemma AltA_top_eq_Tpoly (hp2 : p ≠ 2) :
    AltA d (monomial (topExpo (Fin (d + 1)) p) (1 : ZMod p)) = Tpoly (p := p) (topExpo (Fin (d + 1)) p) := by
  rw [AltA, Tpoly]
  congr 1
  have hε : ((-1 : ZMod p) ^ (∑ r : Fin (d + 1), (d + (d - r)) * topExpo (Fin (d + 1)) p r)) = 1 := by
    simp only [topExpo_apply]; exact (even_sum_mul_pm1 hp2 _).neg_one_pow
  rw [aeval_hPoly_monomial, hε, C_1, one_mul, esymmAlgHomMonomial_eq, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_succ]
  simp only [topExpo_apply, Fin.val_zero, esymm_zero, one_pow, one_mul, Fin.val_succ, tOf,
    Finsupp.coe_equivFunOnFinite_symm]

lemma mapDomain_rev_tgtI : Finsupp.mapDomain Fin.revPerm (tgtI p d) = muExp (topExpo (Fin (d + 1)) p) := by
  ext j
  have : j = Fin.revPerm (Fin.revPerm j) := by simp
  rw [this, Finsupp.mapDomain_apply_of_injective Fin.revPerm.injective]
  simp only [Fin.revPerm_apply, Fin.rev_rev, tgtI_apply, muExp, Finsupp.add_apply, deltaExp_apply,
    Finsupp.coe_equivFunOnFinite_symm, Fin.val_rev]
  have htOf : (fun i => tOf (topExpo (Fin (d + 1)) p) i) = fun _ => p - 1 := by
    funext i; simp [tOf]
  rw [show (⇑(tOf (topExpo (Fin (d + 1)) p)) : Fin d → ℕ) = fun _ => p - 1 from htOf, accumulate_const]
  have hj' := j.isLt
  have hp1 := hp.out.two_le
  set e := d - j.val with he
  have h1 : d - (j.val + 1) + 1 = e := by omega
  have h2 : d - 1 - j.val = e - 1 := by omega
  rw [h1, h2, Nat.mul_sub, mul_one]
  have h3 : e ≤ e * p := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1 ≤ e := by omega
  omega

/-- **`𝓘(x_0^b ⋯ x_d^b) ≡ 1 (mod p)`.** -/
theorem Iop_top_modp (hp2 : p ≠ 2) :
    ((Iop p d (monomial (topExpo (Fin (d + 1)) p) 1) : ℤ) : ZMod p) = 1 := by
  classical
  rw [Iop_cast, map_monomial, map_one, AltA_top_eq_Tpoly hp2]
  set T := Tpoly (p := p) (topExpo (Fin (d + 1)) p) with hT
  -- the leading coefficient
  have hε : ((-1 : ZMod p) ^ (∑ r : Fin (d + 1), (d + (d - r)) * topExpo (Fin (d + 1)) p r)) = 1 := by
    simp only [topExpo_apply]; exact (even_sum_mul_pm1 hp2 _).neg_one_pow
  have hlc : T.leadingCoeff toLex = (-1) ^ d.choose 2 := by
    rw [hT, Tpoly_eq, leadingCoeff_mul toLex.injective toLex_add, leadingCoeff_vdm, leadingCoeff_CM, hε, mul_one]
  rw [leadingCoeff, supDegree_T, Function.leftInverse_invFun toLex.injective] at hlc
  -- the reversal of the variables
  have hren : rename Fin.revPerm T = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤˣ) : ℤ) • T := by
    rw [hT, ← AltA_top_eq_Tpoly hp2, rename_AltA]
    rw [zsmul_eq_mul]
  have h1 := coeff_rename_mapDomain Fin.revPerm Fin.revPerm.injective T (tgtI p d)
  rw [hren, mapDomain_rev_tgtI, MvPolynomial.coeff_smul, hlc, sign_revPerm] at h1
  rw [← h1, zsmul_eq_mul]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Modulo `p`, `𝓘` extracts `x_0^b ⋯ x_d^b`** in degree `(d+1)b`. -/
theorem Iop_modp (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hd : d < p) {P : MvPolynomial (Fin (d + 1)) ℤ}
    (hP : P.IsHomogeneous ((d + 1) * (p - 1))) :
    ((Iop p d P : ℤ) : ZMod p) = (P.coeff (topExpo (Fin (d + 1)) p) : ZMod p) := by
  classical
  have hmono : ∀ a : Fin (d + 1) →₀ ℕ, ∑ r, a r = (d + 1) * (p - 1) →
      ((Iop p d (monomial a 1) : ℤ) : ZMod p) = if a = topExpo (Fin (d + 1)) p then 1 else 0 := by
    intro a ha
    split_ifs with h
    · rw [h]; exact Iop_top_modp hp2
    · -- some exponent is at least `p`
      obtain ⟨j, hj⟩ : ∃ j, p ≤ a j := by
        by_contra hc
        push Not at hc
        apply h
        ext r
        have hle : ∀ r, a r ≤ p - 1 := fun r => Nat.lt_succ_iff.1 (by have := hc r; omega)
        by_contra hr
        have hlt : a r < p - 1 := lt_of_le_of_ne (hle r) (by simpa using hr)
        have : ∑ r', a r' < ∑ _r' : Fin (d + 1), (p - 1) :=
          sum_lt_sum (fun r' _ => hle r') ⟨r, mem_univ _, hlt⟩
        simp at this; omega
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + Finsupp.single j p :=
        ⟨a - Finsupp.single j p, by
          ext k; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
          split_ifs with hk
          · subst hk; omega
          · omega⟩
      have hsj : ∑ r, (Finsupp.single j p : Fin (d + 1) →₀ ℕ) r = p := by
        rw [Fintype.sum_eq_single j (fun k hk => Finsupp.single_eq_of_ne hk), Finsupp.single_eq_same]
      have hdeg' : ∑ r, a' r = (d + 1) * (p - 1) - p := by
        have : ∑ r, (a' + Finsupp.single j p) r = ∑ r, a' r + p := by
          simp only [Finsupp.add_apply, sum_add_distrib, hsj]
        omega
      -- `x_j^p = Ψ_j - p W`
      set D := Psi p d j - X j ^ p with hD
      have hDp : ∀ β ∈ D.support, (p : ℤ) ∣ D.coeff β := by
        intro β _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := congrArg (fun F => F.coeff β) (show MvPolynomial.map (Int.castRingHom (ZMod p)) D = 0 by
          rw [hD, map_sub, Psi_modp hd j, dif_pos j.isLt, map_pow, map_X]
          simp)
        simpa [MvPolynomial.coeff_map] using this
      have hW := C_mul_divPoly hDp
      set W := divPoly D (p : ℤ)
      have hm : monomial (a' + Finsupp.single j p) (1 : ℤ) =
          Psi p d j * monomial a' 1 + C (-(p : ℤ)) * (W * monomial a' 1) := by
        rw [show monomial (a' + Finsupp.single j p) (1 : ℤ) = X j ^ p * monomial a' 1 by
          rw [X_pow_eq_monomial, monomial_mul, add_comm (Finsupp.single j p) a', one_mul]]
        rw [show (X j : MvPolynomial (Fin (d + 1)) ℤ) ^ p = Psi p d j - C (p : ℤ) * W by rw [hW, hD]; ring]
        simp only [map_neg]; ring
      have hhom : (monomial a' (1 : ℤ)).IsHomogeneous ((d + 1) * (p - 1) - p) := by
        rw [← hdeg']
        refine isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_sum]
      have hPsi : Iop p d (Psi p d j * monomial a' 1) = 0 := by
        by_cases hj0 : j.val = 0
        · rw [show (j : ℕ) = 0 from hj0]
          exact Iop_Psi_zero_mul hp2 hd1 hd hhom
        · exact Iop_Psi_mul hp2 hd (by omega) _
      rw [hm, Iop_add, hPsi, Iop_C_mul]
      push_cast
      simp
  -- the sum over the monomials
  conv_lhs => rw [P.as_sum]
  have : ∀ a ∈ P.support, monomial a (P.coeff a) = C (P.coeff a) * monomial a 1 := fun a _ => by
    rw [C_mul_monomial, mul_one]
  rw [sum_congr rfl this, Iop_sum]
  push_cast
  simp only [Iop_C_mul]
  push_cast
  have hdegs : ∀ a ∈ P.support, ∑ r, a r = (d + 1) * (p - 1) := by
    intro a ha
    have := hP (MvPolynomial.mem_support_iff.1 ha)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [sum_congr rfl fun a ha => by rw [hmono a (hdegs a ha)]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h]; simp

end AlonTarsiFourP
