/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Statements

/-!
# Truncation and the operators `D_k`, `R`, `T` (Lemma 3.15)

Tools for derivations of the truncated ring, and **Lemma 3.15** (`stable`): `R` and `T` map `𝒦_d` into itself.

* `trunc_derivation_trunc`: for every derivation `δ` of `𝔽_p[Y]`, `trunc (δ (trunc F)) = trunc (δ F)`, because
  `δ(Y_i^p G) = Y_i^p δ(G)` in characteristic `p`; so derivations act on the truncated ring.
* `lowering_zero_of_isHomogeneous`: `D_0` is the Euler operator, so `D_0 F = 0` for a form of degree `dp`.
* `lowering_raising_comm`: `D_k R - R D_k = k D_(k-1)` for `k ≥ 1`.
* `lowering_opT_comm`: `D_k T - T D_k = -1_(k=1) D_b` for `k ≥ 1` (using Wilson's theorem `b! = -1`).
* `isHomogeneous_derivation`: a derivation mapping each variable to a linear form preserves homogeneity.

The paper derives the commutators from the action on the moment series; here they are checked on the variables.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ}

/-! ## Truncation and derivations -/

section TruncDerivation

variable {σ : Type*}

open Classical in
lemma trunc_monomial (m : σ →₀ ℕ) (c : ZMod p) :
    trunc p (monomial m c) = if IsReducedExp p m then monomial m c else 0 := by
  ext m'
  rw [coeff_trunc]
  by_cases h2 : IsReducedExp p m
  · rw [if_pos h2, coeff_monomial]
    by_cases h3 : m = m'
    · subst h3; simp [h2]
    · simp [h3]
  · rw [if_neg h2, coeff_monomial]
    by_cases h3 : m = m'
    · subst h3; simp [h2]
    · simp [h3]

lemma trunc_X_pow_mul (i : σ) (G : MvPolynomial σ (ZMod p)) : trunc p (X i ^ p * G) = 0 := by
  classical
  ext m
  rw [coeff_trunc]
  split_ifs with h
  · rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    · simp
    intro hle
    have h1 := hle i
    have h2 := h i
    simp at h1
    omega
  · simp

lemma trunc_mul_X_pow (i : σ) (G : MvPolynomial σ (ZMod p)) : trunc p (G * X i ^ p) = 0 := by
  rw [mul_comm]; exact trunc_X_pow_mul i G

variable [hp : Fact p.Prime]

/-- A derivation kills the truncation of a non-reduced monomial. -/
lemma trunc_derivation_monomial (δ : Derivation (ZMod p) (MvPolynomial σ (ZMod p)) (MvPolynomial σ (ZMod p)))
    (m : σ →₀ ℕ) (hm : ¬ IsReducedExp p m) (c : ZMod p) : trunc p (δ (monomial m c)) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p ≤ m i := by
    by_contra h; push Not at h; exact hm h
  have hsplit : monomial m c = X i ^ p * monomial (m - Finsupp.single i p) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)]
  have hXp : δ (X i ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [hsplit, Derivation.leibniz, hXp, smul_zero, add_zero, smul_eq_mul]
  exact trunc_X_pow_mul i _

/-- Derivations act on the truncated ring: `trunc (δ (trunc F)) = trunc (δ F)`. -/
lemma trunc_derivation_trunc (δ : Derivation (ZMod p) (MvPolynomial σ (ZMod p)) (MvPolynomial σ (ZMod p)))
    (F : MvPolynomial σ (ZMod p)) : trunc p (δ (trunc p F)) = trunc p (δ F) := by
  classical
  have hF : trunc p F = ∑ m ∈ F.support, if IsReducedExp p m then monomial m (F.coeff m) else 0 := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [trunc_monomial]
  conv_rhs => rw [F.as_sum]
  rw [hF, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero, trunc_derivation_monomial δ m h]

/-- `trunc (F * trunc G) = trunc (F * G)`. -/
lemma trunc_mul_trunc (F G : MvPolynomial σ (ZMod p)) : trunc p (F * trunc p G) = trunc p (F * G) := by
  classical
  have hG : G - trunc p G = ∑ m ∈ G.support, if IsReducedExp p m then 0 else monomial m (G.coeff m) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [trunc_monomial]
    split_ifs <;> simp
  have : trunc p (F * (G - trunc p G)) = 0 := by
    rw [hG, mul_sum, map_sum]
    refine sum_eq_zero fun m _ => ?_
    split_ifs with h
    · rw [mul_zero, map_zero]
    · obtain ⟨i, hi⟩ : ∃ i, p ≤ m i := by
        by_contra h'; push Not at h'; exact h h'
      rw [show monomial m (G.coeff m) = X i ^ p * monomial (m - Finsupp.single i p) (G.coeff m) by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)], mul_left_comm]
      exact trunc_X_pow_mul i _
  rw [mul_sub, map_sub, sub_eq_zero] at this
  exact this.symm

lemma trunc_trunc_mul (F G : MvPolynomial σ (ZMod p)) : trunc p (trunc p F * G) = trunc p (F * G) := by
  rw [mul_comm, trunc_mul_trunc, mul_comm]

lemma trunc_trunc (F : MvPolynomial σ (ZMod p)) : trunc p (trunc p F) = trunc p F := by
  classical
  ext m; rw [coeff_trunc, coeff_trunc]; split_ifs <;> simp

lemma isReduced_trunc (F : MvPolynomial σ (ZMod p)) : IsReduced p (trunc p F) := by
  classical
  intro m hm
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_trunc, if_neg h] at hm
  exact hm rfl

lemma trunc_eq_self_of_isReduced {F : MvPolynomial σ (ZMod p)} (hF : IsReduced p F) : trunc p F = F := by
  classical
  ext m; rw [coeff_trunc]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hF m (MvPolynomial.mem_support_iff.2 (Ne.symm hne)))

lemma isHomogeneous_trunc {F : MvPolynomial σ (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    (trunc p F).IsHomogeneous n := by
  classical
  intro m hm
  rw [coeff_trunc] at hm
  split_ifs at hm
  · exact hF hm
  · exact absurd rfl hm

end TruncDerivation

/-! ## Homogeneity -/

section Homogeneity

variable {σ : Type*} [DecidableEq σ]

/-- A derivation mapping every variable to a linear form preserves homogeneity. -/
lemma isHomogeneous_derivation (δ : Derivation (ZMod p) (MvPolynomial σ (ZMod p)) (MvPolynomial σ (ZMod p)))
    (hδ : ∀ i, (δ (X i)).IsHomogeneous 1) {F : MvPolynomial σ (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    (δ F).IsHomogeneous n := by
  have hδ' : δ = mkDerivation (ZMod p) fun i => δ (X i) := derivation_ext fun i => by rw [mkDerivation_X]
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine IsHomogeneous.sum _ _ n fun m hm => ?_
  have hmdeg : m.degree = n := by
    have := hF (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [hδ', mkDerivation_monomial, Finsupp.sum, smul_sum]
  refine IsHomogeneous.sum _ _ n fun i hi => ?_
  rw [smul_eq_C_mul, smul_eq_mul]
  have hi1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have h1 : (monomial (m - Finsupp.single i 1) ((m i : ℕ) : ZMod p)).IsHomogeneous (n - 1) := by
    apply isHomogeneous_monomial
    rw [← hmdeg]
    have : m = (m - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi1)).symm
    conv_rhs => rw [this]
    rw [map_add, Finsupp.degree_single]; omega
  have h2 := (isHomogeneous_C σ (F.coeff m)).mul (h1.mul (hδ i))
  have hn : 1 ≤ n := by
    rw [← hmdeg, Finsupp.degree_apply]
    exact le_trans hi1 (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  convert h2 using 1
  omega

end Homogeneity

/-! ## The operators on the variables -/

section Values

variable (p)

lemma lowering_X (k : ℕ) (i : Fin p) :
    lowering p k (X i) = if h : k ≤ (i : ℕ) then X ⟨(i : ℕ) - k, by omega⟩ else 0 :=
  mkDerivation_X _ _ _

lemma raising_X (i : Fin p) :
    raising p (X i) = if h : (i : ℕ) + 1 < p then C (((i : ℕ) + 1 : ℕ) : ZMod p) * X ⟨(i : ℕ) + 1, h⟩ else 0 :=
  mkDerivation_X _ _ _

lemma opT_X (i : Fin p) :
    opT p (X i) = if h : (i : ℕ) + 1 = p ∧ 1 < p then C (((p - 1)! : ZMod p)⁻¹) * X ⟨1, h.2⟩ else 0 :=
  mkDerivation_X _ _ _

lemma isHomogeneous_lowering_X (k : ℕ) (i : Fin p) : (lowering p k (X i)).IsHomogeneous 1 := by
  rw [lowering_X]; split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

lemma isHomogeneous_C_mul_X (c : ZMod p) (j : Fin p) :
    (C c * X j : MvPolynomial (Fin p) (ZMod p)).IsHomogeneous 1 := by
  have := (isHomogeneous_C (Fin p) c).mul (isHomogeneous_X (ZMod p) j)
  rwa [zero_add] at this

lemma isHomogeneous_raising_X (i : Fin p) : (raising p (X i)).IsHomogeneous 1 := by
  rw [raising_X]; split_ifs
  · exact isHomogeneous_C_mul_X p _ _
  · exact isHomogeneous_zero _ _ _

lemma isHomogeneous_opT_X (i : Fin p) : (opT p (X i)).IsHomogeneous 1 := by
  rw [opT_X]; split_ifs
  · exact isHomogeneous_C_mul_X p _ _
  · exact isHomogeneous_zero _ _ _

/-- `D_0` is the Euler operator. -/
lemma lowering_zero_monomial (m : Fin p →₀ ℕ) (c : ZMod p) :
    lowering p 0 (monomial m c) = ((m.degree : ℕ) : ZMod p) • monomial m c := by
  have h0 : lowering p 0 = mkDerivation (ZMod p) fun i : Fin p => X i :=
    derivation_ext fun i => by rw [lowering_X, mkDerivation_X, dif_pos (Nat.zero_le _)]; rfl
  rw [h0, mkDerivation_monomial, Finsupp.sum]
  have hterm : ∀ i ∈ m.support, monomial (m - Finsupp.single i 1) ((m i : ℕ) : ZMod p) • (X i : MvPolynomial _ _) =
      monomial m ((m i : ℕ) : ZMod p) := fun i hi => by
    have hi1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    rw [smul_eq_mul, X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi1)]
  rw [sum_congr rfl hterm, ← map_sum, smul_monomial, smul_monomial, Finsupp.degree_apply, smul_eq_mul,
    smul_eq_mul, Nat.cast_sum, mul_comm]

variable {p}

lemma lowering_zero_of_isHomogeneous {F : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (hF : F.IsHomogeneous n) :
    lowering p 0 F = (n : ZMod p) • F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [lowering_zero_monomial]
  congr 2
  have := hF (Finsupp.mem_support_iff.1 hm)
  rwa [Finsupp.degree_eq_weight_one]

end Values

/-! ## Commutators -/

section Commutators

variable [hp : Fact p.Prime]

lemma fin_ext_val {a b : Fin p} (h : (a : ℕ) = b) : a = b := Fin.ext h

lemma der_C_mul (D : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)))
    (a : ZMod p) (f : MvPolynomial (Fin p) (ZMod p)) : D (C a * f) = C a * D f := by
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]

/-- `D_k R - R D_k = k D_(k-1)` on the variables, for `k ≥ 1`. -/
lemma lowering_raising_comm_X (k : ℕ) (hk : 1 ≤ k) (i : Fin p) :
    lowering p k (raising p (X i)) - raising p (lowering p k (X i)) = (k : ZMod p) • lowering p (k - 1) (X i) := by
  obtain ⟨a, ha⟩ := i
  have eL : ∀ (n j : ℕ) (hj : j < p), lowering p n (X ⟨j, hj⟩) =
      if h : n ≤ j then X ⟨j - n, by omega⟩ else 0 := fun n j hj => lowering_X p n ⟨j, hj⟩
  have eR : ∀ (j : ℕ) (hj : j < p), raising p (X ⟨j, hj⟩) =
      if h : j + 1 < p then C ((j + 1 : ℕ) : ZMod p) * X ⟨j + 1, h⟩ else 0 := fun j hj => raising_X p ⟨j, hj⟩
  by_cases h1 : a + 1 < p
  · rw [eR a ha, dif_pos h1, der_C_mul, eL k (a + 1) h1, eL (k - 1) a ha, eL k a ha]
    by_cases h2 : k ≤ a
    · rw [dif_pos (by omega : k ≤ a + 1), dif_pos h2, dif_pos (by omega : k - 1 ≤ a),
        eR (a - k) (by omega), dif_pos (by omega : a - k + 1 < p)]
      rw [show (⟨a + 1 - k, by omega⟩ : Fin p) = ⟨a - k + 1, by omega⟩ from fin_ext_val (by simp; omega),
        show (⟨a - (k - 1), by omega⟩ : Fin p) = ⟨a - k + 1, by omega⟩ from fin_ext_val (by simp; omega),
        smul_eq_C_mul, ← sub_mul, ← map_sub]
      congr 2
      have : (a + 1 : ℕ) = (a - k + 1) + k := by omega
      rw [this]; push_cast; ring
    · rw [dif_neg h2, map_zero, sub_zero]
      by_cases h3 : k = a + 1
      · subst h3
        rw [dif_pos le_rfl, dif_pos (by omega : a + 1 - 1 ≤ a), smul_eq_C_mul]
        congr 2
        exact fin_ext_val (by simp)
      · rw [dif_neg (by omega), dif_neg (by omega), smul_zero, mul_zero]
  · have hab : a + 1 = p := by omega
    rw [eR a ha, dif_neg h1, map_zero, zero_sub, eL k a ha, eL (k - 1) a ha]
    by_cases h2 : k ≤ a
    · rw [dif_pos h2, dif_pos (by omega : k - 1 ≤ a), eR (a - k) (by omega), dif_pos (by omega : a - k + 1 < p),
        show (⟨a - (k - 1), by omega⟩ : Fin p) = ⟨a - k + 1, by omega⟩ from fin_ext_val (by simp; omega),
        smul_eq_C_mul, ← neg_mul, ← map_neg]
      congr 2
      have h4 : ((a - k + 1 : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
        rw [← Nat.cast_add, show a - k + 1 + k = p by omega, ZMod.natCast_self]
      linear_combination (-1 : ZMod p) * h4
    · rw [dif_neg h2, map_zero, neg_zero]
      by_cases h3 : k - 1 ≤ a
      · have hkp : k = p := by omega
        subst hkp
        rw [dif_pos h3, ZMod.natCast_self, zero_smul]
      · rw [dif_neg h3, smul_zero]

/-- `D_k R - R D_k = k D_(k-1)` for `k ≥ 1`. -/
lemma lowering_raising_comm (k : ℕ) (hk : 1 ≤ k) (F : MvPolynomial (Fin p) (ZMod p)) :
    lowering p k (raising p F) = raising p (lowering p k F) + (k : ZMod p) • lowering p (k - 1) F := by
  have h : ⁅lowering p k, raising p⁆ = (k : ZMod p) • lowering p (k - 1) :=
    derivation_ext fun i => by rw [Derivation.commutator_apply, lowering_raising_comm_X k hk]; rfl
  have := congrArg (fun δ : Derivation (ZMod p) _ _ => δ F) h
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
  rw [← this]; ring

lemma wilson_inv : (((p - 1)! : ℕ) : ZMod p)⁻¹ = -1 := by
  rw [ZMod.wilsons_lemma, inv_neg, inv_one]

/-- `D_k T - T D_k = -1_(k=1) D_b` on the variables, for `k ≥ 1`. -/
lemma lowering_opT_comm_X (k : ℕ) (hk : 1 ≤ k) (i : Fin p) :
    lowering p k (opT p (X i)) - opT p (lowering p k (X i)) =
      -((if k = 1 then 1 else 0 : ZMod p) • lowering p (p - 1) (X i)) := by
  obtain ⟨a, ha⟩ := i
  have hp1 := hp.out.one_lt
  have eL : ∀ (n j : ℕ) (hj : j < p), lowering p n (X ⟨j, hj⟩) =
      if h : n ≤ j then X ⟨j - n, by omega⟩ else 0 := fun n j hj => lowering_X p n ⟨j, hj⟩
  have eT : ∀ (j : ℕ) (hj : j < p), opT p (X ⟨j, hj⟩) =
      if h : j + 1 = p ∧ 1 < p then C (((p - 1)! : ZMod p)⁻¹) * X ⟨1, h.2⟩ else 0 := fun j hj => opT_X p ⟨j, hj⟩
  rw [eL k a ha, eL (p - 1) a ha, eT a ha]
  by_cases h1 : a + 1 = p
  · rw [dif_pos ⟨h1, hp1⟩, der_C_mul, eL k 1 hp1, dif_pos (by omega : p - 1 ≤ a)]
    have hsecond : opT p (if h : k ≤ a then X ⟨a - k, by omega⟩ else 0) = 0 := by
      split_ifs with h2
      · rw [eT (a - k) (by omega), dif_neg (by omega)]
      · rw [map_zero]
    rw [hsecond, sub_zero]
    by_cases h3 : k = 1
    · subst h3
      rw [dif_pos le_rfl, if_pos rfl, one_smul, wilson_inv, map_neg, map_one, neg_one_mul]
      congr 2
      exact fin_ext_val (by simp; omega)
    · rw [dif_neg (by omega), if_neg h3, zero_smul, neg_zero, mul_zero]
  · rw [dif_neg (fun h => h1 h.1), map_zero, zero_sub, dif_neg (by omega : ¬ p - 1 ≤ a), smul_zero, neg_zero]
    by_cases h2 : k ≤ a
    · rw [dif_pos h2, eT (a - k) (by omega), dif_neg (by omega), neg_zero]
    · rw [dif_neg h2, map_zero, neg_zero]

/-- `D_k T - T D_k = -1_(k=1) D_b` for `k ≥ 1`. -/
lemma lowering_opT_comm (k : ℕ) (hk : 1 ≤ k) (F : MvPolynomial (Fin p) (ZMod p)) :
    lowering p k (opT p F) = opT p (lowering p k F) - (if k = 1 then 1 else 0 : ZMod p) • lowering p (p - 1) F := by
  have h : ⁅lowering p k, opT p⁆ = -((if k = 1 then 1 else 0 : ZMod p) • lowering p (p - 1)) :=
    derivation_ext fun i => by rw [Derivation.commutator_apply, lowering_opT_comm_X k hk]; rfl
  have := congrArg (fun δ : Derivation (ZMod p) _ _ => δ F) h
  simp only [Derivation.commutator_apply, Derivation.neg_apply, Derivation.smul_apply] at this
  rw [sub_eq_iff_eq_add] at this
  rw [this]; ring

end Commutators

/-! ## Lemma 3.15 -/

section Stable

variable [hp : Fact p.Prime]

lemma mem_kernelSpace_iff {d : ℕ} {F : MvPolynomial (Fin p) (ZMod p)} :
    F ∈ kernelSpace p d ↔ F.IsHomogeneous (d * p) ∧ IsReduced p F ∧
      ∀ k, 1 ≤ k → k ≤ p - 1 → trunc p (lowering p k F) = 0 := by
  simp only [kernelSpace, Submodule.mem_inf, mem_homogeneousSubmodule, mem_restrictSupport_iff,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun m hm => h2 hm, fun k hk1 hk2 => h3 k ⟨hk1, hk2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun m hm => h2 m hm⟩, fun k hk => h3 k hk.1 hk.2⟩

/-- **Lemma 3.15.** For `1 ≤ d ≤ b` the derivations `R` and `T` map `𝒦_d` into itself. -/
theorem stable (d : ℕ) : StableStatement p d := by
  intro F hF
  obtain ⟨hhom, hred, hlow⟩ := mem_kernelSpace_iff.1 hF
  have hD0 : lowering p 0 F = 0 := by
    rw [lowering_zero_of_isHomogeneous hhom, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_smul]
  constructor
  · refine mem_kernelSpace_iff.2 ⟨isHomogeneous_trunc (isHomogeneous_derivation _ (isHomogeneous_raising_X p) hhom),
      isReduced_trunc _, fun k hk1 hk2 => ?_⟩
    rw [trunc_derivation_trunc, lowering_raising_comm k hk1, map_add, map_smul, ← trunc_derivation_trunc,
      hlow k hk1 hk2, map_zero, map_zero, zero_add]
    rcases Nat.lt_or_ge 1 k with h | h
    · rw [hlow (k - 1) (by omega) (by omega), smul_zero]
    · rw [show k - 1 = 0 by omega, hD0, map_zero, smul_zero]
  · refine mem_kernelSpace_iff.2 ⟨isHomogeneous_trunc (isHomogeneous_derivation _ (isHomogeneous_opT_X p) hhom),
      isReduced_trunc _, fun k hk1 hk2 => ?_⟩
    rw [trunc_derivation_trunc, lowering_opT_comm k hk1, map_sub, map_smul, ← trunc_derivation_trunc,
      hlow k hk1 hk2, map_zero, map_zero, zero_sub, hlow (p - 1) (by have := hp.out.two_le; omega) le_rfl,
      smul_zero, neg_zero]

end Stable

end AlonTarsiFourP
