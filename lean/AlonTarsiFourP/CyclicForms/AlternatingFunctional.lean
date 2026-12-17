/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormReduction

/-!
# The functional `𝓘` (Prop. 3.11, Step 1)

`Iop p d P = [t_1^(p-1) t_2^(2p-1) ⋯ t_d^(dp-1)] Δ(t) P(e(t))` for integral `P(x_0, …, x_d)`, with
`e(t) = (1, e_1(t), …, e_d(t))`.

* `Iop_Psi_mul`: `𝓘` vanishes on the multiples of `Ψ_j`, `j ≥ 1` (at the smallest position lowered by `p` the
  exponent becomes negative or equal to the previous one, and `Δ(t) P(e(t))` is alternating).
* `Iop_Psi_zero_mul`: and on `Ψ_0 Q` for `Q` homogeneous of degree `(d+1)b - p` (degree in `t_d`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section LowR

variable {k : ℕ} {R : Type*} [CommRing R] [Nontrivial R]

/-- All exponents at most `N`. -/
def LowR (N : ℕ) (A : MvPolynomial (Fin k) R) : Prop := ∀ m ∈ A.support, ∀ i, m i ≤ N

lemma LowR.mul {N M : ℕ} {A B : MvPolynomial (Fin k) R} (hA : LowR N A) (hB : LowR M B) : LowR (N + M) (A * B) := by
  classical
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hm)
  rw [Finsupp.add_apply]
  exact Nat.add_le_add (hA a ha i) (hB b hb i)

lemma LowR.add {N : ℕ} {A B : MvPolynomial (Fin k) R} (hA : LowR N A) (hB : LowR N B) : LowR N (A + B) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hA m h
  · exact hB m h

lemma lowR_zero (N : ℕ) : LowR N (0 : MvPolynomial (Fin k) R) := fun m hm => by simp at hm

lemma lowR_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin k) R) (h : ∀ i ∈ s, LowR N (f i)) :
    LowR N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact lowR_zero N
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma lowR_C (c : R) : LowR 0 (C c : MvPolynomial (Fin k) R) := by
  classical
  intro m hm i
  rw [support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [mem_singleton.1 hm]; rfl

lemma LowR.pow {N : ℕ} {A : MvPolynomial (Fin k) R} (hA : LowR N A) (n : ℕ) : LowR (N * n) (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← C_1]; exact lowR_C 1
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hA

lemma LowR.mono {N N' : ℕ} {A : MvPolynomial (Fin k) R} (hA : LowR N A) (h : N ≤ N') : LowR N' A :=
  fun m hm i => (hA m hm i).trans h

lemma lowR_vdm : LowR (k - 1) (vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) R))) := by
  intro m hm i
  obtain ⟨σ, rfl⟩ := mem_support_vdm (R := R) hm
  rw [permExpo_apply, one_mul]
  omega

lemma lowR_esymm (r : ℕ) : LowR 1 (esymm (Fin k) R r) := by
  classical
  rw [esymm_eq_sum_monomial]
  refine lowR_sum _ _ fun t _ => ?_
  intro m hm i
  rw [support_monomial, if_neg one_ne_zero, mem_singleton] at hm
  rw [hm, Finsupp.finsetSum_apply]
  calc ∑ j ∈ t, (Finsupp.single j 1 : Fin k →₀ ℕ) i ≤ ∑ j ∈ t, if j = i then 1 else 0 :=
        sum_le_sum fun j _ => by rw [Finsupp.single_apply]
    _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> omega

lemma lowR_aeval_esymm {d : ℕ} {P : MvPolynomial (Fin (d + 1)) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    LowR n (aeval (fun r : Fin (d + 1) => esymm (Fin k) R (r : ℕ)) P) := by
  classical
  conv => arg 2; rw [P.as_sum]
  rw [map_sum]
  refine lowR_sum _ _ fun a ha => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq]
  have hdeg : ∑ r, a r = n := by
    have := hP (MvPolynomial.mem_support_iff.1 ha)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  have h1 : LowR (∑ r : Fin (d + 1), a r) (∏ r : Fin (d + 1), esymm (Fin k) R (r : ℕ) ^ a r) := by
    have : ∀ s : Finset (Fin (d + 1)),
        LowR (∑ r ∈ s, a r) (∏ r ∈ s, esymm (Fin k) R (r : ℕ) ^ a r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [prod_empty, sum_empty, ← C_1]; exact lowR_C 1
      | insert x s hx ih =>
        rw [prod_insert hx, sum_insert hx]
        have := ((lowR_esymm (k := k) (R := R) (x : ℕ)).pow (a x))
        rw [one_mul] at this
        exact this.mul ih
    exact this univ
  have := (lowR_C (k := k) (P.coeff a)).mul h1
  rwa [zero_add, hdeg] at this

end LowR

section Alt

variable {k d : ℕ} {R : Type*} [CommRing R]

lemma rename_aeval_esymm (σ : Equiv.Perm (Fin k)) (P : MvPolynomial (Fin (d + 1)) R) :
    rename σ (aeval (fun r : Fin (d + 1) => esymm (Fin k) R (r : ℕ)) P) =
      aeval (fun r : Fin (d + 1) => esymm (Fin k) R (r : ℕ)) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [show (fun r : Fin (d + 1) => rename σ (esymm (Fin k) R (r : ℕ))) =
    fun r : Fin (d + 1) => esymm (Fin k) R (r : ℕ) from funext fun r => esymm_isSymmetric (Fin k) R r σ]

/-- `Δ(t) P(e(t))`. -/
noncomputable def AltA (k : ℕ) (P : MvPolynomial (Fin (d + 1)) R) : MvPolynomial (Fin k) R :=
  vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) R)) * aeval (fun r : Fin (d + 1) => esymm (Fin k) R (r : ℕ)) P

lemma rename_AltA (σ : Equiv.Perm (Fin k)) (P : MvPolynomial (Fin (d + 1)) R) :
    rename σ (AltA k P) = (Equiv.Perm.sign σ : MvPolynomial (Fin k) R) * AltA k P := by
  rw [AltA, map_mul, rename_vdm_X, rename_aeval_esymm, mul_assoc]

/-- The coefficients of the alternating `Δ(t) P(e(t))` at exponents with two equal entries vanish. -/
lemma coeff_AltA_eq_zero (P : MvPolynomial (Fin (d + 1)) ℤ) {μ : Fin k →₀ ℕ} {i i' : Fin k} (hii : i ≠ i')
    (h : μ i = μ i') : (AltA k P).coeff μ = 0 := by
  classical
  set σ := Equiv.swap i i' with hσ
  have hμ : Finsupp.mapDomain σ μ = μ := by
    ext v
    have : v = σ (σ v) := by rw [hσ, Equiv.swap_apply_self]
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply_of_injective σ.injective]
    rw [hσ]
    by_cases hv : v = i
    · rw [hv, Equiv.swap_apply_left, h]
    · by_cases hv' : v = i'
      · rw [hv', Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hv hv']
  have h1 := coeff_rename_mapDomain σ σ.injective (AltA k P) μ
  rw [hμ, rename_AltA, hσ, Equiv.Perm.sign_swap hii] at h1
  have h2 : ((((-1 : ℤˣ) : ℤ) : MvPolynomial (Fin k) ℤ) * AltA k P).coeff μ = - (AltA k P).coeff μ := by
    simp
  rw [h2] at h1
  omega

end Alt

section Iop

variable {d : ℕ}

/-- The target exponent `(p - 1, 2p - 1, …, dp - 1)`. -/
noncomputable def tgtI (p d : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (i.val + 1) * p - 1

@[simp] lemma tgtI_apply (i : Fin d) : tgtI p d i = (i.val + 1) * p - 1 := rfl

/-- **The functional `𝓘`.** -/
noncomputable def Iop (p d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℤ) : ℤ := (AltA d P).coeff (tgtI p d)

lemma Iop_add (P Q : MvPolynomial (Fin (d + 1)) ℤ) : Iop p d (P + Q) = Iop p d P + Iop p d Q := by
  simp [Iop, AltA, mul_add, MvPolynomial.coeff_add]

lemma Iop_C_mul (c : ℤ) (P : MvPolynomial (Fin (d + 1)) ℤ) : Iop p d (C c * P) = c * Iop p d P := by
  rw [Iop, AltA, map_mul, aeval_C, MvPolynomial.algebraMap_eq, mul_left_comm, coeff_C_mul]; rfl

lemma Iop_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin (d + 1)) ℤ) :
    Iop p d (∑ i ∈ s, f i) = ∑ i ∈ s, Iop p d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Iop, AltA]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Iop_add, ih]

lemma aeval_esymm_Psi (hp2 : p ≠ 2) (hd : d < p) (j : ℕ) :
    aeval (fun r : Fin (d + 1) => esymm (Fin d) ℤ (r : ℕ)) (Psi p d j) =
      aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ) ^ p) (esymm (Fin d) ℤ j) := by
  rw [← Psi_esymm hp2 hd j, aeval_def, coe_eval₂Hom,
    show algebraMap ℤ (MvPolynomial (Fin d) ℤ) = Int.castRingHom _ from RingHom.ext_int _ _]

/-- **`𝓘` vanishes on the multiples of `Ψ_j`, `j ≥ 1`.** -/
theorem Iop_Psi_mul (hp2 : p ≠ 2) (hd : d < p) {j : ℕ} (hj : 1 ≤ j) (Q : MvPolynomial (Fin (d + 1)) ℤ) :
    Iop p d (Psi p d j * Q) = 0 := by
  classical
  have hA : AltA d (Psi p d j * Q) = aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ) ^ p)
      (esymm (Fin d) ℤ j) * AltA d Q := by
    rw [AltA, AltA, map_mul, aeval_esymm_Psi hp2 hd]; ring
  rw [Iop, hA, esymm, map_sum, sum_mul, MvPolynomial.coeff_sum]
  refine sum_eq_zero fun S hS => ?_
  rw [mem_powersetCard] at hS
  have hne : S.Nonempty := by rw [← card_pos]; omega
  have hmono : aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ) ^ p) (∏ i ∈ S, (X i : MvPolynomial (Fin d) ℤ)) =
      (monomial (∑ i ∈ S, Finsupp.single i p) (1 : ℤ) : MvPolynomial (Fin d) ℤ) := by
    rw [map_prod, monomial_sum_one]
    exact prod_congr rfl fun i _ => by
      rw [aeval_X, X_pow_eq_monomial (R := ℤ)]
  rw [hmono, coeff_monomial_mul']
  split_ifs with hle
  · set i₀ := S.min' hne with hi₀
    have hν : ∀ v, (∑ i ∈ S, Finsupp.single i p : Fin d →₀ ℕ) v = if v ∈ S then p else 0 := by
      intro v
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rw [sum_ite_eq']
    have hi₀S : i₀ ∈ S := S.min'_mem hne
    have hi₀pos : 0 < i₀.val := by
      by_contra h0
      have h1 := hle i₀
      rw [hν, if_pos hi₀S, tgtI_apply, show i₀.val = 0 by omega] at h1
      omega
    set i₁ : Fin d := ⟨i₀.val - 1, by omega⟩ with hi₁
    have hi₁S : i₁ ∉ S := by
      intro h
      have := S.min'_le i₁ h
      rw [← hi₀, Fin.le_def] at this
      simp [hi₁] at this; omega
    rw [one_mul]
    refine coeff_AltA_eq_zero Q (i := i₀) (i' := i₁) (fun h => by
      have := congrArg Fin.val h; simp [hi₁] at this; omega) ?_
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, hν, hν, if_pos hi₀S, if_neg hi₁S, tgtI_apply, tgtI_apply]
    simp only [hi₁]
    have : i₀.val - 1 + 1 = i₀.val := by omega
    rw [this]
    have hp1 := hp.out.two_le
    rw [show (i₀.val + 1) * p = i₀.val * p + p by ring]
    omega
  · rfl

/-- **`𝓘(Ψ_0 Q) = 0`** for `Q` homogeneous of degree `(d+1)b - p`. -/
theorem Iop_Psi_zero_mul (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hd : d < p) {Q : MvPolynomial (Fin (d + 1)) ℤ}
    (hQ : Q.IsHomogeneous ((d + 1) * (p - 1) - p)) : Iop p d (Psi p d 0 * Q) = 0 := by
  have hA : AltA d (Psi p d 0 * Q) = AltA d Q := by
    rw [AltA, AltA, map_mul, aeval_esymm_Psi hp2 hd, esymm_zero, map_one, one_mul]
  rw [Iop, hA]
  by_contra h
  have hlow := (lowR_vdm (k := d) (R := ℤ)).mul (lowR_aeval_esymm (k := d) hQ)
  have := hlow _ (MvPolynomial.mem_support_iff.2 h) ⟨d - 1, by omega⟩
  rw [tgtI_apply] at this
  simp only at this
  have hp1 := hp.out.two_le
  have e1 : (d - 1 + 1) * p = d * p := by rw [Nat.sub_add_cancel hd1]
  have e2 : (d + 1) * (p - 1) = d * p + p - d - 1 := by
    rw [Nat.mul_sub, mul_one, add_mul, one_mul]; omega
  rw [e1, e2] at this
  have : d * p ≥ d * 2 := Nat.mul_le_mul_left _ hp1
  omega

end Iop

end AlonTarsiFourP
