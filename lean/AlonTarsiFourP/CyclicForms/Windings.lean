/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.LongCyclesBlocks

/-!
# Windings and partial specialisations (Cor. 3.9, Prop. 3.10)

* `winding_sum`: a permutation of `ℤ/n` with steps `j_i` has the total winding `∑_i ⌊(σ i + j_i)/n⌋ = (∑_i j_i)/n`;
  hence `[t^k] det Z_n(t) = 0` for `k > w` (`coeff_det_Zt_eq_zero`).
* `coeff_aeval_partial`: a substitution sending some variables injectively to variables and the others to `0`
  preserves the coefficients of the monomials in the surviving variables.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section Winding

variable {n w : ℕ} [NeZero n]

lemma step_val (hw : w < n) {σ : Equiv.Perm (Fin n)} {g : Fin n → Fin (w + 1)} (i : Fin n)
    (hc : i = σ i + stp (g i)) : (σ i).val + (g i).val = i.val + n * wrapN (σ i) (g i) := by
  have h1 : i.val = ((σ i).val + (g i).val) % n := by
    conv_lhs => rw [hc]
    rw [Fin.val_add, val_stp hw]
  have h2 := (σ i).isLt
  have h3 := (g i).isLt
  simp only [wrapN]
  split_ifs with h
  · rw [h1, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The winding of a permutation** is the sum of its steps divided by `n`. -/
lemma winding_sum (hw : w < n) {σ : Equiv.Perm (Fin n)} {g : Fin n → Fin (w + 1)}
    (hc : ∀ i, i = σ i + stp (g i)) : n * ∑ i, wrapN (σ i) (g i) = ∑ i, (g i).val := by
  have h := sum_congr rfl fun i (_ : i ∈ univ) => step_val hw i (hc i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp σ (fun i => i.val)] at h
  omega

lemma coeff_det_Zt_eq_zero (hw : w < n) {k : ℕ} (hk : w < k) : (Zt n w).det.coeff k = 0 := by
  classical
  ext μ
  rw [coeff_det_Zt, MvPolynomial.coeff_zero]
  refine sum_eq_zero fun σ _ => sum_eq_zero fun g _ => ?_
  rw [if_neg]
  rintro ⟨hc, hk', -⟩
  have h1 := winding_sum hw hc
  have h2 : ∑ i, (g i).val ≤ n * w := by
    calc ∑ i, (g i).val ≤ ∑ _i : Fin n, w := sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g i).isLt
      _ = n * w := by simp
  rw [← hk'] at h1
  have : n * k ≤ n * w := h1 ▸ h2
  have := Nat.le_of_mul_le_mul_left this (NeZero.pos n)
  omega

lemma natDegree_det_Zt_le (hw : w < n) : (Zt n w).det.natDegree ≤ w :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hk => coeff_det_Zt_eq_zero hw hk

end Winding

section Partial

variable {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] [Fintype σ] {R : Type*} [CommSemiring R]

lemma mapDomain_injOn {S : Set σ} {f : σ → τ} (hf : Set.InjOn f S) {ν μ : σ →₀ ℕ}
    (hν : ∀ v, ν v ≠ 0 → v ∈ S) (hμ : ∀ v, μ v ≠ 0 → v ∈ S)
    (h : Finsupp.mapDomain f ν = Finsupp.mapDomain f μ) : ν = μ := by
  have key : ∀ (ρ : σ →₀ ℕ), (∀ v, ρ v ≠ 0 → v ∈ S) → ∀ v ∈ S, Finsupp.mapDomain f ρ (f v) = ρ v := by
    intro ρ hρ v hv
    rw [mapDomain_apply_sum, sum_eq_single v]
    · intro u hu huv
      rw [mem_filter] at hu
      by_contra h0
      exact huv (hf (hρ u h0) hv hu.2)
    · intro hv'; simp at hv'
  ext v
  by_cases hv : v ∈ S
  · rw [← key ν hν v hv, ← key μ hμ v hv, h]
  · rw [show ν v = 0 by by_contra h0; exact hv (hν v h0), show μ v = 0 by by_contra h0; exact hv (hμ v h0)]

/-- **Partial specialisation.** -/
lemma coeff_aeval_partial (S : Set σ) [DecidablePred (· ∈ S)] (f : σ → τ) (hf : Set.InjOn f S)
    (F : MvPolynomial σ R) (μ : σ →₀ ℕ) (hμ : ∀ v, μ v ≠ 0 → v ∈ S) :
    (aeval (fun v => if v ∈ S then (X (f v) : MvPolynomial τ R) else 0) F).coeff (Finsupp.mapDomain f μ) =
      F.coeff μ := by
  classical
  have hmono : ∀ ν : σ →₀ ℕ, aeval (fun v => if v ∈ S then (X (f v) : MvPolynomial τ R) else 0)
      (monomial ν (1 : R)) = if (∀ v, ν v ≠ 0 → v ∈ S) then monomial (Finsupp.mapDomain f ν) 1 else 0 := by
    intro ν
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    split_ifs with h
    · have : ∀ v ∈ ν.support, (if v ∈ S then (X (f v) : MvPolynomial τ R) else 0) ^ ν v =
          monomial (Finsupp.single (f v) (ν v)) 1 := by
        intro v hv
        rw [if_pos (h v (Finsupp.mem_support_iff.1 hv)), X_pow_eq_monomial]
      rw [prod_congr rfl this, ← monomial_sum_one]
      rfl
    · push Not at h
      obtain ⟨v, hv, hvS⟩ := h
      exact prod_eq_zero (Finsupp.mem_support_iff.2 hv) (by rw [if_neg hvS, zero_pow hv])
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have : ∀ ν ∈ F.support, (aeval (fun v => if v ∈ S then (X (f v) : MvPolynomial τ R) else 0)
      (monomial ν (F.coeff ν))).coeff (Finsupp.mapDomain f μ) = if ν = μ then F.coeff ν else 0 := by
    intro ν _
    rw [show monomial ν (F.coeff ν) = C (F.coeff ν) * monomial ν 1 by rw [C_mul_monomial, mul_one], map_mul,
      aeval_C, hmono, MvPolynomial.algebraMap_eq, coeff_C_mul]
    split_ifs with h1 h2 h2
    · rw [h2, coeff_monomial, if_pos rfl, mul_one]
    · rw [coeff_monomial, if_neg (fun h => h2 (mapDomain_injOn hf h1 hμ h)), mul_zero]
    · exact absurd (h2 ▸ hμ) h1
    · change F.coeff ν * (0 : R) = 0
      rw [mul_zero]
  rw [sum_congr rfl this, sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

end Partial

end AlonTarsiFourP
