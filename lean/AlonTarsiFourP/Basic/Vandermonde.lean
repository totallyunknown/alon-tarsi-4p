/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NilpotentDivisibility

/-!
# The Vandermonde product in `S[u_1, ..., u_k]`

Tools for Lemma 3.4 (b):

* `isRegular_vdm_X`: `Δ(u)` is a non-zero-divisor in `S[u]` for every commutative ring `S` (each factor `u_j - u_i`
  is the image of `u_j` under an automorphism).
* `rename_vdm_X`: `Δ(u_σ) = sgn(σ) Δ(u)`.
* `vdm_X_pow_eq`: in characteristic `p`, `Δ(u)^p = Δ(u^p) = ∑_σ sgn(σ) ∏_i u_(σ i)^(p i)`.
* `coeff_prod_aeval_X`: the coefficient of `u^e` in `∏_i f_i(u_i)` is `∏_i [u^(e_i)] f_i`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {S : Type*} [CommRing S]

section Regular

variable {σ : Type*} [DecidableEq σ]

lemma isRegular_X_sub_X {i j : σ} (hij : i ≠ j) : _root_.IsRegular (X j - X i : MvPolynomial σ S) := by
  let φ : MvPolynomial σ S →ₐ[S] MvPolynomial σ S := aeval fun m => if m = j then X j + X i else X m
  let ψ : MvPolynomial σ S →ₐ[S] MvPolynomial σ S := aeval fun m => if m = j then X j - X i else X m
  have hψφ : ψ.comp φ = AlgHom.id S _ := by
    refine MvPolynomial.algHom_ext fun m => ?_
    by_cases hm : m = j
    · subst hm; simp [φ, ψ, hij]
    · simp [φ, ψ, hm]
  have hφ : φ (X j - X i) = X j := by simp [φ, hij]
  rw [isRegular_iff_eq_zero_of_mul]
  have key : ∀ x : MvPolynomial σ S, (X j - X i) * x = 0 → x = 0 := by
    intro x hx
    have h1 : X j * φ x = 0 := by rw [← hφ, ← map_mul, hx, map_zero]
    have hX : _root_.IsRegular (X j : MvPolynomial σ S) := isRegular_X
    have h2 : φ x = 0 := hX.left (by rw [h1, mul_zero] : X j * φ x = X j * 0)
    have : ψ (φ x) = x := by rw [← AlgHom.comp_apply, hψφ, AlgHom.id_apply]
    rw [← this, h2, map_zero]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

lemma isRegular_vdm_X (k : ℕ) : _root_.IsRegular (vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S))) :=
  IsRegular.prod fun i _ => IsRegular.prod fun j hj => isRegular_X_sub_X (ne_of_lt (mem_Ioi.1 hj))

end Regular

/-- `Δ` is the determinant of the Vandermonde matrix. -/
lemma vdm_eq_det {R : Type*} [CommRing R] {k : ℕ} (c : Fin k → R) : vdm c = (Matrix.vandermonde c).det :=
  (Matrix.det_vandermonde c).symm

lemma vdm_comp_perm {R : Type*} [CommRing R] {k : ℕ} (c : Fin k → R) (σ : Equiv.Perm (Fin k)) :
    vdm (c ∘ σ) = (Equiv.Perm.sign σ : R) * vdm c := by
  rw [vdm_eq_det, vdm_eq_det, ← Matrix.det_permute]
  rfl

lemma rename_vdm_X {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    rename σ (vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S))) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin k) S) * vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) := by
  rw [← vdm_comp_perm]
  simp only [vdm, map_prod, map_sub, rename_X, Function.comp_apply]

/-- The exponent of `∏_i u_(σ i)^(p i)`. -/
noncomputable def permExpo (p : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : Fin k →₀ ℕ :=
  ∑ i : Fin k, Finsupp.single (σ i) (p * (i : ℕ))

lemma permExpo_apply (p : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    permExpo p σ t = p * ((σ.symm t : Fin k) : ℕ) := by
  classical
  simp only [permExpo, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [sum_eq_single (σ.symm t)]
  · simp
  · intro i _ hi; rw [if_neg]; intro h; apply hi; rw [← h]; simp
  · simp

/-- In characteristic `p`: `Δ(u)^p = ∑_σ sgn(σ) ∏_i u_(σ i)^(p i)`. -/
lemma vdm_X_pow_eq (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) S] {k : ℕ} :
    vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : MvPolynomial (Fin k) S) * monomial (permExpo p σ) 1 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
  have h1 : vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S)) ^ p =
      vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) S) ^ p) := by
    simp only [vdm, ← prod_pow, sub_pow_char]
  rw [h1, vdm_eq_det, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.vandermonde_apply, ← pow_mul]
  rw [permExpo, monomial_sum_one]
  refine prod_congr rfl fun i _ => ?_
  rw [X_pow_eq_monomial]

/-- The coefficient of `u^e` in `∏_i f_i(u_i)` is `∏_i [u^(e_i)] f_i`. -/
lemma coeff_prod_aeval_X {k : ℕ} (f : Fin k → Polynomial S) (e : Fin k →₀ ℕ) :
    (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (f i)).coeff e = ∏ i, (f i).coeff (e i) := by
  classical
  have hf : ∀ i, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (f i) =
      ∑ n ∈ range ((f i).natDegree + 1), monomial (Finsupp.single i n) ((f i).coeff n) := by
    intro i
    conv_lhs => rw [(f i).as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq, X_pow_eq_monomial,
      C_mul_monomial, mul_one]
  simp_rw [hf]
  rw [prod_univ_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  rw [sum_eq_single (fun i => e i)]
  · rw [if_pos]
    ext t; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  · intro n _ hn
    rw [if_neg]
    intro h
    apply hn
    funext t
    rw [← h]
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  · intro h
    rw [if_pos]
    · have : ∃ i, ¬ e i < (f i).natDegree + 1 := by
        by_contra hc; push Not at hc
        exact h (Fintype.mem_piFinset.2 fun i => mem_range.2 (hc i))
      obtain ⟨i, hi⟩ := this
      exact prod_eq_zero (mem_univ i) (Polynomial.coeff_eq_zero_of_natDegree_lt (show (f i).natDegree < e i by omega))
    · ext t; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

end AlonTarsiFourP
