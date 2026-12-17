/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceMap

/-!
# Lemma 3.1 (covariance)

**`covariance : CovarianceStatement p s`**: `H_s(xu) = ū^s H_s(x)` in `R[u]`, `R` the truncated ring of the seed
variables, for every `s`.

## Proof

For `s > bp` both sides vanish (there are no profiles). For `s ≤ bp`, `coeff_cov_phi` gives
`H_s(y · l^[p]) = (∑ l)^(ps) H_s(y)` on the monomials with reduced `y`-part. Both sides are polynomials in the
`l_j^p`: they are the images of `H_s(y · u)` and `(∑ u)^s H_s(y)` under `u_j ↦ l_j^p` (`pexp`), which is injective
on coefficients (`coeff_pexp`). So `H_s(y · u)` and `(∑ u)^s H_s(y)` agree on the monomials with reduced `y`-part,
and the map to `R[u]`, `y_j ↦ x_j`, kills the other monomials (`Theta_kill`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(y · u)_d = ∑_e y_e u_(d-e)`. -/
noncomputable def psi31' (d : Fin p) : MvPolynomial (T31 p) (ZMod p) :=
  ∑ x : Unit × Fin p, X (Sum.inl x) * X (Sum.inr (d - x.2))

lemma pexp_psi31' (d : Fin p) : pexp p (psi31' d) = psi31 d := by
  simp only [psi31', psi31, map_sum, map_mul, pexp_X_inl, map_pow, rename_X]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  simp [pexp]

lemma pexp_aeval {σ : Type*} (f : σ → MvPolynomial (T31 p) (ZMod p)) (F : MvPolynomial σ (ZMod p)) :
    pexp p (aeval f F) = aeval (fun i => pexp p (f i)) F := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

/-- `H_s(y · u)` and `(∑ u)^s H_s(y)` agree on the monomials with reduced `y`-part. -/
lemma coeff_cov_u {s : ℕ} (hs : s ≤ (p - 1) * p) (ν : T31 p →₀ ℕ) (hν : ∀ e, ν (Sum.inl ((), e)) < p) :
    (aeval psi31' (H p s)).coeff ν =
      (aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p))) (H p s) *
        rename Sum.inr ((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ s)).coeff ν := by
  have hp0 := hp.out.pos
  set FR := aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p))) (H p s) *
    rename Sum.inr ((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ s) with hFR
  rw [← coeff_pexp p hp0 (aeval psi31' (H p s)) ν, ← coeff_pexp p hp0 FR ν, pexp_aeval]
  have e : (fun i => pexp p (psi31' i)) = psi31 := funext pexp_psi31'
  rw [e, coeff_cov_phi hs _ (fun e => by simpa using hν e), hFR, map_mul, pexp_aeval, pexp_rename_inr]
  simp only [pexp_X_inl]
  rw [← pow_mul, ← pow_mul, mul_comm s p]

/-! ## The map to `R[u]` -/

variable (p) in
/-- `y_j ↦ x_j ∈ R`, `u_j ↦ u_j`. -/
noncomputable def Theta : MvPolynomial (T31 p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin p) (TruncRing (Fin p) p) :=
  aeval (Sum.elim (fun x : Unit × Fin p => C (mkT (Fin p) p (X x.2))) fun b => X b)

lemma Theta_kill {G : MvPolynomial (T31 p) (ZMod p)}
    (hG : ∀ ν, (∀ e, ν (Sum.inl ((), e)) < p) → G.coeff ν = 0) : Theta p G = 0 := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine sum_eq_zero fun ν hν => ?_
  have : ∃ e, p ≤ ν (Sum.inl ((), e)) := by
    by_contra h; push Not at h
    exact MvPolynomial.mem_support_iff.1 hν (hG ν h)
  obtain ⟨e, he⟩ := this
  rw [Theta, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl ((), e))) ?_)
  simp only [Sum.elim_inl]
  rw [← map_pow, ← map_pow]
  have hmem : (X e : MvPolynomial (Fin p) (ZMod p)) ^ ν (Sum.inl ((), e)) ∈ truncIdeal (Fin p) (ZMod p) p := by
    rw [← Nat.add_sub_cancel' he, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e, rfl⟩)
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]

lemma aeval_C_mkT (F : MvPolynomial (Fin p) (ZMod p)) :
    aeval (fun d : Fin p => (C (mkT (Fin p) p (X d)) : MvPolynomial (Fin p) (TruncRing (Fin p) p))) F =
      C (mkT (Fin p) p F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [algHom_C, MvPolynomial.algebraMap_apply, mkT_C]
  | add F G hF hG => rw [map_add, hF, hG, map_add, map_add]
  | mul_X F i hF => rw [map_mul, hF, aeval_X, map_mul, map_mul]

lemma Theta_L (s : ℕ) :
    Theta p (aeval psi31' (H p s)) =
      aeval (seedMul (fun j => C (mkT (Fin p) p (X j))) fun j => (X j : MvPolynomial (Fin p) (TruncRing (Fin p) p)))
        (H p s) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have e : (fun i => Theta p (psi31' i)) =
      seedMul (fun j => C (mkT (Fin p) p (X j))) fun j => (X j : MvPolynomial (Fin p) (TruncRing (Fin p) p)) := by
    funext d
    simp only [psi31', map_sum, map_mul, Theta, aeval_X, Sum.elim_inl, Sum.elim_inr, seedMul]
    rw [sum_unit_fin]
  rw [e]

lemma Theta_R (s : ℕ) :
    Theta p (aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p))) (H p s) *
        rename Sum.inr ((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ s)) =
      (∑ j : Fin p, (X j : MvPolynomial (Fin p) (TruncRing (Fin p) p))) ^ s * C (mkT (Fin p) p (H p s)) := by
  rw [map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, mul_comm]
  congr 1
  · simp only [map_pow, map_sum, rename_X, Theta, aeval_X, Sum.elim_inr]
  · simp only [Theta, aeval_X, Sum.elim_inl]
    exact aeval_C_mkT _

lemma H_eq_zero_of_gt {s : ℕ} (hs : ¬ s ≤ (p - 1) * p) : H p s = 0 := by
  rw [H]
  refine sum_eq_zero fun m hm => ?_
  exfalso
  have hmp : ∀ j, m j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hm).1 j)
  have hms : ∑ j, m j = s := (mem_filter.1 hm).2
  have : ∑ j, m j ≤ ∑ _j : Fin p, (p - 1) := sum_le_sum fun j _ => by have := hmp j; omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  apply hs; rw [mul_comm]; omega

/-- **Lemma 3.1 (covariance).** `H_s(xu) = ū^s H_s(x)` in `R[u]`, with `R` the truncated ring of the seed variables
and `u` a seed of independent variables. -/
theorem covariance (s : ℕ) : CovarianceStatement p s := by
  by_cases hs : s ≤ (p - 1) * p
  · rw [CovarianceStatement, ← Theta_L, ← Theta_R, ← sub_eq_zero, ← map_sub (Theta p)]
    exact Theta_kill fun ν hν => by rw [MvPolynomial.coeff_sub, coeff_cov_u hs ν hν, sub_self]
  · rw [CovarianceStatement, H_eq_zero_of_gt hs, map_zero, map_zero, map_zero, mul_zero]

end AlonTarsiFourP
