/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.LowerBlock

/-!
# `D_N = [X^J] F(X)`

For any bijection `e : Fin N ≃ U ⊕ Fin k` (with `N` even), `D_N = [X^J] F(X)`, where `F = [Y^J] det(X ; Y)^N` is the
lower-block extraction of `Flow U k` (`D_eq_coeff_Flow`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants

variable {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}

/-- The substitution of the generic `N × N` matrix by `(X ; Y)` along `e`. -/
noncomputable def PsiD {N : ℕ} (e : Fin N ≃ Idx U k) :
    MvPolynomial (Fin N × Fin N) ℤ →ₐ[ℤ] Slow U k :=
  aeval fun v => Zmat U k (e v.1) (e v.2)

lemma Psi_detX {N : ℕ} (e : Fin N ≃ Idx U k) : PsiD e (detX N) = (Zmat U k).det := by
  rw [PsiD, detX, AlgHom.map_det]
  have : (aeval fun v : Fin N × Fin N => Zmat U k (e v.1) (e v.2)).mapMatrix (Matrix.mvPolynomialX (Fin N) (Fin N) ℤ) =
      (Zmat U k).submatrix e e := by
    ext i j; simp [Matrix.mvPolynomialX_apply]
  rw [this, Matrix.det_submatrix_equiv_self]

/-- The upper part of an exponent vector, along `e`. -/
noncomputable def upExpD {N : ℕ} (e : Fin N ≃ Idx U k) (m : Fin N × Fin N →₀ ℕ) : U × Idx U k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => m (e.symm (Sum.inl v.1), e.symm v.2)

/-- The lower part of an exponent vector, along `e`. -/
noncomputable def lowExpD {N : ℕ} (e : Fin N ≃ Idx U k) (m : Fin N × Fin N →₀ ℕ) : Fin k × Idx U k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => m (e.symm (Sum.inr v.1), e.symm v.2)

lemma Psi_monomial {N : ℕ} (e : Fin N ≃ Idx U k) (m : Fin N × Fin N →₀ ℕ) (c : ℤ) :
    PsiD e (monomial m c) = C (monomial (upExpD e m) c) * monomial (lowExpD e m) 1 := by
  classical
  rw [PsiD, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  -- reindex along `e × e`
  rw [← Equiv.prod_comp ((e.prodCongr e).symm)]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [Zmat, Sum.elim_inl, Sum.elim_inr]
  rw [monomial_eq, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, ← mul_assoc]
  simp only [upExpD, lowExpD, Finsupp.coe_equivFunOnFinite_symm, map_prod, map_pow, Fintype.prod_prod_type]
  rw [show algebraMap ℤ (Slow U k) c = C (C c) from rfl]

lemma coeff_coeff_Psi {N : ℕ} (e : Fin N ≃ Idx U k) (F : MvPolynomial (Fin N × Fin N) ℤ) :
    ((PsiD e F).coeff (oneExp (Fin k × Idx U k))).coeff (oneExp (U × Idx U k)) = F.coeff (oneExp (Fin N × Fin N)) := by
  classical
  have hiff : ∀ m : Fin N × Fin N →₀ ℕ, (lowExpD e m = oneExp (Fin k × Idx U k) ∧ upExpD e m = oneExp (U × Idx U k)) ↔
      m = oneExp (Fin N × Fin N) := by
    intro m
    constructor
    · rintro ⟨h1, h2⟩
      ext ⟨i, j⟩
      simp only [oneExp, Finsupp.coe_equivFunOnFinite_symm]
      rcases hei : e i with u | r
      · have := congrArg (fun f : U × Idx U k →₀ ℕ => f (u, e j)) h2
        simpa [upExpD, oneExp, ← hei] using this
      · have := congrArg (fun f : Fin k × Idx U k →₀ ℕ => f (r, e j)) h1
        simpa [lowExpD, oneExp, ← hei] using this
    · rintro rfl
      constructor <;> ext v <;> simp [upExpD, lowExpD, oneExp]
  have key : ∀ m : Fin N × Fin N →₀ ℕ,
      ((C (monomial (upExpD e m) (F.coeff m)) * monomial (lowExpD e m) 1 : Slow U k).coeff
        (oneExp (Fin k × Idx U k))).coeff (oneExp (U × Idx U k)) =
      if m = oneExp (Fin N × Fin N) then F.coeff m else 0 := by
    intro m
    rw [coeff_C_mul, coeff_monomial]
    by_cases h : m = oneExp (Fin N × Fin N)
    · have h' := (hiff m).mpr h
      rw [if_pos h'.1, mul_one, coeff_monomial, if_pos h'.2, if_pos h]
    · rw [if_neg h]
      by_cases hl : lowExpD e m = oneExp (Fin k × Idx U k)
      · rw [if_pos hl, mul_one, coeff_monomial, if_neg (fun hu => h ((hiff m).mp ⟨hl, hu⟩))]
      · rw [if_neg hl, mul_zero]; rfl
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum, coeff_sum]
  simp_rw [Psi_monomial, key]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h).symm

/-- **`D_N = [X^J] [Y^J] det(X ; Y)^N`.** -/
theorem D_eq_coeff_Flow {N : ℕ} (e : Fin N ≃ Idx U k) (hN : N = Fintype.card U + k) :
    D N = (Flow U k).coeff (oneExp (U × Idx U k)) := by
  rw [Flow, ← hN, ← Psi_detX e, ← map_pow, coeff_coeff_Psi, D, G]
  have h1 : tableFactorial (constTable N 1) = 1 := by simp [tableFactorial, constTable]
  rw [h1, Nat.cast_one, one_mul, detCoeff]
  congr 1

end AlonTarsiFourP
