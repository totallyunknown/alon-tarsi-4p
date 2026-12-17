/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.DisjointProducts

/-!
# Lemma 4.1 (a)

For a `k × N` matrix `Y` of indeterminates and an `N × k` matrix `L` over a commutative ring,
`[Y^J] det(Y L)^N = U(a(L))`, where `U(a) = ∑_T G_N(T) ∏_i a_(T_i)`, the sum over the `k × k` tables with border `N`
(`lemma41a`). Here the columns of `Y` are indexed by a finite type `I` with `N = |I|`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {k : ℕ}

/-- `U(α) = ∑_T G_N(T) ∏_i α(T_i)`, the sum over the tables with entries at most `N`. -/
noncomputable def Uval (N : ℕ) (k : ℕ) (α : (Fin k → ℕ) → R) : R :=
  ∑ T ∈ boxMatrices N k, (G N T : R) * ∏ i, α (T i)

/-- The entries `∑_c y_(i c) L_(c j)` of `Y L`. -/
noncomputable def YL (L : I → Fin k → R) : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × I) R) :=
  Matrix.of fun i j => ∑ c, C (L c j) * X (i, c)

/-- The matrix of an exponent vector. -/
def tableOf {n : ℕ} (m : Fin n × Fin n →₀ ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j => m (i, j)

lemma expOf_tableOf {n : ℕ} (m : Fin n × Fin n →₀ ℕ) : expOf (tableOf m) = m := by
  ext ⟨i, j⟩; rfl

lemma mem_boxMatrices' {N n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : M ∈ boxMatrices N n ↔ ∀ i j, M i j ≤ N := by
  constructor
  · intro h i j
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    exact Nat.lt_succ_iff.mp (f i j).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (h i j)⟩, Finset.mem_univ _, rfl⟩

lemma expOf_injective' {n : ℕ} : Function.Injective (expOf : Matrix (Fin n) (Fin n) ℕ → _) := by
  intro M N h
  ext i j
  exact DFunLike.congr_fun h (i, j)

lemma rowExp_oneExp (i : Fin k) : rowExp (oneExp (Fin k × I)) i = oneExp I := by
  ext c; simp [rowExp, oneExp]

/-- **Lemma 4.1 (a).** `[Y^J] det(Y L)^N = U(a(L))` for `N = |I|`. -/
theorem lemma41a (L : I → Fin k → R) :
    ((YL L).det ^ Fintype.card I).coeff (oneExp (Fin k × I)) = Uval (Fintype.card I) k (aCoef L) := by
  classical
  set N := Fintype.card I
  have hdet : (YL L).det = aeval (fun v : Fin k × Fin k => YL L v.1 v.2) (detX k) := by
    rw [detX, AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX_apply]
  rw [hdet, ← map_pow]
  conv_lhs => rw [(detX k ^ N).as_sum]
  rw [map_sum, coeff_sum]
  -- each monomial
  have hterm : ∀ m : Fin k × Fin k →₀ ℕ, (aeval (fun v : Fin k × Fin k => YL L v.1 v.2)
      (monomial m ((detX k ^ N).coeff m))).coeff (oneExp (Fin k × I)) =
      ((detX k ^ N).coeff m : R) * ∏ i, (((∏ j, (m (i, j)).factorial : ℕ) : R) * aCoef L (fun j => m (i, j))) := by
    intro m
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
    have hrow : ∀ i : Fin k, ∏ j, YL L (i, j).1 (i, j).2 ^ m (i, j) =
        rename (Prod.mk i) (∏ j, (∑ c, C (L c j) * X c) ^ m (i, j)) := by
      intro i
      simp [YL, map_prod, map_pow, map_sum, rename_X]
    rw [Finset.prod_congr rfl fun i _ => hrow i,
      show algebraMap ℤ (MvPolynomial (Fin k × I) R) ((detX k ^ N).coeff m) = C (((detX k ^ N).coeff m : ℤ) : R) by
        simp, coeff_C_mul, coeff_prod_rename, if_pos (fun v hv => absurd (Finset.mem_univ _) hv)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [rowExp_oneExp, row_identity]
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  -- compare with `U`
  rw [Uval]
  have hsub : (detX k ^ N).support ⊆ (boxMatrices N k).image expOf := by
    intro m hm
    refine Finset.mem_image.mpr ⟨tableOf m, (mem_boxMatrices' _).mpr fun i j => ?_, expOf_tableOf m⟩
    have := coeff_detX_pow_rowSum (MvPolynomial.mem_support_iff.mp hm) i
    rw [← this]
    exact Finset.single_le_sum (f := fun j => m (i, j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [notMem_support_iff.mp hm, Int.cast_zero, zero_mul])]
  rw [Finset.sum_image (fun T _ T' _ h => expOf_injective' h)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [G, Int.cast_mul, Finset.prod_mul_distrib, tableFactorial]
  simp only [expOf_apply, detCoeff]
  push_cast
  ring

end AlonTarsiFourP
