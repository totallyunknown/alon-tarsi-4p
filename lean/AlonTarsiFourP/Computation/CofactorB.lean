/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.CofactorA
import AlonTarsiFourP.WeightedCoefficients.Transport

/-!
# Lemma 7.1 (b)

If `M_ij = p` for a matrix with all row and column sums `p`, then `a_n(M) = (-1)^(i+j) a_(n-1)(M')`, where `M'` is `M`
without row `i` and column `j` (`lemma71b`). At the corner `(0, 0)` (`detCoeff_corner`) the Laplace expansion along
row `0` writes `det(Y) = y_00 det(Y') + B` with `B` of degree one in the other variables of row `0`; only `y_00^r det(Y')^r`
contributes. The general case follows by cyclic permutations of the rows and columns.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {n : ℕ}

/-- The weight of the variables of row `0` outside the corner. -/
def wRow0 (v : Fin (n + 1) × Fin (n + 1)) : ℕ := if v.1 = 0 ∧ v.2 ≠ 0 then 1 else 0

lemma det_homog_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ))
    (h : ∀ a b, IsWeightedHomogeneous wRow0 (A a b) 0) : IsWeightedHomogeneous wRow0 A.det 0 := by
  rw [det_apply]
  refine IsWeightedHomogeneous.sum _ _ 0 fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (C : ℤ →+* MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  have := IsWeightedHomogeneous.prod univ (fun i => A (σ i) i) (fun _ => 0) (fun i _ => h _ _)
  simpa using this

lemma detCoeff_corner (r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (h00 : M 0 0 = r)
    (hrow0 : ∀ b, b ≠ 0 → M 0 b = 0) (hcol0 : ∀ a, a ≠ 0 → M a 0 = 0) :
    AlonTarsiConstants.detCoeff r M = AlonTarsiConstants.detCoeff r (M.submatrix Fin.succ Fin.succ) := by
  classical
  set Y := Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℤ
  set f : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) := fun v => (v.1.succ, v.2.succ)
  have hf : Function.Injective f := fun v w h => by
    simp only [f, Prod.mk.injEq] at h; exact Prod.ext (Fin.succ_injective _ h.1) (Fin.succ_injective _ h.2)
  set A := (X (0, 0) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ) * (Y.submatrix Fin.succ Fin.succ).det
  set B := ∑ k : Fin n, (-1 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ) *
    X (0, k.succ) * (Y.submatrix Fin.succ k.succ.succAbove).det
  have hdet : AlonTarsiConstants.detX (n + 1) = A + B := by
    rw [AlonTarsiConstants.detX, det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, B, Y, Fin.succAbove_zero]
  have hA : IsWeightedHomogeneous wRow0 A 0 := by
    have h1 : IsWeightedHomogeneous wRow0 (X (0, 0) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ) 0 := by
      have := isWeightedHomogeneous_X ℤ (wRow0 (n := n)) (0, 0)
      simpa [wRow0] using this
    have h2 := det_homog_zero (Y.submatrix Fin.succ Fin.succ) fun a b => by
      have := isWeightedHomogeneous_X ℤ (wRow0 (n := n)) (a.succ, b.succ)
      simpa [Y, wRow0, Fin.succ_ne_zero] using this
    simpa using h1.mul h2
  have hB : IsWeightedHomogeneous wRow0 B 1 := by
    refine IsWeightedHomogeneous.sum _ _ 1 fun k _ => ?_
    have h1 : IsWeightedHomogeneous wRow0 ((-1 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ) ^
        ((k.succ : Fin (n + 1)) : ℕ)) 0 := by
      rw [← map_one C, ← map_neg C, ← map_pow C]; exact isWeightedHomogeneous_C _ _
    have h2 : IsWeightedHomogeneous wRow0 (X (0, k.succ) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℤ) 1 := by
      have := isWeightedHomogeneous_X ℤ (wRow0 (n := n)) (0, k.succ)
      simpa [wRow0, Fin.succ_ne_zero] using this
    have h3 := det_homog_zero (Y.submatrix Fin.succ k.succ.succAbove) fun a b => by
      have := isWeightedHomogeneous_X ℤ (wRow0 (n := n)) (a.succ, k.succ.succAbove b)
      simpa [Y, wRow0, Fin.succ_ne_zero] using this
    simpa using (h1.mul h2).mul h3
  have hw : Finsupp.weight wRow0 (AlonTarsiConstants.expOf M) = 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [wRow0, AlonTarsiConstants.expOf_apply, smul_eq_mul]
    split_ifs with h
    · rw [h.1, hrow0 _ h.2, zero_mul]
    · rw [mul_zero]
  rw [AlonTarsiConstants.detCoeff, hdet, add_pow, coeff_sum, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero fun k hk => ?_]
  · rw [zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    rw [mul_pow, X_pow_eq_monomial, coeff_monomial_mul', if_pos, one_mul]
    · have hmap : (Y.submatrix Fin.succ Fin.succ) = (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).map (rename f) := by
        refine Matrix.ext fun a b => ?_
        simp [Y, f]
      have hdm : (Y.submatrix Fin.succ Fin.succ).det = rename f (AlonTarsiConstants.detX n) := by
        rw [hmap, AlonTarsiConstants.detX]
        exact (AlgHom.map_det (rename f) _).symm
      have hexp : AlonTarsiConstants.expOf M - Finsupp.single (0, 0) r =
          (AlonTarsiConstants.expOf (M.submatrix Fin.succ Fin.succ)).mapDomain f := by
        ext ⟨a, b⟩
        rcases Fin.eq_zero_or_eq_succ a with ha | ⟨a', rfl⟩
        · subst ha
          rw [Finsupp.mapDomain_notin_range]
          · by_cases hb : b = 0
            · subst hb; simp [h00]
            · simp [hrow0 b hb, Finsupp.single_apply, Ne.symm hb]
          · rintro ⟨v, hv⟩; simp only [f, Prod.mk.injEq] at hv; exact Fin.succ_ne_zero _ hv.1
        · rcases Fin.eq_zero_or_eq_succ b with hb | ⟨b', rfl⟩
          · subst hb
            rw [Finsupp.mapDomain_notin_range]
            · simp [Fin.succ_ne_zero, hcol0 _ (Fin.succ_ne_zero a')]
            · rintro ⟨v, hv⟩; simp only [f, Prod.mk.injEq] at hv; exact Fin.succ_ne_zero _ hv.2
          · rw [show ((a'.succ, b'.succ) : Fin (n + 1) × Fin (n + 1)) = f (a', b') from rfl,
              Finsupp.mapDomain_apply_of_injective hf]
            have hne : ((0, 0) : Fin (n + 1) × Fin (n + 1)) ≠ f (a', b') := by
              simp only [f, ne_eq, Prod.mk.injEq, not_and]
              intro h; exact absurd h.symm (Fin.succ_ne_zero _)
            simp only [Finsupp.coe_tsub, Pi.sub_apply, AlonTarsiConstants.expOf_apply, Finsupp.single_apply, hne,
              if_false, Nat.sub_zero]
            rfl
      rw [hdm, ← map_pow, hexp, coeff_rename_mapDomain f hf]
      rfl
    · intro v
      by_cases hv : v = (0, 0)
      · subst hv; simp [h00]
      · simp [Finsupp.single_apply, Ne.symm hv]
  · have hk' : k < r := Finset.mem_range.mp hk
    have hh := ((hA.pow k).mul (hB.pow (r - k))).mul (isWeightedHomogeneous_C wRow0 ((r.choose k : ℕ) : ℤ))
    rw [map_natCast] at hh
    refine hh.coeff_eq_zero _ ?_
    rw [hw]; simp; omega

lemma detCoeff_permCols (r : ℕ) (N : Matrix (Fin n) (Fin n) ℕ) (π : Equiv.Perm (Fin n)) :
    AlonTarsiConstants.detCoeff r (N.submatrix id π) = AlonTarsiConstants.sgn π ^ r * AlonTarsiConstants.detCoeff r N := by
  have h : N.submatrix id π = (Nᵀ.submatrix π id)ᵀ := by ext a b; rfl
  rw [h, detCoeff_transpose, AlonTarsiConstants.detCoeff_permRows, detCoeff_transpose]

lemma others_zero {f : Fin n → ℕ} {s : ℕ} (hsum : ∑ c, f c = s) {j : Fin n} (hj : f j = s) (c : Fin n) (hc : c ≠ j) :
    f c = 0 := by
  have := Finset.add_sum_erase univ f (Finset.mem_univ j)
  rw [hsum, hj] at this
  have h0 : ∑ x ∈ univ.erase j, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)

lemma sgn_pow_odd {k : ℕ} (π : Equiv.Perm (Fin k)) {r : ℕ} (hr : Odd r) :
    AlonTarsiConstants.sgn π ^ r = AlonTarsiConstants.sgn π := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [AlonTarsiConstants.sgn, h, hr.neg_one_pow]

/-- **Lemma 7.1 (b).** If `M_ij = p`, then `a_n(M) = (-1)^(i+j) a_(n-1)(M')`. -/
theorem lemma71b {p : ℕ} (hpo : Odd p) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (hrow : ∀ a, ∑ b, M a b = p)
    (hcol : ∀ b, ∑ a, M a b = p) (i j : Fin (n + 1)) (hij : M i j = p) :
    aCoeff p M = (-1) ^ ((i : ℕ) + j) * aCoeff p (M.submatrix i.succAbove j.succAbove) := by
  classical
  set σi : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange i).symm
  set σj : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange j).symm
  set M₁ := M.submatrix σi σj
  have hM1 : AlonTarsiConstants.detCoeff p M₁ =
      AlonTarsiConstants.sgn σi * AlonTarsiConstants.sgn σj * AlonTarsiConstants.detCoeff p M := by
    have : M₁ = (M.submatrix σi id).submatrix id σj := rfl
    rw [this, detCoeff_permCols, AlonTarsiConstants.detCoeff_permRows, sgn_pow_odd _ hpo, sgn_pow_odd _ hpo]
    ring
  have h00 : M₁ 0 0 = p := by simp [M₁, σi, σj, Fin.cycleRange_symm_zero, hij]
  have hrow0 : ∀ b, b ≠ 0 → M₁ 0 b = 0 := by
    intro b hb
    simp only [M₁, submatrix_apply, σi, Fin.cycleRange_symm_zero]
    refine others_zero (hrow i) hij _ ?_
    intro h
    apply hb
    have : σj b = σj 0 := by simp [σj, Fin.cycleRange_symm_zero, h]
    exact σj.injective this
  have hcol0 : ∀ a, a ≠ 0 → M₁ a 0 = 0 := by
    intro a ha
    simp only [M₁, submatrix_apply, σj, Fin.cycleRange_symm_zero]
    refine others_zero (f := fun a => M a j) (hcol j) hij _ ?_
    intro h
    apply ha
    have : σi a = σi 0 := by simp [σi, Fin.cycleRange_symm_zero, h]
    exact σi.injective this
  have hsub : M₁.submatrix Fin.succ Fin.succ = M.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [M₁, σi, σj, Fin.cycleRange_symm_succ]
  have hcorner := detCoeff_corner p M₁ h00 hrow0 hcol0
  rw [hsub, hM1] at hcorner
  have hsi : AlonTarsiConstants.sgn σi = (-1) ^ (i : ℕ) := by
    simp [AlonTarsiConstants.sgn, σi, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  have hsj : AlonTarsiConstants.sgn σj = (-1) ^ (j : ℕ) := by
    simp [AlonTarsiConstants.sgn, σj, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  rw [hsi, hsj] at hcorner
  rw [aCoeff, aCoeff, ← hcorner, pow_add]
  have h2 : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc AlonTarsiConstants.detCoeff p M
      = ((-1) ^ (i : ℕ) * (-1) ^ (i : ℕ)) * ((-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) * AlonTarsiConstants.detCoeff p M := by
        rw [h2, h2]; ring
    _ = (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * ((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * AlonTarsiConstants.detCoeff p M) := by
        ring

end AlonTarsiFourP
