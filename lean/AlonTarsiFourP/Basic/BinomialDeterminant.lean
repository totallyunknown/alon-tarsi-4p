/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Vandermonde

/-!
# A binomial determinant

Two determinant identities used in the proof of Proposition 6.5:

* `coeff_altShift`: for `c : Fin 4 → R` and `a : Fin 4 → ℕ` with `∑_i a_i = N + 6`,
  `[t^N] ∑_σ sgn(σ) ∏_i (t + c_i)^(a_(σ i)) = det(binom(a_i, j)) Δ(c)`.
* `twelve_mul_binomDet`: `12 det(binom(a_i, j)) = Δ(a)`.
-/

namespace AlonTarsiFourP

open Finset Polynomial

/-- `det(binom(a_i, j))_(i, j < 4)` as an integer. -/
def binomDet (a : Fin 4 → ℕ) : ℤ := (Matrix.of fun i j : Fin 4 => ((a i).choose j : ℤ)).det

/-- The column-permuted binomial determinant `det(binom(a_i, k_j))`. -/
def binomDetAt (a k : Fin 4 → ℕ) : ℤ := (Matrix.of fun i j : Fin 4 => ((a i).choose (k j) : ℤ)).det

variable {R : Type*} [CommRing R]

lemma add_pow_range (c : R) (n M : ℕ) (hn : n < M) :
    (X + C c : R[X]) ^ n = ∑ k ∈ range M, C (c ^ k * (n.choose k : R)) * X ^ (n - k) := by
  rw [add_comm, add_pow, ← Finset.sum_range_add_sum_Ico _ (show n + 1 ≤ M by omega)]
  rw [Finset.sum_eq_zero (s := Ico (n + 1) M) (fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]; simp), add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring

lemma binomDetAt_eq_zero {a k : Fin 4 → ℕ} (hk : ¬ Function.Injective k) : binomDetAt a k = 0 := by
  simp only [Function.Injective, not_forall] at hk
  obtain ⟨i, j, hij, hne⟩ := hk
  exact Matrix.det_zero_of_column_eq hne fun x => by simp [hij]

lemma binomDetAt_perm (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) :
    binomDetAt a (fun i => (π i : ℕ)) = (Equiv.Perm.sign π : ℤ) * binomDet a := by
  rw [binomDetAt, binomDet]
  have := Matrix.det_permute' π (Matrix.of fun i j : Fin 4 => ((a i).choose j : ℤ))
  push_cast at this
  rw [← this]
  rfl

lemma binomDetAt_eq_sum (a k : Fin 4 → ℕ) :
    (binomDetAt a k : ℤ) = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * ∏ i, ((a (σ i)).choose (k i) : ℤ) := by
  rw [binomDetAt, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp

/-- An injective `k : Fin 4 → ℕ` with sum `6` is a permutation of `0, 1, 2, 3`. -/
lemma exists_perm_of_sum {k : Fin 4 → ℕ} (hk : Function.Injective k) (hs : ∑ i, k i = 6) :
    ∃ π : Equiv.Perm (Fin 4), (fun i => (π i : ℕ)) = k := by
  rw [Fin.sum_univ_four] at hs
  have h01 : k 0 ≠ k 1 := fun h => by simpa using hk h
  have h02 : k 0 ≠ k 2 := fun h => by simpa using hk h
  have h03 : k 0 ≠ k 3 := fun h => by simpa using hk h
  have h12 : k 1 ≠ k 2 := fun h => by simpa using hk h
  have h13 : k 1 ≠ k 3 := fun h => by simpa using hk h
  have h23 : k 2 ≠ k 3 := fun h => by simpa using hk h
  have hlt : ∀ i, k i < 4 := by
    intro i
    fin_cases i <;> simp <;> omega
  let k' : Fin 4 → Fin 4 := fun i => ⟨k i, hlt i⟩
  have hinj : Function.Injective k' := fun i j h => hk (by simpa [k'] using congrArg Fin.val h)
  refine ⟨Equiv.ofBijective k' (Finite.injective_iff_bijective.mp hinj), ?_⟩
  funext i
  rfl

lemma sum_perm_val (π : Equiv.Perm (Fin 4)) : ∑ i, (π i : ℕ) = 6 := by
  rw [Equiv.sum_comp π (fun i : Fin 4 => (i : ℕ))]
  simp [Fin.sum_univ_four]

/-- **The shifted alternant.** For `∑_i a_i = N + 6`,
`[t^N] ∑_σ sgn(σ) ∏_i (t + c_i)^(a_(σ i)) = det(binom(a_i, j)) Δ(c)`. -/
theorem coeff_altShift (c : Fin 4 → R) (a : Fin 4 → ℕ) (N : ℕ) (ha : ∑ i, a i = N + 6) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : R[X]) * ∏ i, (X + C (c i)) ^ (a (σ i))).coeff N =
      (binomDet a : R) * vdm c := by
  classical
  set M := N + 7 with hM
  have hlt : ∀ σ : Equiv.Perm (Fin 4), ∀ i, a (σ i) < M := by
    intro σ i
    have : a (σ i) ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  set P := Fintype.piFinset fun _ : Fin 4 => range M
  -- expand each product
  have hexp : ∀ σ : Equiv.Perm (Fin 4), (∏ i, (X + C (c i)) ^ (a (σ i)) : R[X]).coeff N =
      ∑ k ∈ P, if ∑ i, k i = 6 then (∏ i, c i ^ k i) * ∏ i, (((a (σ i)).choose (k i) : ℕ) : R) else 0 := by
    intro σ
    simp_rw [add_pow_range _ _ _ (hlt σ _)]
    rw [Finset.prod_univ_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
    rw [Finset.prod_mul_distrib]
    by_cases hle : ∀ i, k i ≤ a (σ i)
    · have hsum : ∑ i, (a (σ i) - k i) + ∑ i, k i = N + 6 := by
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)]
        rw [Equiv.sum_comp σ a, ha]
      by_cases h6 : ∑ i, k i = 6
      · rw [if_pos (by omega), if_pos h6]
      · rw [if_neg (by omega), if_neg h6]
    · push Not at hle
      obtain ⟨i, hi⟩ := hle
      have h0 : ∏ i, (((a (σ i)).choose (k i) : ℕ) : R) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])
      rw [h0, mul_zero]
      split_ifs <;> rfl
  rw [finsetSum_coeff]
  simp_rw [← Polynomial.C_eq_intCast, coeff_C_mul, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- collect the sign sum into `binomDetAt`
  have hcoll : ∀ k ∈ P, ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : R) *
      (if ∑ i, k i = 6 then (∏ i, c i ^ k i) * ∏ i, (((a (σ i)).choose (k i) : ℕ) : R) else 0) =
      if ∑ i, k i = 6 then (∏ i, c i ^ k i) * (binomDetAt a k : R) else 0 := by
    intro k _
    split_ifs
    · rw [binomDetAt_eq_sum, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      push_cast
      ring
    · simp
  rw [Finset.sum_congr rfl hcoll, ← Finset.sum_filter]
  -- only permutations contribute
  set F : Equiv.Perm (Fin 4) → (Fin 4 → ℕ) := fun π i => (π i : ℕ)
  have hFinj : Function.Injective F := fun π π' h => Equiv.ext fun i => Fin.ext (congrFun h i)
  have hsub : (univ : Finset (Equiv.Perm (Fin 4))).image F ⊆ P.filter fun k => ∑ i, k i = 6 := by
    intro k hk
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, sum_perm_val π⟩
    simp only [F, mem_range]
    have := (π i).isLt
    omega
  rw [← Finset.sum_subset hsub (fun k hk hk' => by
    rw [Finset.mem_filter] at hk
    by_cases hinj : Function.Injective k
    · obtain ⟨π, hπ⟩ := exists_perm_of_sum hinj hk.2
      exact absurd (Finset.mem_image.mpr ⟨π, Finset.mem_univ _, hπ⟩) hk'
    · rw [binomDetAt_eq_zero hinj, Int.cast_zero, mul_zero])]
  rw [Finset.sum_image fun π _ π' _ h => hFinj h]
  simp_rw [F, binomDetAt_perm]
  rw [vdm_eq_det, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  push_cast
  ring

/-- `12 det(binom(a_i, j)) = Δ(a)`, with `12 = 0! 1! 2! 3!`. -/
theorem twelve_mul_binomDet (a : Fin 4 → ℕ) : 12 * binomDet a = vdm fun i => (a i : ℤ) := by
  rw [vdm_eq_det, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (a i : ℤ))
    (fun i => descPochhammer ℤ i) (fun i => descPochhammer_natDegree ℤ i) (fun i => monic_descPochhammer ℤ i)]
  have h := Matrix.det_mul_row (fun i : Fin 4 => ((Nat.factorial (i : ℕ)) : ℤ))
    (Matrix.of fun i j : Fin 4 => ((a i).choose j : ℤ))
  have h12 : ∏ i : Fin 4, ((Nat.factorial (i : ℕ)) : ℤ) = 12 := by
    simp [Fin.prod_univ_four, Nat.factorial]
  rw [h12] at h
  rw [binomDet, ← h]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [descPochhammer_eval_eq_descFactorial ℤ _ _, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

end AlonTarsiFourP
