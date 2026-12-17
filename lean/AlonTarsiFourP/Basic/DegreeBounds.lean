/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.RankOneDeterminant

/-!
# Degree bounds in a variable of the coefficient ring

For polynomials over a polynomial ring, `DegLE b n P` says that every coefficient of `P` has degree at most `n` in
the variable `b`. The bound is additive under products (`DegLE.mul`), hence `DegLE b (n·k) P^k`, and a determinant of
a rank-one perturbation by `C(X_b)` of a matrix of degree `0` has degree at most `1` (`DegLE.det_add_C_smul`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {σ τ : Type*} [DecidableEq τ]

/-- Every coefficient of `P` has degree at most `n` in the variable `b`. -/
def DegLE (b : τ) (n : ℕ) (P : MvPolynomial σ (MvPolynomial τ ℤ)) : Prop := ∀ m, degreeOf b (P.coeff m) ≤ n

namespace DegLE

variable {b : τ}

lemma mono {n n' : ℕ} {P : MvPolynomial σ (MvPolynomial τ ℤ)} (h : DegLE b n P) (hn : n ≤ n') : DegLE b n' P :=
  fun m => (h m).trans hn

lemma zero (n : ℕ) : DegLE b n (0 : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by simp

lemma add {n : ℕ} {P Q : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : DegLE b n P) (hQ : DegLE b n Q) :
    DegLE b n (P + Q) := fun m => by
  rw [MvPolynomial.coeff_add]; exact (degreeOf_add_le _ _ _).trans (max_le (hP m) (hQ m))

lemma neg {n : ℕ} {P : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : DegLE b n P) : DegLE b n (-P) := fun m => by
  rw [MvPolynomial.coeff_neg, degreeOf_neg]; exact hP m

lemma sum {n : ℕ} {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ (MvPolynomial τ ℤ)}
    (h : ∀ i ∈ s, DegLE b n (P i)) : DegLE b n (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mul [DecidableEq σ] {n n' : ℕ} {P Q : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : DegLE b n P)
    (hQ : DegLE b n' Q) : DegLE b (n + n') (P * Q) := fun m => by
  rw [coeff_mul]
  refine (Finset.sum_induction _ (fun x => degreeOf b x ≤ n + n') (fun x y hx hy =>
    (degreeOf_add_le _ _ _).trans (max_le hx hy)) (by simp) fun x _ => ?_)
  exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hP _) (hQ _))

lemma prod [DecidableEq σ] {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ (MvPolynomial τ ℤ)} {n : ι → ℕ}
    (h : ∀ i ∈ s, DegLE b (n i) (P i)) : DegLE b (∑ i ∈ s, n i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.prod_empty, Finset.sum_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma pow [DecidableEq σ] {n : ℕ} {P : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : DegLE b n P) (k : ℕ) :
    DegLE b (k * n) (P ^ k) := by
  have := prod (Finset.range k) (P := fun _ => P) (n := fun _ => n) (fun _ _ => hP)
  simpa [Finset.prod_const, Finset.sum_const] using this

lemma intCast [DecidableEq σ] (z : ℤ) : DegLE b 0 (z : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by
  rw [show ((z : MvPolynomial σ (MvPolynomial τ ℤ))) = C ((z : MvPolynomial τ ℤ)) from
    (map_intCast (C : MvPolynomial τ ℤ →+* MvPolynomial σ (MvPolynomial τ ℤ)) z).symm, coeff_C]
  split_ifs
  · rw [show ((z : MvPolynomial τ ℤ)) = C z from (map_intCast (C : ℤ →+* MvPolynomial τ ℤ) z).symm, degreeOf_C]
  · simp

lemma det [DecidableEq σ] {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (MvPolynomial σ (MvPolynomial τ ℤ))}
    (h : ∀ i j, DegLE b 0 (M i j)) : DegLE b 0 M.det := by
  rw [Matrix.det_apply]
  refine sum _ fun σ' _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (intCast (b := b) (σ := σ) ((Equiv.Perm.sign σ' : ℤˣ) : ℤ)).mul
    (prod univ (n := fun _ => 0) fun i _ => h (σ' i) i)
  simpa using this

lemma C_X [DecidableEq σ] : DegLE b 1 (C (X b) : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by
  rw [coeff_C]
  split_ifs
  · rw [degreeOf_X]; split_ifs <;> simp
  · simp

/-- A rank-one perturbation by `C(X_b)` of a matrix of degree `0` has a determinant of degree at most `1`. -/
lemma det_add_C_smul [DecidableEq σ] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (MvPolynomial σ (MvPolynomial τ ℤ))} {u v : n → MvPolynomial σ (MvPolynomial τ ℤ)}
    (hA : ∀ i j, DegLE b 0 (A i j)) (hu : ∀ i, DegLE b 0 (u i)) (hv : ∀ j, DegLE b 0 (v j)) :
    DegLE b 1 (A + (C (X b) : MvPolynomial σ (MvPolynomial τ ℤ)) • vecMulVec u v).det := by
  rw [det_add_smul_vecMulVec]
  refine ((det hA).mono (Nat.zero_le 1)).add ?_
  have h1 : DegLE b 1 ((C (X b) : MvPolynomial σ (MvPolynomial τ ℤ)) * ∑ r, u r * (A.updateRow r v).det) := by
    have := C_X (b := b) (σ := σ) |>.mul (sum univ fun r _ => (hu r).mul (det (M := A.updateRow r v) fun i j => by
      by_cases hi : i = r
      · subst hi; simpa using hv j
      · rw [updateRow_ne hi]; exact hA i j))
    simpa using this
  exact h1

end DegLE

end AlonTarsiFourP
