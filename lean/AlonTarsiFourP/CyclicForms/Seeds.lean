/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Statements

/-!
# Circulants and seeds (equation (3.1))

* **Equation (3.1)** (`det_circ_eq`, `circDet`): over a commutative ring `S` of characteristic `p`, the circulant
  `C(x)_ij = x_(j-i)` of a seed `x` has `det C(x) = x̄^p`. For integral seeds this is `det C(x) ≡ x̄^p (mod p)`
  (`det_circ_int_modEq`).

## Proof

The paper diagonalises circulants over `ℚ(ζ)`. Here: in the universal case `S = 𝔽_p[x]`, write `C(x) = x̄ + N` with
`N = ∑_d x_d (Σ^d - 1)`, `Σ` the cyclic shift. In `𝔽_p[x][T]` one has `(∑_d x_d (T^d - 1))^p = ∑_d x_d^p (T^(dp) - 1)`,
and `Σ^p = 1`, so `N^p = 0`. Over the domain `𝔽_p[x]` the characteristic polynomial of a nilpotent matrix is `X^p`
(Mathlib), and evaluating it at `-x̄` gives `det C(x) = x̄^p`. The general case follows by a ring homomorphism.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

section CircDet

open Fin.CommRing

variable {p : ℕ} [NeZero p]

/-- The cyclic shift `Σ_ij = [j - i = 1]`. -/
def shiftM (R : Type*) [CommRing R] (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j => if j - i = 1 then 1 else 0

lemma shiftM_pow (R : Type*) [CommRing R] (n : ℕ) :
    shiftM R p ^ n = Matrix.of fun i j => if j - i = (n : Fin p) then 1 else 0 := by
  induction n with
  | zero =>
    ext i j
    simp only [pow_zero, Nat.cast_zero, sub_eq_zero, one_apply, of_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  | succ n ih =>
    ext i j
    rw [pow_succ, ih, Matrix.mul_apply]
    rw [sum_eq_single (j - 1)]
    · simp only [shiftM, of_apply, sub_sub_cancel, if_true, mul_one]
      congr 1
      apply propext
      push_cast
      constructor
      · intro h; rw [← h]; ring
      · intro h; rw [sub_right_comm, h]; ring
    · intro k _ hk
      simp only [shiftM, of_apply]
      have : ¬ (j - k = 1) := by intro h; apply hk; rw [← h]; ring
      rw [if_neg this, mul_zero]
    · simp

lemma shiftM_pow_p (R : Type*) [CommRing R] : shiftM R p ^ p = 1 := by
  rw [shiftM_pow]
  ext i j
  simp only [Fin.natCast_self, sub_eq_zero, one_apply, of_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The universal circulant `C(x)` over `𝔽_p[x]`. -/
noncomputable def univCirc (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p) (ZMod p)) :=
  Matrix.of fun i j => X (j - i)

lemma univCirc_eq : univCirc p = ∑ d : Fin p, (X d : MvPolynomial (Fin p) (ZMod p)) • shiftM _ p ^ (d : ℕ) := by
  refine Matrix.ext fun i j => ?_
  simp only [univCirc, of_apply, shiftM_pow, Fin.cast_val_eq_self, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, of_apply]
  rw [sum_ite_eq]; simp

lemma univCirc_sub_isNilpotent [Fact p.Prime] :
    IsNilpotent (univCirc p - (∑ d : Fin p, (X d : MvPolynomial (Fin p) (ZMod p))) • (1 : Matrix _ _ _)) := by
  set R0 := MvPolynomial (Fin p) (ZMod p)
  let f : Polynomial R0 := ∑ d : Fin p, Polynomial.C (X d) * (Polynomial.X ^ (d : ℕ) - 1)
  have hN : univCirc p - (∑ d : Fin p, (X d : R0)) • (1 : Matrix _ _ _) = Polynomial.aeval (shiftM R0 p) f := by
    simp only [f, map_sum, map_mul, Polynomial.aeval_C, map_sub, map_pow, Polynomial.aeval_X, map_one,
      Algebra.algebraMap_eq_smul_one, univCirc_eq, sum_smul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [smul_one_mul, smul_sub]
  refine ⟨p, ?_⟩
  rw [hN, ← map_pow]
  have hf : f ^ p = ∑ d : Fin p, Polynomial.C (X d ^ p) * ((Polynomial.X ^ p) ^ (d : ℕ) - 1) := by
    simp only [f]
    rw [sum_pow_char]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_pow, sub_pow_char, one_pow, ← pow_mul, ← pow_mul, map_pow]
    ring
  rw [hf]
  simp [shiftM_pow_p]

lemma det_univCirc [Fact p.Prime] : (univCirc p).det = (∑ d : Fin p, (X d : MvPolynomial (Fin p) (ZMod p))) ^ p := by
  set R0 := MvPolynomial (Fin p) (ZMod p)
  set a : R0 := ∑ d : Fin p, X d
  set N := univCirc p - a • (1 : Matrix (Fin p) (Fin p) R0)
  have hchar : N.charpoly = Polynomial.X ^ p := by
    have := (isNilpotent_charpoly_sub_pow_of_isNilpotent (univCirc_sub_isNilpotent (p := p))).eq_zero
    rw [Fintype.card_fin, sub_eq_zero] at this
    exact this
  have h1 := eval_charpoly N (-a)
  rw [hchar, Polynomial.eval_pow, Polynomial.eval_X] at h1
  have h2 : Matrix.scalar (Fin p) (-a) - N = -univCirc p := by
    simp only [N, Matrix.scalar_apply, ← smul_one_eq_diagonal]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [h2, det_neg, Fintype.card_fin, neg_pow] at h1
  have hu : IsUnit ((-1 : R0) ^ p) := (isUnit_neg_one (α := R0)).pow p
  exact (hu.mul_left_cancel h1).symm

/-- **Equation (3.1).** Over a commutative ring of characteristic `p`, `det C(x) = x̄^p` for every seed `x`. -/
theorem det_circ_eq [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : Fin p → S) :
    (Matrix.of fun i j : Fin p => x (j - i)).det = (∑ j, x j) ^ p := by
  let φ : MvPolynomial (Fin p) (ZMod p) →+* S := eval₂Hom (ZMod.castHom (dvd_refl p) S) x
  have h := congrArg φ det_univCirc
  rw [RingHom.map_det, map_pow, map_sum] at h
  convert h using 2
  · ext i j; simp [φ, univCirc]
  · simp [φ]

/-- **Equation (3.1)** for integral seeds: `det C(x) ≡ x̄^p (mod p)`. -/
theorem det_circ_int_modEq [Fact p.Prime] (x : Fin p → ℤ) :
    (Matrix.of fun i j : Fin p => x (j - i)).det ≡ (∑ j, x j) ^ p [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_sum]
  have h := RingHom.map_det (Int.castRingHom (ZMod p)) (Matrix.of fun i j : Fin p => x (j - i))
  rw [show (((Matrix.of fun i j : Fin p => x (j - i)).det : ℤ) : ZMod p) = _ from h, ← det_circ_eq]
  rfl

end CircDet

/-- **Equation (3.1)** in the form of `CircDetStatement`. -/
theorem circDet (p : ℕ) : CircDetStatement p := by
  intro hpr S _ _ x
  have : Fact p.Prime := ⟨hpr⟩
  have : NeZero p := ⟨hpr.ne_zero⟩
  exact det_circ_eq x

end AlonTarsiFourP
