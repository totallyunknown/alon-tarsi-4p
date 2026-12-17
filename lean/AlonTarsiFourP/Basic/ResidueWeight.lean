/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Defs
import AlonTarsiTwoP.Defs

/-!
# The residue weight and the four-colour sum

This file fixes the objects of Section 1.2 of the paper that enter the statement of Theorem 1.1.

* `aCoeff p M = [Y^M] det(Y)^p` for an `n × n` matrix `M` of nonnegative integers (the weight `a(M)`, and `a_n(M)` of
  Section 7), in the notation `detCoeff` of the copied library `AlonTarsiConstants`.
* `InV p W`: the `4 × 4` matrix `W` over `𝔽_p` has all row and column sums zero (the space `V`).
* `lifts p W`: the `4 × 4` matrices `M` of nonnegative integers with all row and column sums `p`, not of the form
  `p P` for a permutation matrix `P`, that reduce to `W` modulo `p`.
* `resWeight p W = A(W) = ∑_M a(M)/p mod p`, the sum over `lifts p W`.
* `colourSum p u = 𝒞(u)`, the sum of `A(W_0) A(W_1) A(W_2) A(W_3)` over the quadruples in `V^4` with
  `W_0 + W_1 + W_2 + W_3 = 0` and `u_0 W_0 + u_1 W_1 + u_2 W_2 + u_3 W_3 = 0`.
* `cp p = ∑_{x,y,z ∈ 𝔽_p} 𝒞(0, x, y, z)`, equation (1.1).
* `MainCongruence p`: the statement of Theorem 1.1 at `p`, with `D n = G_n(J_n)` of `Basic/Defs.lean`.
* `D_eq_twoP`: `D n` agrees with `AlonTarsiTwoP.D n`, the coefficient of `∏ x_ij` in `det(X)^n` of the copied library
  `AlonTarsiTwoP`, for which Janssen's identity is formalised.

In `resWeight` the quotient `a(M)/p` is integer division; `p` divides `a(M)` for every lift (`p_dvd_aCoeff` in
`Weights.lean`), so this is the exact quotient of the paper.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

/-- `a_n(M) = [Y^M] det(Y)^p`: the coefficient of `∏_{i,j} y_ij ^ M_ij` in the `p`-th power of the determinant of the
generic `n × n` matrix. -/
noncomputable def aCoeff (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : ℤ :=
  AlonTarsiConstants.detCoeff p M

/-- `M = p P` for a permutation matrix `P`. -/
def IsPermScale (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, M i j = if σ i = j then p else 0

/-- The space `V`: the `4 × 4` matrices over `𝔽_p` with all row and column sums zero. -/
def InV (p : ℕ) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) : Prop :=
  (∀ i, ∑ j, W i j = 0) ∧ ∀ j, ∑ i, W i j = 0

/-- The matrices of nonnegative integers with entries at most `p`, as a finite set. -/
noncomputable def boxMatrices (p n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  (univ : Finset (Fin n → Fin n → Fin (p + 1))).image fun f => Matrix.of fun i j => (f i j : ℕ)

/-- The lifts of `W`: the `n × n` matrices `M` of nonnegative integers with all row and column sums `p`, not of the
form `p P`, with `M ≡ W` modulo `p`. -/
noncomputable def lifts (p : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin n) (ZMod p)) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  (boxMatrices p n).filter fun M => ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p) ∧ ¬ IsPermScale p M ∧ ∀ i j, ((M i j : ℕ) : ZMod p) = W i j

/-- The residue weight `A(W) = ∑_M a(M)/p mod p`, the sum over the lifts `M` of `W` (Section 1.2). -/
noncomputable def resWeight (p : ℕ) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) : ZMod p :=
  ∑ M ∈ lifts p W, (((aCoeff p M) / (p : ℤ) : ℤ) : ZMod p)

/-- The four-colour sum `𝒞(u) = ∑ A(W_0) A(W_1) A(W_2) A(W_3)`, over the quadruples in `V^4` with `∑_i W_i = 0` and
`∑_i u_i W_i = 0` (Section 1.2). -/
noncomputable def colourSum (p : ℕ) [Fact p.Prime] (u : Fin 4 → ZMod p) : ZMod p :=
  ∑ W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p),
    if (∀ i, InV p (W i)) ∧ ∑ i, W i = 0 ∧ ∑ i, u i • W i = 0 then ∏ i, resWeight p (W i) else 0

/-- The residue `c_p = ∑_{x,y,z ∈ 𝔽_p} 𝒞(0, x, y, z)`, equation (1.1). -/
noncomputable def cp (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, x, y, z]

/-- The statement of Theorem 1.1 at the prime `p`: `p^17` divides `D_{4p}`, and `D_{4p}/p^17 ≡ 864 c_p` modulo `p`. -/
def MainCongruence (p : ℕ) [Fact p.Prime] : Prop :=
  (p : ℤ) ^ 17 ∣ D (4 * p) ∧ (((D (4 * p) / (p : ℤ) ^ 17 : ℤ)) : ZMod p) = 864 * cp p

/-- `D_n = G_n(J_n)` of `Basic/Defs.lean` is the number `D_n` of the copied library `AlonTarsiTwoP`. -/
lemma D_eq_twoP (n : ℕ) : D n = AlonTarsiTwoP.D n := by
  rw [AlonTarsiTwoP.D_eq_detCoeff, D, G]
  have h1 : tableFactorial (constTable n 1) = 1 := by simp [tableFactorial, constTable]
  rw [h1, Nat.cast_one, one_mul]
  rfl

end AlonTarsiFourP
