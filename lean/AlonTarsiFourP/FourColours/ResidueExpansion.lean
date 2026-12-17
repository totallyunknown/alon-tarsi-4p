/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ReducedPower

/-!
# The residue expansion of `ℱ` and `ℱ^2 = 0` (Section 6.2, Step 2)

Since the phases have vanishing `p`-th powers, `E(t r_e)^k = E(k t r_e)`, so `V^M = Y^W ∏_e E(t W_e r_e)` with
`W = M mod p`, and
`ℱ(t) = ∑_W A(W) Y^W ∏_e E(t W_e r_e)` (`calF_expand`).
The terms multiply like the group elements (`termW_mul`), so Lemma 6.1 gives `ℱ(t)^2 = 0` (`calF_sq`).
-/

namespace AlonTarsiFourP

open Finset Polynomial AlonTarsiConstants

variable {p : ℕ} [hp : Fact p.Prime]

/-- `Y^W = ∏_e Y_e^(W_e)`. -/
noncomputable def gYW (W : Matrix (Fin 4) (Fin 4) (ZMod p)) : GA p := ∏ e : Fin 4 × Fin 4, gY e ^ (W e.1 e.2).val

/-- The term `Y^W ∏_e E(t W_e r_e)`. -/
noncomputable def termW (W : Matrix (Fin 4) (Fin 4) (ZMod p)) : Polynomial (GA p) :=
  C (gYW W) * ∏ e : Fin 4 × Fin 4, expSeries p (algebraMap (ZMod p) (GA p) (W e.1 e.2) * gPh e)

lemma gY_pow_mod (e : Fin 4 × Fin 4) (n : ℕ) : (gY e : GA p) ^ n = gY e ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, gY_pow, one_pow, one_mul]

lemma expSeries_pow_nat {R : Type*} [CommRing R] [Algebra (ZMod p) R] {c : R} (hc : c ^ p = 0) (k : ℕ) :
    expSeries p c ^ k = expSeries p ((k : R) * c) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, expSeries_zero]
  | succ k ih =>
    rw [pow_succ, ih, show expSeries p c = expSeries p (1 * c) by rw [one_mul], expSeries_mul_nil hc,
      Nat.cast_succ]

lemma Vser_pow_nat (e : Fin 4 × Fin 4) (n : ℕ) :
    (Vser e : Polynomial (GA p)) ^ n =
      C (gY e ^ ((n : ZMod p).val)) * expSeries p (algebraMap (ZMod p) (GA p) (n : ZMod p) * gPh e) := by
  rw [Vser, mul_pow, ← C_pow, expSeries_pow_nat (gPh_pow e), ZMod.val_natCast, ← gY_pow_mod, map_natCast]

lemma prod_Vser_pow (M : Matrix (Fin 4) (Fin 4) ℕ) :
    ∏ e : Fin 4 × Fin 4, (Vser e : Polynomial (GA p)) ^ M e.1 e.2 = termW (castMat p M) := by
  simp_rw [Vser_pow_nat]
  rw [Finset.prod_mul_distrib, ← map_prod, termW, gYW]
  rfl

/-- **The residue expansion.** `ℱ(t) = ∑_W A(W) Y^W ∏_e E(t W_e r_e)`. -/
theorem calF_expand :
    calF p = ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), C (algebraMap (ZMod p) (GA p) (resWeight p W)) * termW W := by
  classical
  rw [calF, XiZ, map_sum]
  have hterm : ∀ M ∈ xiSet p, MvPolynomial.aeval (fun e => (Vser e : Polynomial (GA p)))
      (MvPolynomial.monomial (expOf M) (aCoeff p M / p)) =
      C (algebraMap (ZMod p) (GA p) (((aCoeff p M / p : ℤ)) : ZMod p)) * termW (castMat p M) := by
    intro M _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [expOf_apply]
    rw [prod_Vser_pow]
    congr 1
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise (xiSet p) (fun M => castMat p M)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [resWeight, lifts_eq_filter, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr (by ext M; simp [xiSet]) fun M hM => ?_
  rw [(Finset.mem_filter.mp hM).2]

lemma gYW_mul (W W' : Matrix (Fin 4) (Fin 4) (ZMod p)) : (gYW W : GA p) * gYW W' = gYW (W + W') := by
  rw [gYW, gYW, gYW, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← pow_add, gY_pow_mod e (_ + _), Matrix.add_apply, ZMod.val_add]

lemma termW_mul (W W' : Matrix (Fin 4) (Fin 4) (ZMod p)) : (termW W : Polynomial (GA p)) * termW W' = termW (W + W') := by
  rw [termW, termW, termW, mul_mul_mul_comm, ← C_mul, gYW_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [expSeries_mul_nil (gPh_pow e), ← map_add, Matrix.add_apply]

/-- **`ℱ(t)^2 = 0`**, from Lemma 6.1. -/
theorem calF_sq (hsq : SquareZero p) : calF p ^ 2 = 0 := by
  classical
  calc calF p ^ 2 = ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), ∑ W' : Matrix (Fin 4) (Fin 4) (ZMod p),
        C (algebraMap (ZMod p) (GA p) (resWeight p W * resWeight p W')) * termW (W + W') := by
        rw [sq, calF_expand, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun W' _ => ?_
        rw [mul_mul_mul_comm, ← C_mul, ← map_mul, termW_mul]
    _ = ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), ∑ S : Matrix (Fin 4) (Fin 4) (ZMod p),
        C (algebraMap (ZMod p) (GA p) (resWeight p W * resWeight p (S - W))) * termW S := by
        refine Finset.sum_congr rfl fun W _ => ?_
        exact Fintype.sum_equiv (Equiv.addLeft W) _ _ (fun W' => by simp)
    _ = ∑ S : Matrix (Fin 4) (Fin 4) (ZMod p), ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p),
        C (algebraMap (ZMod p) (GA p) (resWeight p W * resWeight p (S - W))) * termW S := Finset.sum_comm
    _ = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [← Finset.sum_mul, ← map_sum, ← map_sum]
      have h2 : ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), resWeight p W * resWeight p (S - W) = 0 := by
        by_cases hS : InV p S
        · rw [← hsq S hS]
          refine Finset.sum_congr rfl fun W _ => ?_
          split_ifs with hW
          · rfl
          · rw [resWeight_eq_zero_of_not_InV hW, zero_mul]
        · refine Finset.sum_eq_zero fun W _ => ?_
          by_cases hW : InV p W
          · by_cases hW' : InV p (S - W)
            · exact absurd (by simpa using InV_add hW hW') hS
            · rw [resWeight_eq_zero_of_not_InV hW', mul_zero]
          · rw [resWeight_eq_zero_of_not_InV hW, zero_mul]
      rw [h2, map_zero, map_zero, zero_mul]

end AlonTarsiFourP
