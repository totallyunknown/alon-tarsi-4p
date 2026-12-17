/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.AlternatingFunctionalModP

/-!
# The binomial entries (Prop. 3.11, Step 2)

* `choose_mul_descFactorial`: `binom(N, M - k) (N - M + k)^(k falling) = binom(N, M) M^(k falling)`.
* `binom_entry`: `binom(dp, ip - k) ∏_(u<k) ((d-i)p + u + 1) = binom(dp, ip) · ip · ∏_(u<k-1) (ip - u - 1)`, i.e.
  `binom(dp, ip - k) = p i binom(dp, ip) f_k(ip)` with
  `f_k(X) = ∏_(u=1)^(k-1) (X - u) / ∏_(u=1)^k (dp + u - X)`.
* `Rpoly`, `Spoly`: the numerator and denominator of `f_k` as polynomials, and the identity
  `R_k = (-1)^(k-1) (k - X) S_k` modulo `p` (`Rpoly_eq_mod`).
-/

namespace AlonTarsiFourP

open Finset Polynomial
open scoped Nat

lemma choose_mul_descFactorial {N M k : ℕ} (hk : k ≤ M) (hM : M ≤ N) :
    N.choose (M - k) * (N - M + k).descFactorial k = N.choose M * M.descFactorial k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show M - k ≤ N by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hM
  have h3 := Nat.factorial_mul_descFactorial (show k ≤ N - M + k by omega)
  have h4 := Nat.factorial_mul_descFactorial hk
  rw [show N - (M - k) = N - M + k by omega] at h1
  rw [show N - M + k - k = N - M by omega] at h3
  rw [← h3] at h1
  rw [← h4] at h2
  have hpos : 0 < (M - k)! * (N - M)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc N.choose (M - k) * (N - M + k).descFactorial k * ((M - k)! * (N - M)!)
      = N.choose (M - k) * (M - k)! * ((N - M)! * (N - M + k).descFactorial k) := by ring
    _ = N.choose M * ((M - k)! * M.descFactorial k) * (N - M)! := by rw [h1, h2]
    _ = N.choose M * M.descFactorial k * ((M - k)! * (N - M)!) := by ring

lemma descFactorial_reflect (n k : ℕ) : (n + k).descFactorial k = ∏ u ∈ range k, (n + u + 1) := by
  rw [Nat.descFactorial_eq_prod_range]
  rw [← prod_range_reflect]
  refine prod_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  omega

lemma descFactorial_succ_eq (M k : ℕ) (hk : 1 ≤ k) (hM : k ≤ M) :
    M.descFactorial k = M * ∏ u ∈ range (k - 1), (M - u - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.descFactorial_eq_prod_range, prod_range_succ', Nat.add_sub_cancel, Nat.sub_zero, mul_comm]
  refine congrArg _ (prod_congr rfl fun u _ => ?_)
  omega

/-- **The binomial entries.** -/
theorem binom_entry {d p i k : ℕ} (hi : i ≤ d) (hk1 : 1 ≤ k) (hk : k ≤ i * p) :
    (d * p).choose (i * p - k) * ∏ u ∈ range k, ((d - i) * p + u + 1) =
      (d * p).choose (i * p) * (i * p) * ∏ u ∈ range (k - 1), (i * p - u - 1) := by
  have hip : i * p ≤ d * p := Nat.mul_le_mul_right _ hi
  have h := choose_mul_descFactorial hk hip
  rw [show d * p - i * p = (d - i) * p by rw [Nat.sub_mul], descFactorial_reflect,
    descFactorial_succ_eq _ _ hk1 hk] at h
  rw [h]; ring

variable {R : Type*} [CommRing R]

/-- `S_k(X) = ∏_(u<k-1) (X - u - 1)`. -/
noncomputable def Spoly (k : ℕ) : Polynomial R := ∏ u ∈ range (k - 1), (X - C ((u : R) + 1))

/-- `R_k(X) = ∏_(u<k) (c + u + 1 - X)`, with `c = dp`. -/
noncomputable def Rpoly (c : R) (k : ℕ) : Polynomial R := ∏ u ∈ range k, (C (c + (u : R) + 1) - X)

lemma Spoly_eval (k : ℕ) (x : R) : (Spoly (R := R) k).eval x = ∏ u ∈ range (k - 1), (x - ((u : R) + 1)) := by
  simp [Spoly, eval_prod]

lemma Rpoly_eval (c : R) (k : ℕ) (x : R) : (Rpoly c k).eval x = ∏ u ∈ range k, (c + (u : R) + 1 - x) := by
  simp [Rpoly, eval_prod]

/-- **`R_k(X) = (-1)^(k-1) (k - X) S_k(X)`** when `c = 0`. -/
lemma Rpoly_zero_eq (k : ℕ) (hk : 1 ≤ k) :
    Rpoly (0 : R) k = C ((-1 : R) ^ (k - 1)) * (C (k : R) - X) * Spoly k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  induction k' with
  | zero => simp [Rpoly, Spoly]
  | succ k ih =>
    rw [Rpoly, prod_range_succ, ← Rpoly, ih (by omega), Spoly, Spoly,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, prod_range_succ]
    simp only [zero_add, pow_succ, map_mul, map_neg, map_one, Nat.cast_add, Nat.cast_one]
    ring

end AlonTarsiFourP
