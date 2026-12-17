/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.RaisingWeights

/-!
# `(R + T)^p = R + T`

In the scaled moments `R + T` maps `Y_0 ↦ Y_1`, `Y_i ↦ (i+1) Y_(i+1)` for `1 ≤ i < b` and `Y_b ↦ Y_1/b!`; it permutes
`Y_1, …, Y_b` cyclically, and the product of the coefficients around the cycle is `b!/b! = 1`. Hence `(R + T)^b`
fixes `Y_1, …, Y_b`, and `(R + T)^p = R + T` on the variables. In characteristic `p` the `p`-th iterate of a
derivation is a derivation, so the identity holds on all polynomials (`rtFrobenius`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The general Leibniz rule for iterates of a derivation (as for `Polynomial.iterate_derivative_mul`). -/
lemma derivation_iterate_mul {A : Type*} [CommRing A] [Algebra (ZMod p) A] (D : Derivation (ZMod p) A A)
    (n : ℕ) (f g : A) :
    (⇑D)^[n] (f * g) = ∑ k ∈ range n.succ, (n.choose k • ((⇑D)^[n - k] f * (⇑D)^[k] g)) := by
  have hD : ∀ a b : A, D (a * b) = D a * b + a * D b := fun a b => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  induction n with
  | zero => simp [Finset.range]
  | succ n IH =>
    calc
      (⇑D)^[n + 1] (f * g) =
          D (∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] f * (⇑D)^[k] g)) := by
        rw [Function.iterate_succ_apply', IH]
      _ = (∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k + 1] f * (⇑D)^[k] g)) +
          ∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] f * (⇑D)^[k + 1] g) := by
        simp only [map_sum, map_nsmul, hD, Function.iterate_succ', Function.comp_apply]
        simp_rw [smul_add, sum_add_distrib]
      _ = (∑ k ∈ range n.succ,
                n.choose k.succ • ((⇑D)^[n - k] f * (⇑D)^[k + 1] g)) +
              1 • ((⇑D)^[n + 1] f * (⇑D)^[0] g) +
            ∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] f * (⇑D)^[k + 1] g) := ?_
      _ = ((∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] f * (⇑D)^[k + 1] g)) +
              ∑ k ∈ range n.succ,
                n.choose k.succ • ((⇑D)^[n - k] f * (⇑D)^[k + 1] g)) +
            1 • ((⇑D)^[n + 1] f * (⇑D)^[0] g) := by
        rw [add_comm, add_assoc]
      _ = (∑ i ∈ range n.succ,
              (n + 1).choose (i + 1) • ((⇑D)^[n + 1 - (i + 1)] f * (⇑D)^[i + 1] g)) +
            1 • ((⇑D)^[n + 1] f * (⇑D)^[0] g) := by
        simp_rw [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib]
      _ = ∑ k ∈ range n.succ.succ,
            n.succ.choose k • ((⇑D)^[n.succ - k] f * (⇑D)^[k] g) := by
        rw [sum_range_succ' _ n.succ, Nat.choose_zero_right, tsub_zero]
    congr
    refine (sum_range_succ' _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
    · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      congr
      omega
    · rw [Nat.choose_zero_right, tsub_zero]

/-- In characteristic `p`, the `p`-th iterate of a derivation satisfies the Leibniz rule. -/
lemma derivation_iterate_p_mul {A : Type*} [CommRing A] [Algebra (ZMod p) A] (D : Derivation (ZMod p) A A)
    (f g : A) : (⇑D)^[p] (f * g) = (⇑D)^[p] f * g + f * (⇑D)^[p] g := by
  rw [derivation_iterate_mul, Finset.sum_eq_add 0 p (hp.out.ne_zero.symm)]
  · rw [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, one_smul, one_smul,
      Function.iterate_zero, id, id]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self (Nat.pos_of_ne_zero hne.1).ne' (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have hpA : ∀ y : A, p • y = 0 := fun y => by
      rw [nsmul_eq_mul, ← map_natCast (algebraMap (ZMod p) A), ZMod.natCast_self, map_zero, zero_mul]
    rw [hc, mul_comm, mul_smul, hpA, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- The `p`-th iterate of a derivation, as a derivation. -/
noncomputable def derivIterP {A : Type*} [CommRing A] [Algebra (ZMod p) A] (D : Derivation (ZMod p) A A) :
    Derivation (ZMod p) A A :=
  Derivation.mk' ((D : A →ₗ[ZMod p] A) ^ p) fun a b => by
    rw [Module.End.pow_apply, Module.End.pow_apply, Module.End.pow_apply, smul_eq_mul, smul_eq_mul]
    change (⇑D)^[p] (a * b) = a * (⇑D)^[p] b + b * (⇑D)^[p] a
    rw [derivation_iterate_p_mul]; ring

lemma derivIterP_apply {A : Type*} [CommRing A] [Algebra (ZMod p) A] (D : Derivation (ZMod p) A A) (a : A) :
    derivIterP D a = (⇑D)^[p] a := by
  simp [derivIterP, Derivation.mk', Module.End.pow_apply]

lemma iterate_C_mul (D : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)))
    (n : ℕ) (c : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) : (⇑D)^[n] (C c * F) = C c * (⇑D)^[n] F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Derivation.leibniz, derivation_C, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

lemma RT_X_lt {i : ℕ} (h : i + 1 < p) :
    RT p (X ⟨i, by omega⟩) = C ((i + 1 : ℕ) : ZMod p) * X ⟨i + 1, h⟩ := by
  rw [RT, Derivation.add_apply, raising, opT, mkDerivation_X, mkDerivation_X]
  simp only [dif_pos h]
  rw [dif_neg (by omega), add_zero]

lemma RT_X_top (hp1 : 1 < p) :
    RT p (X ⟨p - 1, by omega⟩) = C (((p - 1).factorial : ZMod p)⁻¹) * X ⟨1, hp1⟩ := by
  rw [RT, Derivation.add_apply, raising, opT, mkDerivation_X, mkDerivation_X]
  simp only [dif_neg (show ¬ (p - 1 + 1 < p) by omega)]
  rw [dif_pos ⟨by omega, hp1⟩, zero_add]

lemma factorial_ne_zero_p {m : ℕ} (hm : m < p) : (m.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)

lemma RT_iterate_X {i k : ℕ} (h : i + k < p) :
    (⇑(RT p))^[k] (X ⟨i, by omega⟩) =
      C (((i + k).factorial : ZMod p) * ((i.factorial : ℕ) : ZMod p)⁻¹) * X ⟨i + k, h⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, add_zero]
    rw [mul_inv_cancel₀ (factorial_ne_zero_p (by omega)), C_1, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Derivation.leibniz, derivation_C, smul_zero, add_zero,
      smul_eq_mul, show (⟨i + k, by omega⟩ : Fin p) = ⟨i + k, by omega⟩ from rfl, RT_X_lt (by omega), ← mul_assoc,
      ← C_mul]
    congr 2
    · rw [show i + (k + 1) = i + k + 1 by ring, Nat.factorial_succ]
      push_cast
      ring

lemma RT_iterate_X' {i k j : ℕ} (hj : i + k = j) (hjp : j < p) :
    (⇑(RT p))^[k] (X ⟨i, by omega⟩) =
      C ((j.factorial : ZMod p) * ((i.factorial : ℕ) : ZMod p)⁻¹) * X ⟨j, hjp⟩ := by
  subst hj
  exact RT_iterate_X hjp

/-- `(R + T)^b` fixes `Y_1, …, Y_b`. -/
lemma RT_iterate_b_X {i : ℕ} (hi1 : 1 ≤ i) (hi : i < p) :
    (⇑(RT p))^[p - 1] (X ⟨i, hi⟩) = X ⟨i, hi⟩ := by
  have hp1 := hp.out.one_lt
  have hsplit : p - 1 = (i - 1) + (1 + (p - 1 - i)) := by omega
  rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply,
    RT_iterate_X' (k := p - 1 - i) (j := p - 1) (by omega) (by omega)]
  simp only [Function.iterate_one]
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul, RT_X_top hp1, ← mul_assoc, ← C_mul,
    iterate_C_mul, RT_iterate_X' (i := 1) (k := i - 1) (j := i) (by omega) hi]
  rw [← mul_assoc, ← C_mul]
  have hi! := factorial_ne_zero_p (p := p) hi
  have hb! := factorial_ne_zero_p (p := p) (show p - 1 < p by omega)
  have : ((p - 1).factorial : ZMod p) * ((i.factorial : ℕ) : ZMod p)⁻¹ * ((p - 1).factorial : ZMod p)⁻¹ *
      ((i.factorial : ZMod p) * ((Nat.factorial 1 : ℕ) : ZMod p)⁻¹) = 1 := by
    field_simp
    simp
  rw [this, C_1, one_mul]

/-- **`(R + T)^p = R + T`.** -/
theorem rtFrobenius : RTFrobeniusStatement p := by
  have hp1 := hp.out.one_lt
  have hD : derivIterP (RT p) = RT p := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [derivIterP_apply]
    obtain ⟨i, hi⟩ := j
    have key := Function.iterate_succ_apply (⇑(RT p)) (p - 1) (X ⟨i, hi⟩)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hp1.le] at key
    rw [key]
    by_cases hlt : i + 1 < p
    · rw [RT_X_lt hlt, iterate_C_mul, RT_iterate_b_X (by omega) hlt]
    · have hib : i = p - 1 := by omega
      subst hib
      rw [RT_X_top hp1, iterate_C_mul, RT_iterate_b_X le_rfl hp1]
  intro F
  rw [← derivIterP_apply, hD]

end AlonTarsiFourP
