/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.BinomialEntries

/-!
# The binomial determinant modulo `p^N` (Prop. 3.11, Step 2)

In `ZMod (p^N)` the points `x_i = i p` satisfy `x_i^N = 0`, so the inverse of `R_k(x_i)` is the value of a fixed
polynomial `V_k` (`exists_inv_poly`), and `binom(dp, ip - k) = binom(dp, ip) x_i G_k(x_i)` with `G_k = S_k V_k`.
Splitting `G_k = P_k + X^d Q_k` with `deg P_k < d` and the Vandermonde matrix `W = (i^r)` gives
`(G_(k_j)(x_i)) = W · diag(p^r) · Γ₁`, `Γ₁ ≡ (g_(k_j, r))` modulo `p` (`det_F_eq`).
-/

namespace AlonTarsiFourP

open Finset Polynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

lemma pow_eq_zero_zmod {x : ZMod (p ^ N)} (i : ℕ) (hx : x = ((i * p : ℕ) : ZMod (p ^ N))) : x ^ N = 0 := by
  rw [hx, ← Nat.cast_pow, mul_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- **The inverse polynomial.** If `R(0)` is a unit, some polynomial `V` satisfies `R V = 1 - (X h)^N`. -/
lemma exists_inv_poly {S : Type*} [CommRing S] (Rp : Polynomial S) (hu : IsUnit (Rp.eval 0)) (n : ℕ) :
    ∃ V h : Polynomial S, Rp * V = 1 - (X * h) ^ n := by
  obtain ⟨u, hu⟩ := hu
  have hX : X ∣ Rp - C (Rp.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, ← coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨h₀, hh₀⟩ := hX
  set h := -(C (↑u⁻¹ : S) * h₀) with hh
  refine ⟨C (↑u⁻¹ : S) * ∑ m ∈ range n, (X * h) ^ m, h, ?_⟩
  have hRp : Rp = C (u : S) * (1 - X * h) := by
    have e1 : Rp = C (Rp.eval 0) + X * h₀ := by rw [← hh₀]; ring
    have e2 : C (u : S) * C (↑u⁻¹ : S) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
    rw [hh, ← hu] at *
    rw [e1]
    linear_combination (-(X * h₀)) * e2
  rw [hRp, mul_assoc, ← mul_assoc (1 - X * h), mul_comm (1 - X * h), mul_assoc, mul_neg_geom_sum, ← mul_assoc,
    ← C_mul, Units.mul_inv, C_1, one_mul]

section Factor

variable {d : ℕ}

lemma isUnit_Rpoly_eval_zero (hN : 0 < N) (hdp : d < p) {k : ℕ} (hk : k ≤ p - 1) :
    IsUnit ((Rpoly ((d * p : ℕ) : ZMod (p ^ N)) k).eval 0) := by
  rw [Rpoly_eval]
  refine IsUnit.prod_iff.2 fun u hu => ?_
  have hu' := mem_range.1 hu
  rw [sub_zero, show ((d * p : ℕ) : ZMod (p ^ N)) + (u : ZMod (p ^ N)) + 1 = ((d * p + u + 1 : ℕ) : ZMod (p ^ N)) by
    push_cast; ring]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hN]
  intro h
  have : p ∣ u + 1 := by
    have h2 : p ∣ d * p := dvd_mul_left p d
    have := (Nat.dvd_add_right h2).1 (by rwa [add_assoc] at h)
    exact this
  have := Nat.le_of_dvd (by omega) this
  omega

/-- The data `V_k, h_k` with `R_k V_k = 1 - (X h_k)^N`. -/
lemma exists_inv_family (hN : 0 < N) (hdp : d < p) (k : Fin d → ℕ) (hk : ∀ j, k j ≤ p - 1) :
    ∃ V h : Fin d → Polynomial (ZMod (p ^ N)),
      ∀ j, Rpoly ((d * p : ℕ) : ZMod (p ^ N)) (k j) * V j = 1 - (X * h j) ^ N := by
  have := fun j => exists_inv_poly (Rpoly ((d * p : ℕ) : ZMod (p ^ N)) (k j))
    (isUnit_Rpoly_eval_zero hN hdp (hk j)) N
  choose V h hV using this
  exact ⟨V, h, hV⟩

/-- **The entries via `G_k`.** -/
lemma entry_eq_G (hN : 0 < N) (hdp : d < p) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p - 1)
    {V h : Polynomial (ZMod (p ^ N))} (hV : Rpoly ((d * p : ℕ) : ZMod (p ^ N)) k * V = 1 - (X * h) ^ N)
    (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ d) :
    (((d * p).choose (i * p - k) : ℕ) : ZMod (p ^ N)) =
      (((d * p).choose (i * p) : ℕ) : ZMod (p ^ N)) * ((i * p : ℕ) : ZMod (p ^ N)) *
        (Spoly k * V).eval ((i * p : ℕ) : ZMod (p ^ N)) := by
  have hp1 := hp.out.two_le
  have hkip : k ≤ i * p := le_trans (by omega) (Nat.le_mul_of_pos_left p (by omega))
  have hent := congrArg (Nat.cast : ℕ → ZMod (p ^ N)) (binom_entry (d := d) (p := p) hi hk1 hkip)
  simp only [Nat.cast_mul] at hent
  have hR : (Rpoly ((d * p : ℕ) : ZMod (p ^ N)) k).eval ((i * p : ℕ) : ZMod (p ^ N)) =
      ((∏ u ∈ range k, ((d - i) * p + u + 1) : ℕ) : ZMod (p ^ N)) := by
    rw [Rpoly_eval, Nat.cast_prod]
    refine prod_congr rfl fun u _ => ?_
    rw [Nat.sub_mul]
    push_cast [Nat.cast_sub (Nat.mul_le_mul_right p hi)]
    ring
  have hS : (Spoly (R := ZMod (p ^ N)) k).eval ((i * p : ℕ) : ZMod (p ^ N)) =
      ((∏ u ∈ range (k - 1), (i * p - u - 1) : ℕ) : ZMod (p ^ N)) := by
    rw [Spoly_eval, Nat.cast_prod]
    refine prod_congr rfl fun u hu => ?_
    have := mem_range.1 hu
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hinv : (Rpoly ((d * p : ℕ) : ZMod (p ^ N)) k).eval ((i * p : ℕ) : ZMod (p ^ N)) *
      V.eval ((i * p : ℕ) : ZMod (p ^ N)) = 1 := by
    have := congrArg (fun P => P.eval ((i * p : ℕ) : ZMod (p ^ N))) hV
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X] at this
    rw [this, mul_pow, pow_eq_zero_zmod i rfl, zero_mul, sub_zero]
  rw [hR] at hinv
  rw [eval_mul, hS]
  calc (((d * p).choose (i * p - k) : ℕ) : ZMod (p ^ N))
      = (((d * p).choose (i * p - k) : ℕ) : ZMod (p ^ N)) *
          (((∏ u ∈ range k, ((d - i) * p + u + 1) : ℕ) : ZMod (p ^ N)) * V.eval ((i * p : ℕ) : ZMod (p ^ N))) := by
        rw [hinv, mul_one]
    _ = _ := by
        rw [← mul_assoc, hent]
        push_cast
        ring

end Factor

section Matrix

variable {d : ℕ}

lemma eval_split (G : Polynomial (ZMod (p ^ N))) :
    ∃ Q : Polynomial (ZMod (p ^ N)), ∀ x, G.eval x = ∑ r ∈ range d, G.coeff r * x ^ r + x ^ d * Q.eval x := by
  set P : Polynomial (ZMod (p ^ N)) := ∑ r ∈ range d, C (G.coeff r) * X ^ r with hP
  have hdvd : X ^ d ∣ G - P := by
    rw [X_pow_dvd_iff]
    intro r hr
    rw [coeff_sub, hP, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq, if_pos (mem_range.2 hr), sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Q, fun x => ?_⟩
  have := congrArg (fun F => F.eval x) hQ
  simp only [eval_sub, eval_mul, eval_pow, eval_X] at this
  rw [← this, hP, eval_finset_sum]
  simp [eval_mul, eval_C, eval_pow, eval_X]

lemma isUnit_det_vandermonde (hN : 0 < N) (hdp : d < p) :
    IsUnit (Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N)))).det := by
  rw [Matrix.det_vandermonde]
  refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j hj => ?_
  have hij : i < j := mem_Ioi.1 hj
  rw [show ((j.val + 1 : ℕ) : ZMod (p ^ N)) - ((i.val + 1 : ℕ) : ZMod (p ^ N)) = ((j.val - i.val : ℕ) : ZMod (p ^ N)) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hN]
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := j.isLt
  omega

/-- **The factorisation of the binomial determinant modulo `p^N`.** -/
theorem det_binom_factor (hN : 0 < N) (hd1 : 1 ≤ d) (hdp : d < p) (k : Fin d → ℕ) (hk1 : ∀ j, 1 ≤ k j)
    (hk : ∀ j, k j ≤ p - 1) {V h : Fin d → Polynomial (ZMod (p ^ N))}
    (hV : ∀ j, Rpoly ((d * p : ℕ) : ZMod (p ^ N)) (k j) * V j = 1 - (X * h j) ^ N) :
    ∃ Γ₁ : Matrix (Fin d) (Fin d) (ZMod (p ^ N)),
      (Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ZMod (p ^ N))).det =
        (p : ZMod (p ^ N)) ^ (d + 1).choose 2 *
          ((∏ i : Fin d, (((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * ((i.val + 1 : ℕ) : ZMod (p ^ N))) *
            (Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N)))).det * Γ₁.det) ∧
      ∀ r j, ∃ t, Γ₁ r j = (Spoly (k j) * V j).coeff r.val + p * t := by
  classical
  set G : Fin d → Polynomial (ZMod (p ^ N)) := fun j => Spoly (k j) * V j with hG
  have hQ := fun j => eval_split (d := d) (G j)
  choose Q hQ using hQ
  set x : Fin d → ZMod (p ^ N) := fun i => (((i.val + 1) * p : ℕ) : ZMod (p ^ N)) with hx
  set F := Matrix.of fun i j : Fin d => (G j).eval (x i) with hF
  set W := Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N))) with hW
  set Dp : Matrix (Fin d) (Fin d) (ZMod (p ^ N)) := Matrix.diagonal fun r => (p : ZMod (p ^ N)) ^ r.val with hDp
  set D' : Matrix (Fin d) (Fin d) (ZMod (p ^ N)) := Matrix.diagonal fun r => (p : ZMod (p ^ N)) ^ (d - r.val)
    with hD'
  set Γ₀ := Matrix.of fun (r : Fin d) j => (G j).coeff r.val with hΓ₀
  set E' := Matrix.of fun i j : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N)) ^ d * (Q j).eval (x i) with hE'
  set Γ₁ := Γ₀ + D' * W⁻¹ * E' with hΓ₁
  have hWu := isUnit_det_vandermonde (p := p) (N := N) (d := d) hN hdp
  -- the entries
  have hM : (Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ZMod (p ^ N))) =
      Matrix.of fun i j => ((((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * x i) * F i j := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, hF, hx]
    rw [entry_eq_G hN hdp (hk1 j) (hk j) (hV j) (i.val + 1) (by omega) (by omega), mul_assoc]
  -- `F = W Dp Γ₀ + p^d E'`
  have hFsum : F = W * Dp * Γ₀ + (p : ZMod (p ^ N)) ^ d • E' := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hF, Matrix.of_apply, hE', hW, hDp, hΓ₀, Matrix.mul_diagonal, Matrix.vandermonde_apply]
    have hxi : x i = ((i.val + 1 : ℕ) : ZMod (p ^ N)) * (p : ZMod (p ^ N)) := by simp only [hx]; push_cast; ring
    rw [hQ j (x i), ← Fin.sum_univ_eq_sum_range (fun r => (G j).coeff r * x i ^ r) d]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [hxi, mul_pow]; ring
    · rw [hxi, mul_pow]; ring
  have hDD : Dp * D' = (p : ZMod (p ^ N)) ^ d • (1 : Matrix (Fin d) (Fin d) (ZMod (p ^ N))) := by
    rw [hDp, hD', Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext r
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt r.isLt)]
  have hcorr : W * Dp * (D' * W⁻¹ * E') = (p : ZMod (p ^ N)) ^ d • E' := by
    calc W * Dp * (D' * W⁻¹ * E') = W * (Dp * D') * W⁻¹ * E' := by simp only [Matrix.mul_assoc]
      _ = (p : ZMod (p ^ N)) ^ d • (W * W⁻¹ * E') := by
        rw [hDD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hFact : F = W * Dp * Γ₁ := by
    rw [hFsum, hΓ₁, Matrix.mul_add, hcorr]
  refine ⟨Γ₁, ?_, ?_⟩
  · rw [hM, Matrix.det_mul_column, hFact, Matrix.det_mul, Matrix.det_mul, hDp, Matrix.det_diagonal,
      prod_pow_eq_pow_sum, sum_fin_val]
    have hq : (d + 1).choose 2 = d + d.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hq, pow_add]
    have : ∏ i : Fin d, ((((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * x i) =
        (∏ i : Fin d, ((((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * ((i.val + 1 : ℕ) : ZMod (p ^ N)))) *
          (p : ZMod (p ^ N)) ^ d := by
      rw [show (p : ZMod (p ^ N)) ^ d = ∏ _i : Fin d, (p : ZMod (p ^ N)) by rw [prod_const, card_univ, Fintype.card_fin],
        ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [hx]; push_cast; ring
    rw [this]
    ring
  · intro r j
    refine ⟨(p : ZMod (p ^ N)) ^ (d - r.val - 1) * (W⁻¹ * E') r j, ?_⟩
    rw [hΓ₁, Matrix.add_apply, Matrix.mul_assoc, hD', Matrix.diagonal_mul]
    simp only [hΓ₀, Matrix.of_apply]
    congr 1
    rw [← mul_assoc, ← pow_succ']
    congr 2
    have := r.isLt
    omega

end Matrix

end AlonTarsiFourP
