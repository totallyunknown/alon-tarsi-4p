/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Statements

/-!
# Divisibility by `Δ(u)^p` (Lemma 3.4 (a))

Let `R` be a commutative ring, `J` an ideal of `R` in which every element has vanishing `p`-th power, and `A ∈ R[X]` a
polynomial with coefficients in `J`; `𝒩 = A^b A'` with `b = p - 1`. For points `c_0, ..., c_k` of `R`,
`Δ(c) = ∏_{i<j} (c_j - c_i)` (`vdm`).

* `prod_calN_step`: with `d = A(c_0)` and the divided difference `D = (A - A(c_0))/(X - c_0)` (`ddiv`),
  `d^b Z ∏_i 𝒩_A(e_i) = d^b Z ∏_i (e_i - c_0)^p 𝒩_D(e_i)` for every `Z` and all points `e_i`.
* `vdm_pow_dvd_mul_prod`: `Δ(c)^p` divides `A(c_0)^b Z ∏_{j ≥ 1} 𝒩_A(c_j)` for every `Z`; in particular
  (`vdm_pow_dvd_prod`) `Δ(c)^p` divides `∏_i 𝒩_A(c_i)` (take `Z = A'(c_0)`).

## Proof

This is a different route from the paper, which shows `(w - v)^p ∣ 𝒩(v) 𝒩(w)` and combines the pairs by coprimality
over `𝔽_p`. Here one divided difference is split off at a time: `A = d + (X - c_0) D` gives
`A(e)^b = (d + (e - c_0) D(e))^b ≡ (e - c_0)^b D(e)^b` modulo `d`, which is killed by `d^b` since `d^p = 0`, and
`A'(e) = D(e) + (e - c_0) D'(e)`, so `D(e)^b A'(e) = (e - c_0) D(e)^b D'(e)` since `D(e)^p = 0`. Induction on the
number of points (applied to `D`, whose coefficients again lie in `J`) gives the divisibility.
-/

namespace AlonTarsiFourP

open Finset Polynomial

variable {R : Type*} [CommRing R] (p : ℕ)

/-- `𝒩 = A^b A'` for a polynomial over any commutative ring. -/
noncomputable def nN (A : R[X]) : R[X] := A ^ (p - 1) * derivative A

/-- The Vandermonde product `Δ(c) = ∏_{i<j} (c_j - c_i)` of points of `R`. -/
def vdm {k : ℕ} (c : Fin k → R) : R := ∏ i : Fin k, ∏ j ∈ Ioi i, (c j - c i)

lemma vdm_succ {k : ℕ} (c : Fin (k + 1) → R) :
    vdm c = (∏ j : Fin k, (c j.succ - c 0)) * vdm (fun j : Fin k => c j.succ) := by
  rw [vdm, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_Ioi_succ]

/-- The divided difference `(A - A(c))/(X - c)`. -/
noncomputable def ddiv (A : R[X]) (c : R) : R[X] :=
  A.sum fun n a => C a * ∑ t ∈ range n, X ^ t * C (c ^ (n - 1 - t))

lemma ddiv_spec (A : R[X]) (c : R) : A = C (A.eval c) + (X - C c) * ddiv A c := by
  have h : ∀ n, (X - C c) * ∑ t ∈ range n, X ^ t * C (c ^ (n - 1 - t)) = X ^ n - C c ^ n := by
    intro n
    have := geom_sum₂_mul (X : R[X]) (C c) n
    rw [mul_comm, ← this]
    congr 1
    refine sum_congr rfl fun t _ => by rw [map_pow]
  conv_lhs => rw [A.as_sum_support_C_mul_X_pow]
  rw [ddiv, Polynomial.sum, mul_sum, eval_eq_sum, Polynomial.sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, h, map_mul, map_pow]
  ring

lemma ddiv_coeff_mem {J : Ideal R} {A : R[X]} (hA : ∀ n, A.coeff n ∈ J) (c : R) (m : ℕ) :
    (ddiv A c).coeff m ∈ J := by
  rw [ddiv, Polynomial.sum, finset_sum_coeff]
  exact J.sum_mem fun n _ => by rw [coeff_C_mul]; exact J.mul_mem_right _ (hA n)

lemma eval_mem {J : Ideal R} {A : R[X]} (hA : ∀ n, A.coeff n ∈ J) (x : R) : A.eval x ∈ J := by
  rw [eval_eq_sum, Polynomial.sum]
  exact J.sum_mem fun n _ => J.mul_mem_right _ (hA n)

variable {p}

/-- `d^b W ∏ ((d + y_i)^b V_i) = d^b W ∏ (y_i^b V_i)` when `d^p = 0`. -/
lemma pow_mul_prod_add_pow {ι : Type*} (hp : 1 ≤ p) (d : R) (hd : d ^ p = 0) (s : Finset ι) (y V : ι → R) :
    ∀ W : R, d ^ (p - 1) * W * ∏ i ∈ s, ((d + y i) ^ (p - 1) * V i) =
      d ^ (p - 1) * W * ∏ i ∈ s, (y i ^ (p - 1) * V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro W; simp
  | insert a s ha ih =>
    intro W
    rw [prod_insert ha, prod_insert ha]
    have h1 : d ^ (p - 1) * (d + y a) ^ (p - 1) = d ^ (p - 1) * y a ^ (p - 1) := by
      obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (d + y a) (y a) (p - 1)
      rw [add_sub_cancel_right] at hr
      have : d ^ (p - 1) * ((d + y a) ^ (p - 1) - y a ^ (p - 1)) = 0 := by
        rw [hr, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hd, zero_mul]
      rwa [mul_sub, sub_eq_zero] at this
    calc d ^ (p - 1) * W * ((d + y a) ^ (p - 1) * V a * ∏ i ∈ s, ((d + y i) ^ (p - 1) * V i))
        = d ^ (p - 1) * (W * (d + y a) ^ (p - 1) * V a) * ∏ i ∈ s, ((d + y i) ^ (p - 1) * V i) := by ring
      _ = d ^ (p - 1) * (W * (d + y a) ^ (p - 1) * V a) * ∏ i ∈ s, (y i ^ (p - 1) * V i) := ih _
      _ = (d ^ (p - 1) * (d + y a) ^ (p - 1)) * (W * V a) * ∏ i ∈ s, (y i ^ (p - 1) * V i) := by ring
      _ = (d ^ (p - 1) * y a ^ (p - 1)) * (W * V a) * ∏ i ∈ s, (y i ^ (p - 1) * V i) := by rw [h1]
      _ = _ := by ring

/-- **The step.** With `d = A(c_0)` and `D = ddiv A c_0`,
`d^b Z ∏_i 𝒩_A(e_i) = d^b Z ∏_i (e_i - c_0)^p 𝒩_D(e_i)`. -/
lemma prod_calN_step (hp : 1 ≤ p) {J : Ideal R} (hJ : ∀ x ∈ J, x ^ p = 0) {A : R[X]} (hA : ∀ n, A.coeff n ∈ J)
    (c0 : R) (Z : R) {k : ℕ} (e : Fin k → R) :
    (A.eval c0) ^ (p - 1) * Z * ∏ i, (nN p A).eval (e i) =
      (A.eval c0) ^ (p - 1) * Z * ∏ i, ((e i - c0) ^ p * (nN p (ddiv A c0)).eval (e i)) := by
  set D := ddiv A c0
  set d := A.eval c0
  have hdec := ddiv_spec A c0
  have hAe : ∀ x, A.eval x = d + (x - c0) * D.eval x := fun x => by
    conv_lhs => rw [hdec]
    simp [d, D]
  have hA'e : ∀ x, (derivative A).eval x = D.eval x + (x - c0) * (derivative D).eval x := fun x => by
    conv_lhs => rw [hdec]
    simp [D, derivative_mul]
  have hd : d ^ p = 0 := hJ _ (eval_mem hA c0)
  have hDe : ∀ x, D.eval x ^ p = 0 := fun x => hJ _ (eval_mem (ddiv_coeff_mem hA c0) x)
  have h1 : ∀ i, (nN p A).eval (e i) = (d + (e i - c0) * D.eval (e i)) ^ (p - 1) * (derivative A).eval (e i) :=
    fun i => by rw [nN, eval_mul, eval_pow, hAe]
  simp only [h1]
  rw [pow_mul_prod_add_pow hp d hd univ (fun i => (e i - c0) * D.eval (e i)) (fun i => (derivative A).eval (e i)) Z]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [hA'e, nN, eval_mul, eval_pow]
  have hq : (e i - c0) ^ p = (e i - c0) ^ (p - 1) * (e i - c0) := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hD : D.eval (e i) ^ (p - 1) * D.eval (e i) = 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hp, hDe]
  rw [hq, mul_pow]
  linear_combination ((e i - c0) ^ (p - 1)) * hD

/-- **Lemma 3.4 (a), general form.** `Δ(c)^p` divides `A(c_0)^b Z ∏_{j ≥ 1} 𝒩_A(c_j)` for every `Z`. -/
theorem vdm_pow_dvd_mul_prod (hp : 1 ≤ p) {J : Ideal R} (hJ : ∀ x ∈ J, x ^ p = 0) :
    ∀ (k : ℕ) (A : R[X]), (∀ n, A.coeff n ∈ J) → ∀ (c : Fin (k + 1) → R) (Z : R),
      vdm c ^ p ∣ (A.eval (c 0)) ^ (p - 1) * Z * ∏ j : Fin k, (nN p A).eval (c j.succ) := by
  intro k
  induction k with
  | zero => intro A _ c Z; simp [vdm]
  | succ k ih =>
    intro A hA c Z
    rw [prod_calN_step hp hJ hA (c 0) Z (fun j : Fin (k + 1) => c j.succ), prod_mul_distrib, prod_pow]
    set D := ddiv A (c 0)
    have hD : ∀ n, D.coeff n ∈ J := ddiv_coeff_mem hA (c 0)
    -- the remaining product: split off the first point again
    have h2 : ∏ j : Fin (k + 1), (nN p D).eval (c j.succ) =
        (nN p D).eval (c (0 : Fin (k + 1)).succ) * ∏ j : Fin k, (nN p D).eval (c j.succ.succ) :=
      Fin.prod_univ_succ _
    have h3 := ih D hD (fun j => c j.succ) ((derivative D).eval (c (0 : Fin (k + 1)).succ))
    have h4 : (D.eval (c (0 : Fin (k + 1)).succ)) ^ (p - 1) * (derivative D).eval (c (0 : Fin (k + 1)).succ) *
        ∏ j : Fin k, (nN p D).eval (c j.succ.succ) = ∏ j : Fin (k + 1), (nN p D).eval (c j.succ) := by
      rw [h2, nN, eval_mul, eval_pow]
    rw [h4] at h3
    rw [vdm_succ, mul_pow]
    rw [show (A.eval (c 0)) ^ (p - 1) * Z * ((∏ j : Fin (k + 1), (c j.succ - c 0)) ^ p *
        ∏ j : Fin (k + 1), (nN p D).eval (c j.succ)) = (∏ j : Fin (k + 1), (c j.succ - c 0)) ^ p *
        ((A.eval (c 0)) ^ (p - 1) * Z * ∏ j : Fin (k + 1), (nN p D).eval (c j.succ)) by ring]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h3 _)

/-- **Lemma 3.4 (a), first part, general form.** `Δ(c)^p` divides `∏_i 𝒩_A(c_i)`. -/
theorem vdm_pow_dvd_prod (hp : 1 ≤ p) {J : Ideal R} (hJ : ∀ x ∈ J, x ^ p = 0) {A : R[X]}
    (hA : ∀ n, A.coeff n ∈ J) {k : ℕ} (c : Fin k → R) : vdm c ^ p ∣ ∏ i, (nN p A).eval (c i) := by
  cases k with
  | zero => simp [vdm]
  | succ k =>
    have := vdm_pow_dvd_mul_prod hp hJ k A hA c ((derivative A).eval (c 0))
    rwa [Fin.prod_univ_succ, nN, eval_mul, eval_pow, ← nN]

end AlonTarsiFourP
