/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NilpotentInvariance

/-!
# Two-point divisibility from Taylor expansions (Section 6.2, Step 2)

Let `F` be a polynomial over an `𝔽_p`-algebra, `p` odd, with `F^2 = 0` and `F' = 𝒩(A) = A^b A'` for a series `A` as in
Lemma 3.4. Then `(w - v)^p` divides `F(v) F(w)` (`two_point_dvd`).

The proof follows the paper: `F F' = 0`; by Lemma 3.4 (a) `(w - v)^p` divides `𝒩(v) 𝒩(w)`, so `𝒩 𝒩^[m] = 0` for
`m < p` (Hasse derivatives, `mul_hasseDeriv_eq_zero_of_dvd`); inductively `F F^(j) = 0` for `j < p`, and the Taylor
expansion of `F(w)` at `v` gives the divisibility (`taylor_mul_dvd`).
-/

namespace AlonTarsiFourP

open Finset Polynomial

/-- If `G H^[n] = 0` for `n < n_0`, then `(c - a)^(n_0)` divides `G(a) H(c)`. -/
lemma taylor_mul_dvd {R : Type*} [CommRing R] (G H : R[X]) (n0 : ℕ) (hGH : ∀ n < n0, G * hasseDeriv n H = 0)
    (a c : R) : (c - a) ^ n0 ∣ G.eval a * H.eval c := by
  have h1 : H.eval c = (taylor a H).eval (c - a) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range (p := taylor a H), Finset.mul_sum]
  refine Finset.dvd_sum fun n _ => ?_
  rw [taylor_coeff, ← mul_assoc, ← eval_mul]
  by_cases hn : n < n0
  · rw [hGH n hn, eval_zero, zero_mul]; exact dvd_zero _
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

/-- If `(w - v)^n_0` divides `G(v) H(w)`, then `G H^[n] = 0` for `n < n_0`. -/
lemma mul_hasseDeriv_eq_zero_of_dvd {S : Type} [CommRing S] (G H : S[X]) (n0 : ℕ)
    (h : (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ n0 ∣
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) G *
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) S) H) :
    ∀ n < n0, G * hasseDeriv n H = 0 := by
  intro n hn
  set θ : MvPolynomial (Fin 2) S →ₐ[S] Polynomial (Polynomial S) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.C Polynomial.X + Polynomial.X]
  obtain ⟨Z, hZ⟩ := h
  have h2 := congrArg θ hZ
  simp only [map_mul, map_pow, map_sub] at h2
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h2
  simp only [θ, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    add_sub_cancel_left] at h2
  have hG : Polynomial.aeval (Polynomial.C Polynomial.X : Polynomial (Polynomial S)) G = Polynomial.C G := by
    rw [show (Polynomial.C Polynomial.X : Polynomial (Polynomial S)) =
      algebraMap (Polynomial S) (Polynomial (Polynomial S)) Polynomial.X from rfl,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
    rfl
  have hH : Polynomial.aeval (Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial S)) H =
      taylor (Polynomial.X : Polynomial S) (H.map Polynomial.C) := by
    rw [taylor_apply, Polynomial.comp, eval₂_map, add_comm, Polynomial.aeval_def]
    rfl
  rw [hG, hH] at h2
  have h3 := congrArg (fun q => q.coeff n) h2
  simp only [coeff_C_mul, taylor_coeff, hasseDeriv_map, coeff_X_pow_mul', if_neg (by omega : ¬ n0 ≤ n)] at h3
  rw [eval_map, eval₂_C_X] at h3
  exact h3

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_ne_zero_of_odd (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
  exact hodd this

lemma factorial_ne_zero_of_lt_p {m : ℕ} (hm : m < p) : (m.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)

/-- **Two-point divisibility.** If `F^2 = 0` and `F' = 𝒩(A)` with `A` as in Lemma 3.4, then `(u_j - u_i)^p` divides
`F(u_i) F(u_j)`. -/
theorem two_point_dvd (hodd : p ≠ 2) {S : Type} [CommRing S] [Algebra (ZMod p) S] {I : Ideal S} {A : S[X]}
    (hA : NilpHyp p I A) {F : S[X]} (hF2 : F ^ 2 = 0) (hF' : derivative F = calN p A) {k : ℕ} (i j : Fin k) :
    (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) S) ^ p ∣
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) S) F *
        Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) S) F := by
  set N := calN p A
  -- `F F' = 0`
  have hFF' : F * derivative F = 0 := by
    have hd := congrArg derivative hF2
    rw [derivative_sq, derivative_zero] at hd
    have hunit : IsUnit (2 : S[X]) := by
      have : (2 : S[X]) = Polynomial.C (algebraMap (ZMod p) S 2) := by rw [map_ofNat, map_ofNat]
      rw [this]
      exact (IsUnit.map _ ((two_ne_zero_of_odd hodd).isUnit)).map Polynomial.C
    have : (2 : S[X]) * (F * derivative F) = 0 := by
      rw [← hd, show (Polynomial.C 2 : S[X]) = 2 from map_ofNat Polynomial.C 2]; ring
    exact (hunit.mul_right_eq_zero).mp this
  -- `𝒩 𝒩^[m] = 0` for `m < p`
  have hNN : ∀ m < p, N * hasseDeriv m N = 0 := by
    have := ((nilpotentA p hp.out S I A hA 2).1)
    simp only [vandermonde, Fin.prod_univ_two] at this
    refine mul_hasseDeriv_eq_zero_of_dvd N N p ?_
    have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simpa [hI0, hI1] using this
  have hunit : ∀ m < p, IsUnit (m.factorial : S[X]) := by
    intro m hm
    have : (m.factorial : S[X]) = Polynomial.C (algebraMap (ZMod p) S (m.factorial : ZMod p)) := by
      rw [map_natCast, map_natCast]
    rw [this]
    exact (IsUnit.map _ ((factorial_ne_zero_of_lt_p hm).isUnit)).map Polynomial.C
  have hiter : ∀ m, (m.factorial : S[X]) * hasseDeriv m N = derivative^[m] N := by
    intro m
    have := congrFun (factorial_smul_hasseDeriv (R := S) (k := m)) N
    rw [← this, LinearMap.smul_apply, nsmul_eq_mul]
  -- `F F^(j) = 0` for `j < p`
  have hFj : ∀ j < p, F * derivative^[j] F = 0 := by
    intro j
    induction j with
    | zero => intro _; rw [Function.iterate_zero, id, ← sq, hF2]
    | succ j ih =>
      intro hj
      have h0 := congrArg derivative (ih (by omega))
      rw [derivative_mul, derivative_zero] at h0
      have h1 : derivative F * derivative^[j] F = 0 := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0; rw [Function.iterate_zero, id, mul_comm]; exact hFF'
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [Function.iterate_succ_apply, hF', ← hiter, mul_left_comm, hNN j' (by omega), mul_zero]
      rw [h1, zero_add, ← Function.iterate_succ_apply' derivative] at h0
      exact h0
  have hFH : ∀ n < p, F * hasseDeriv n F = 0 := by
    intro n hn
    have h := congrFun (factorial_smul_hasseDeriv (R := S) (k := n)) F
    rw [LinearMap.smul_apply, nsmul_eq_mul] at h
    have : (n.factorial : S[X]) * (F * hasseDeriv n F) = 0 := by
      rw [mul_left_comm, ← hFj n hn]
      exact congrArg (F * ·) h
    exact ((hunit n hn).mul_right_eq_zero).mp this
  -- the Taylor expansion
  set φ := algebraMap S (MvPolynomial (Fin k) S)
  have hev : ∀ x, Polynomial.aeval x F = (F.map φ).eval x := fun x => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hev, hev]
  refine taylor_mul_dvd (F.map φ) (F.map φ) p (fun n hn => ?_) _ _
  rw [hasseDeriv_map, ← Polynomial.map_mul, hFH n hn, Polynomial.map_zero]

end AlonTarsiFourP
