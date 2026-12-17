/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.BinomialDeterminantModP
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The binomial determinant (Prop. 3.11, Step 2)

`detBinom`: for `1 ≤ k_j ≤ b`, `p^q` divides `det(binom(dp, ip - k_j))_(i,j)` (`i = 1, …, d`) and
`det/p^q ≡ C_d det((-1)^(k_j - 1) / k_j^r)_(r,j) (mod p)`. Modulo `p` the Taylor coefficients of `G_k` are those of
`(-1)^(k-1)/(k - X)` (`coeff_G_modp`), `binom(dp, ip) ≡ binom(d, i)` (Lucas), and
`(∏_i i binom(d,i)) ∏_(i<j) (j - i) = C_d`.
-/

namespace AlonTarsiFourP

open Finset Polynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

/-- **The Taylor coefficients modulo `p`.** If `(-1)^(k-1) (k - X) G = 1 - (X h)^N`, then
`[X^r] G = (-1)^(k-1) k^(-(r+1))` for `r < N`. -/
lemma coeff_G_modp {N k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p - 1) {G h : Polynomial (ZMod p)}
    (hG : C ((-1 : ZMod p) ^ (k - 1)) * (C (k : ZMod p) - X) * G = 1 - (X * h) ^ N) (r : ℕ) (hr : r < N) :
    G.coeff r = (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
  have hkne : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hε : ((-1 : ZMod p) ^ (k - 1)) * ((-1 : ZMod p) ^ (k - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hc : ∀ s < N, (C ((-1 : ZMod p) ^ (k - 1)) * (C (k : ZMod p) - X) * G).coeff s = if s = 0 then 1 else 0 := by
    intro s hs
    rw [hG, coeff_sub, mul_pow, coeff_X_pow_mul', if_neg (show ¬ N ≤ s by omega), sub_zero, coeff_one]
    all_goals (try (by_cases h0 : s = 0 <;> simp [h0, eq_comm]))
  induction r with
  | zero =>
    have := hc 0 hr
    rw [if_pos rfl, mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero, sub_zero] at this
    rw [zero_add, pow_one]
    calc G.coeff 0 = ((-1 : ZMod p) ^ (k - 1) * ((-1 : ZMod p) ^ (k - 1) * ((k : ZMod p) * G.coeff 0))) *
          (k : ZMod p)⁻¹ := by rw [← mul_assoc, hε, one_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      _ = _ := by rw [this, mul_one]
  | succ r ih =>
    have h1 := ih (by omega)
    have := hc (r + 1) hr
    rw [if_neg (by omega), mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, h1] at this
    have h2 : (k : ZMod p) * G.coeff (r + 1) = (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
      have := mul_eq_zero.1 this
      rcases this with h | h
      · exact absurd h (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      · exact sub_eq_zero.1 h
    calc G.coeff (r + 1) = (k : ZMod p)⁻¹ * ((k : ZMod p) * G.coeff (r + 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      _ = _ := by rw [h2, pow_succ]; ring

lemma choose_mul_modp (d i : ℕ) : (((d * p).choose (i * p) : ℕ) : ZMod p) = ((d.choose i : ℕ) : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := d * p) (k := i * p) (p := p)
  rwa [Nat.mul_mod_left, Nat.mul_mod_left, Nat.choose_self, one_mul,
    Nat.mul_div_cancel _ hp.out.pos, Nat.mul_div_cancel _ hp.out.pos] at this

lemma det_vandermonde_succ (R : Type*) [CommRing R] (d : ℕ) :
    (Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : R))).det = ((∏ j ∈ range d, j ! : ℕ) : R) := by
  rw [Matrix.det_vandermonde]
  have : ∀ i j : Fin d, ((j.val + 1 : ℕ) : R) - ((i.val + 1 : ℕ) : R) = ((j.val : ℕ) : R) - ((i.val : ℕ) : R) := by
    intro i j; push_cast; ring
  simp only [this]
  rw [← Matrix.det_vandermonde]
  rcases d with _ | d
  · simp
  · rw [Matrix.det_vandermonde_id_eq_superFactorial, ← Nat.prod_range_succ_factorial]

lemma Cconst_eq (d : ℕ) :
    Cconst d = (∏ i ∈ range d, (i + 1) * d.choose (i + 1)) * ∏ j ∈ range d, j ! := by
  have hsf : 0 < ∏ j ∈ range d, Nat.factorial j := prod_pos fun j _ => Nat.factorial_pos j
  rw [Cconst, factorial_pow_eq, sq, ← mul_assoc, Nat.mul_div_cancel _ hsf]

lemma map_Rpoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) (k : ℕ) :
    (Rpoly c k).map f = Rpoly (f c) k := by
  simp [Rpoly, Polynomial.map_prod]

lemma map_Spoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (Spoly (R := R) k).map f = Spoly k := by
  simp [Spoly, Polynomial.map_prod]

/-- **The binomial determinant** (Prop. 3.11, Step 2). -/
theorem detBinom (hd1 : 1 ≤ d) (hdp : d < p) (k : Fin d → ℕ) (hk1 : ∀ j, 1 ≤ k j) (hk : ∀ j, k j ≤ p - 1) :
    (p : ℤ) ^ (d + 1).choose 2 ∣
        (Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ℤ)).det ∧
      (((Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ℤ)).det /
          (p : ℤ) ^ (d + 1).choose 2 : ℤ) : ZMod p) =
        (Cconst d : ZMod p) *
          (Matrix.of fun (r : Fin d) j => (-1 : ZMod p) ^ (k j - 1) * (((k j : ℕ) : ZMod p)⁻¹) ^ (r.val + 1)).det := by
  classical
  set q := (d + 1).choose 2 with hq
  have hqd : d ≤ q := by
    rw [hq, Nat.choose_succ_succ, Nat.choose_one_right]; omega
  set N := q + 1 with hN
  have hN0 : 0 < N := by omega
  haveI : NeZero (p ^ N) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨V, h, hV⟩ := exists_inv_family (N := N) hN0 hdp k hk
  obtain ⟨Γ₁, hdet, hΓ⟩ := det_binom_factor hN0 hd1 hdp k hk1 hk hV
  set MZ := Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ℤ) with hMZ
  have hcast : ((MZ.det : ℤ) : ZMod (p ^ N)) =
      (Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - k j) : ℕ) : ZMod (p ^ N))).det := by
    rw [show ((MZ.det : ℤ) : ZMod (p ^ N)) = (Int.castRingHom (ZMod (p ^ N))) MZ.det from rfl, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [hMZ]
  set Y := (∏ i : Fin d, (((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * ((i.val + 1 : ℕ) : ZMod (p ^ N))) *
      (Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N)))).det * Γ₁.det with hY
  set y : ℤ := (Y.val : ℤ) with hy
  have hYy : ((y : ℤ) : ZMod (p ^ N)) = Y := by rw [hy, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h1 : ((MZ.det : ℤ) : ZMod (p ^ N)) = (((p : ℤ) ^ q * y : ℤ) : ZMod (p ^ N)) := by
    rw [hcast, hdet]; push_cast; rw [hYy]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨t, ht⟩ := h1
  have hdecomp : MZ.det = (p : ℤ) ^ q * (y - p * t) := by
    rw [mul_sub, ← mul_assoc, ← pow_succ, ← hN]
    push_cast at ht
    linarith
  refine ⟨⟨_, hdecomp⟩, ?_⟩
  rw [hdecomp, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))]
  push_cast
  rw [ZMod.natCast_self, zero_mul, sub_zero]
  -- reduce `Y` modulo `p`
  set ψ := ZMod.castHom (dvd_pow_self p hN0.ne') (ZMod p) with hψ
  have hyψ : ((y : ℤ) : ZMod p) = ψ Y := by rw [← hYy, map_intCast]
  rw [hyψ, hY, map_mul, map_mul, map_prod, RingHom.map_det, RingHom.map_det]
  have hprod : ∏ i : Fin d, ψ ((((d * p).choose ((i.val + 1) * p) : ℕ) : ZMod (p ^ N)) * ((i.val + 1 : ℕ) : ZMod (p ^ N))) =
      ((∏ i ∈ range d, (i + 1) * d.choose (i + 1) : ℕ) : ZMod p) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => (i + 1) * d.choose (i + 1)) d, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_mul, map_natCast, map_natCast, choose_mul_modp]
    push_cast; ring
  have hW : (ψ.mapMatrix (Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod (p ^ N))))) =
      Matrix.vandermonde (fun i : Fin d => ((i.val + 1 : ℕ) : ZMod p)) := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.vandermonde_apply]
  have hΓ' : ψ.mapMatrix Γ₁ =
      Matrix.of fun (r : Fin d) j => (-1 : ZMod p) ^ (k j - 1) * (((k j : ℕ) : ZMod p)⁻¹) ^ (r.val + 1) := by
    refine Matrix.ext fun r j => ?_
    obtain ⟨t', ht'⟩ := hΓ r j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ht', map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero, Matrix.of_apply, ← Polynomial.coeff_map]
    refine coeff_G_modp (N := N) (hk1 j) (hk j) (h := (h j).map ψ) ?_ r.val (by have := r.isLt; omega)
    have := congrArg (Polynomial.map ψ) (hV j)
    rw [Polynomial.map_mul, map_Rpoly, map_natCast, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X] at this
    rw [show ((d * p : ℕ) : ZMod p) = 0 by rw [Nat.cast_mul, ZMod.natCast_self, mul_zero], Rpoly_zero_eq _ (hk1 j)]
      at this
    rw [Polynomial.map_mul, map_Spoly, ← this]
    ring
  rw [hprod, hW, hΓ', det_vandermonde_succ, Cconst_eq]
  push_cast; ring

end AlonTarsiFourP
