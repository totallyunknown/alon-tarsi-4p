/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.WeightedCoefficients.Transport
import AlonTarsiFourP.Basic.Statements

/-!
# The common factor in group rings (Proposition 2.4)

**Proposition 2.4** (`groupRing_pow_dvd`, `groupRing`): let `Y` be an `n × n` matrix of elements of an abelian group
`Γ` of exponent `p` and `X_ij = Y_ij - 1` in `ℤ[Γ]`. Then `det(X)^s ∈ p^(B_n(s)) ℤ[Γ]`.

## Proof (as in the paper)

* `(z - 1)^p - (z^p - 1) = p (z - 1) h(z)` with `h ∈ ℤ[z]` (`exists_frob_poly`), so `X = y - 1` satisfies
  `X^p = p X h(y)` and `X^(1 + k(p-1)) ∈ p^k ℤ[Γ]`; hence `X^a ∈ p^⌊(a-1)/(p-1)⌋ ℤ[Γ]` (`pow_dvd_X_pow`).
* Legendre: `v_p(a!) ≤ (a - 1)/(p - 1)`, so every monomial `X^M` lies in `p^(v_p(M!)) ℤ[Γ]`.
* The coefficient of `X^M` in `det(X)^s` is `c_s(M) = G_s(M)/M!`, and `p^B_n(s) ∣ G_s(M)` (Proposition 2.2), so
  `p^B_n(s)` divides `p^(v_p(M!)) c_s(M)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(z - 1)^p - (z^p - 1) = p (z - 1) h(z)` for some `h ∈ ℤ[z]`. -/
lemma exists_frob_poly : ∃ h : Polynomial ℤ,
    (Polynomial.X - 1) ^ p - (Polynomial.X ^ p - 1) = (p : Polynomial ℤ) * ((Polynomial.X - 1) * h) := by
  set f : Polynomial ℤ := (Polynomial.X - 1) ^ p - (Polynomial.X ^ p - 1) with hf
  have hmap : Polynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
    rw [hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, sub_pow_char, one_pow, sub_self]
  have hcoeff : ∀ k, (p : ℤ) ∣ f.coeff k := by
    intro k
    have := congrArg (fun g => Polynomial.coeff g k) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨g, hg⟩ := (Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) f).2 hcoeff
  have hroot : g.IsRoot 1 := by
    have h1 : f.eval 1 = 0 := by simp [hf, hp.out.ne_zero]
    rw [hg, Polynomial.eval_mul, Polynomial.eval_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨h, hh⟩ := (Polynomial.dvd_iff_isRoot).2 hroot
  refine ⟨h, ?_⟩
  rw [hg, hh, map_one, ← Polynomial.C_eq_natCast]

section GroupRingSec

variable {Γ : Type*} [CommGroup Γ]

/-- `X = y - 1` satisfies `X^p = p X h(y)`. -/
lemma X_pow_p (hΓ : ∀ γ : Γ, γ ^ p = 1) (y : Γ) :
    ∃ c : MonoidAlgebra ℤ Γ, (MonoidAlgebra.of ℤ Γ y - 1) ^ p = (p : MonoidAlgebra ℤ Γ) * ((MonoidAlgebra.of ℤ Γ y - 1) * c) := by
  obtain ⟨h, hh⟩ := exists_frob_poly (p := p)
  refine ⟨Polynomial.aeval (MonoidAlgebra.of ℤ Γ y) h, ?_⟩
  have := congrArg (Polynomial.aeval (MonoidAlgebra.of ℤ Γ y)) hh
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, map_natCast] at this
  rw [← map_pow, hΓ, map_one, sub_self, sub_zero] at this
  exact this

/-- If `x^p = p x c`, then `x^(1 + k(p-1)) ∈ p^k x R`. -/
lemma pow_aux {R : Type*} [CommRing R] (x c : R) (hx : x ^ p = (p : R) * (x * c)) (k : ℕ) :
    ∃ z : R, x ^ (1 + k * (p - 1)) = (p : R) ^ k * (x * z) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    have h1 : x ^ (1 + (k + 1) * (p - 1)) = x ^ (1 + k * (p - 1)) * x ^ (p - 1) := by
      rw [← pow_add]; congr 1; ring
    have h2 : x ^ (p - 1) * x = x ^ p := by
      rw [← pow_succ]; congr 1; omega
    refine ⟨z * c, ?_⟩
    rw [h1, hz]
    calc (p : R) ^ k * (x * z) * x ^ (p - 1) = (p : R) ^ k * z * (x ^ (p - 1) * x) := by ring
      _ = (p : R) ^ (k + 1) * (x * (z * c)) := by rw [h2, hx]; ring

/-- `X^(1 + k(p-1)) ∈ p^k X ℤ[Γ]`. -/
lemma pow_dvd_X_pow_aux (hΓ : ∀ γ : Γ, γ ^ p = 1) (y : Γ) (k : ℕ) :
    ∃ z : MonoidAlgebra ℤ Γ, (MonoidAlgebra.of ℤ Γ y - 1) ^ (1 + k * (p - 1)) =
      (p : MonoidAlgebra ℤ Γ) ^ k * ((MonoidAlgebra.of ℤ Γ y - 1) * z) := by
  obtain ⟨c, hc⟩ := X_pow_p hΓ y
  exact pow_aux _ c hc k

/-- If `x^p = p x c`, then `x^a ∈ p^⌊(a-1)/(p-1)⌋ R`. -/
lemma pow_dvd_aux {R : Type*} [CommRing R] (x c : R) (hx : x ^ p = (p : R) * (x * c)) (a : ℕ) :
    (p : R) ^ ((a - 1) / (p - 1)) ∣ x ^ a := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  obtain ⟨z, hz⟩ := pow_aux x c hx ((a - 1) / (p - 1))
  obtain ⟨r, hr⟩ : ∃ r, a = 1 + (a - 1) / (p - 1) * (p - 1) + r :=
    ⟨a - (1 + (a - 1) / (p - 1) * (p - 1)), by have := Nat.div_mul_le_self (a - 1) (p - 1); omega⟩
  have h1 : x ^ a = x ^ (1 + (a - 1) / (p - 1) * (p - 1)) * x ^ r := by
    rw [← pow_add, ← hr]
  rw [h1, hz]
  exact Dvd.dvd.mul_right (dvd_mul_right _ _) _

/-- `X^a ∈ p^⌊(a-1)/(p-1)⌋ ℤ[Γ]`. -/
lemma pow_dvd_X_pow (hΓ : ∀ γ : Γ, γ ^ p = 1) (y : Γ) (a : ℕ) :
    (p : MonoidAlgebra ℤ Γ) ^ ((a - 1) / (p - 1)) ∣ (MonoidAlgebra.of ℤ Γ y - 1) ^ a := by
  obtain ⟨c, hc⟩ := X_pow_p hΓ y
  exact pow_dvd_aux _ c hc a

/-- Legendre: `v_p(a!) ≤ ⌊(a-1)/(p-1)⌋`. -/
lemma padicValNat_factorial_le (a : ℕ) : padicValNat p a ! ≤ (a - 1) / (p - 1) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.pos_iff_ne_zero.1 ha)
  rw [Nat.le_div_iff_mul_le (by have := hp.out.two_le; omega)]
  rw [mul_comm]; omega

lemma pow_padicValNat_dvd_X_pow (hΓ : ∀ γ : Γ, γ ^ p = 1) (y : Γ) (a : ℕ) :
    (p : MonoidAlgebra ℤ Γ) ^ padicValNat p a ! ∣ (MonoidAlgebra.of ℤ Γ y - 1) ^ a :=
  (pow_dvd_pow _ (padicValNat_factorial_le a)).trans (pow_dvd_X_pow hΓ y a)

/-- **Proposition 2.4.** Let `Y` be an `n × n` matrix of elements of an abelian group `Γ` of exponent `p` and
`X_ij = Y_ij - 1` in `ℤ[Γ]`. Then `det(X)^s ∈ p^(B_n(s)) ℤ[Γ]` for every `s ≥ 0`. -/
theorem groupRing_pow_dvd (hΓ : ∀ γ : Γ, γ ^ p = 1) {n : ℕ} (s : ℕ) (Y : Matrix (Fin n) (Fin n) Γ) :
    (p : MonoidAlgebra ℤ Γ) ^ B p n s ∣
      (Matrix.of fun i j => (MonoidAlgebra.of ℤ Γ (Y i j) - 1 : MonoidAlgebra ℤ Γ)).det ^ s := by
  classical
  set R := MonoidAlgebra ℤ Γ
  set x : Fin n × Fin n → R := fun w => MonoidAlgebra.of ℤ Γ (Y w.1 w.2) - 1
  have hdet : (Matrix.of fun i j => (MonoidAlgebra.of ℤ Γ (Y i j) - 1 : R)).det ^ s = aeval x (detX n ^ s) := by
    rw [map_pow, detX, AlgHom.map_det]
    congr 2
    ext i j
    simp [x, Matrix.mvPolynomialX]
  rw [hdet, (detX n ^ s).as_sum, map_sum]
  refine Finset.dvd_sum fun M _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  set T : Matrix (Fin n) (Fin n) ℕ := fun i j => M (i, j)
  have hMT : M = expOf T := by ext w; rfl
  -- `X^M ∈ p^(v_p(M!))`
  have hX : (p : R) ^ (∑ w, padicValNat p (M w)!) ∣ ∏ w, x w ^ M w := by
    rw [← prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun w _ => pow_padicValNat_dvd_X_pow hΓ _ _
  -- `p^B ∣ p^(v_p(M!)) c_s(M)` in `ℤ`
  have hG := pow_B_dvd_G (p := p) s T
  set v := ∑ w, padicValNat p (M w)!
  have hfact : ∏ i, ∏ j, ((T i j)! : ℤ) = (p : ℤ) ^ v * ((∏ w, (M w)! / p ^ padicValNat p (M w)! : ℕ) : ℤ) := by
    rw [← Fintype.prod_prod_type (f := fun w => ((M w)! : ℤ))]
    have : ∀ w, ((M w)! : ℤ) = (p : ℤ) ^ padicValNat p (M w)! * ((M w)! / p ^ padicValNat p (M w)! : ℕ) :=
      fun w => by exact_mod_cast (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    rw [prod_congr rfl fun w _ => this w, prod_mul_distrib, prod_pow_eq_pow_sum]
    push_cast; rfl
  have hcop : IsCoprime ((p : ℤ) ^ B p n s) ((∏ w, (M w)! / p ^ padicValNat p (M w)! : ℕ) : ℤ) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    refine Nat.Coprime.prod_right fun w _ => ?_
    exact (Nat.coprime_comm.1 ((hp.out.coprime_iff_not_dvd).2 (by
      intro h
      have := pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero (M w))
      apply this
      rw [pow_succ]
      exact Nat.mul_dvd_of_dvd_div pow_padicValNat_dvd h))).symm
  rw [G_eq, hfact] at hG
  have hG' : (p : ℤ) ^ B p n s ∣ (p : ℤ) ^ v * detCoeff s T := by
    refine hcop.dvd_of_dvd_mul_left ?_
    have : (p : ℤ) ^ v * ((∏ w, (M w)! / p ^ padicValNat p (M w)! : ℕ) : ℤ) * detCoeff s T =
        ((∏ w, (M w)! / p ^ padicValNat p (M w)! : ℕ) : ℤ) * ((p : ℤ) ^ v * detCoeff s T) := by ring
    rwa [this] at hG
  have hc : (detX n ^ s).coeff M = detCoeff s T := by rw [hMT]; rfl
  obtain ⟨e, he⟩ := hG'
  obtain ⟨z, hz⟩ := hX
  refine ⟨(e : R) * z, ?_⟩
  rw [hz, hc, eq_intCast (algebraMap ℤ R)]
  have := congrArg (Int.cast : ℤ → R) he
  push_cast at this
  linear_combination z * this

end GroupRingSec

/-- **Proposition 2.4** in the form of `GroupRingStatement`. -/
theorem groupRing (p : ℕ) : GroupRingStatement p := by
  intro hpr Γ _ hΓ n s Y
  have : Fact p.Prime := ⟨hpr⟩
  exact groupRing_pow_dvd hΓ s Y

end AlonTarsiFourP
