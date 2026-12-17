/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.UniversalSequence.SchurComplement
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Proposition 8.1: the universal sequence `T_n`

Over `ℚ` let `g(t) = det(y_u e^(t r_u) - 1)` (`gQ`, a power series in `t` over `ℚ[y, r]`) and
`T_n = (n!)^9 [∏ y^(n+1) r^n] 𝒩_n(0) 𝒩_n(2n-1) 𝒩_n(3n-1) 𝒩_n(4n-2)` (`Tn`), where `𝒩_n = g^n g'` and `𝒩_n(k)` is
its coefficient of `t^k`; this is the coefficient of `a^(2n-1) c^(3n-1) d^(4n-2)` in `Θ Ψ^n` of Section 8.1.

* `HRel q F F̄`: for every monomial `m` with phase exponents `< q`, `m_r! [m] F` is an integer `Z m` whose residue is
  `m_r! [m] F̄`; this relation between polynomials over `ℚ` and over `𝔽_q` is closed under sums and products (the
  multinomial coefficients are integers), and holds between `e^(t r)` and `E(t r)` coefficientwise.
* `Tn_int`: `T_n ∈ ℤ`; `Tn_mod`: `T_(p-1) ≡ -Γ_p (mod p)`.
* `prop81`: **Proposition 8.1**, `c_p ≡ -T_(p-1)/45` and, from Theorem 1.1, `D_4p/p^17 ≡ -(96/5) T_(p-1) (mod p)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

/-- The flat ring over `ℚ`. -/
abbrev FRingQ := MvPolynomial FVar ℚ

/-- `e^(t c) = ∑_k c^k t^k / k!`. -/
noncomputable def expQ (c : FRingQ) : PowerSeries FRingQ := PowerSeries.mk fun k => C ((k ! : ℚ)⁻¹) * c ^ k

/-- `g(t) = det(y_u e^(t r_u) - 1)`. -/
noncomputable def gQ : PowerSeries FRingQ :=
  (Matrix.of fun i j : Fin 3 => PowerSeries.C (X (Sum.inl (i, j)) : FRingQ) * expQ (X (Sum.inr (i, j))) - 1).det

/-- `𝒩_n = g^n g'`. -/
noncomputable def NQ (n : ℕ) : PowerSeries FRingQ := gQ ^ n * PowerSeries.derivative gQ

/-- The exponent of `∏ y^(n+1) r^n`. -/
noncomputable def mStarN (n : ℕ) : FVar →₀ ℕ :=
  Finsupp.sumElim (Finsupp.equivFunOnFinite.symm fun _ => n + 1) (Finsupp.equivFunOnFinite.symm fun _ => n)

/-- **The universal sequence** `T_n = (n!)^9 [∏ y^(n+1) r^n a^(2n-1) c^(3n-1) d^(4n-2)] Θ Ψ^n`. -/
noncomputable def Tn (n : ℕ) : ℚ :=
  ((n ! : ℚ)) ^ 9 * (PowerSeries.coeff 0 (NQ n) * PowerSeries.coeff (2 * n - 1) (NQ n) *
    PowerSeries.coeff (3 * n - 1) (NQ n) * PowerSeries.coeff (4 * n - 2) (NQ n)).coeff (mStarN n)

/-- The factorial weight `∏_u m_(r_u)!`. -/
def rfac (m : FVar →₀ ℕ) : ℕ := ∏ u : Fin 3 × Fin 3, (m (Sum.inr u))!

section HRel

variable (q : ℕ) [hq : Fact q.Prime]

/-- The relation between a polynomial over `ℚ` and one over `𝔽_q`. -/
def HRel (F : FRingQ) (F' : FRing q) : Prop :=
  ∃ Z : (FVar →₀ ℕ) → ℤ, ∀ m : FVar →₀ ℕ, (∀ u, m (Sum.inr u) < q) →
    (rfac m : ℚ) * F.coeff m = Z m ∧ ((Z m : ZMod q) = (rfac m : ZMod q) * F'.coeff m)

variable {q}

lemma HRel.add {F G : FRingQ} {F' G' : FRing q} (h1 : HRel q F F') (h2 : HRel q G G') :
    HRel q (F + G) (F' + G') := by
  obtain ⟨Z1, h1⟩ := h1
  obtain ⟨Z2, h2⟩ := h2
  refine ⟨Z1 + Z2, fun m hm => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.coeff_add, mul_add, (h1 m hm).1, (h2 m hm).1, Pi.add_apply]; push_cast; ring
  · rw [MvPolynomial.coeff_add, mul_add, ← (h1 m hm).2, ← (h2 m hm).2, Pi.add_apply]; push_cast; ring

lemma HRel.neg {F : FRingQ} {F' : FRing q} (h1 : HRel q F F') : HRel q (-F) (-F') := by
  obtain ⟨Z1, h1⟩ := h1
  refine ⟨-Z1, fun m hm => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.coeff_neg, mul_neg, (h1 m hm).1, Pi.neg_apply, Int.cast_neg]
  · rw [MvPolynomial.coeff_neg, mul_neg, ← (h1 m hm).2, Pi.neg_apply, Int.cast_neg]

lemma HRel.sub {F G : FRingQ} {F' G' : FRing q} (h1 : HRel q F F') (h2 : HRel q G G') :
    HRel q (F - G) (F' - G') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h1.add h2.neg

lemma HRel.zero : HRel q 0 0 := ⟨fun _ => 0, fun m _ => by simp⟩

lemma HRel.sum {ι : Type*} (s : Finset ι) {F : ι → FRingQ} {F' : ι → FRing q} (h : ∀ i ∈ s, HRel q (F i) (F' i)) :
    HRel q (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HRel.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma HRel.natCast (n : ℕ) : HRel q (n : FRingQ) (n : FRing q) := by
  classical
  refine ⟨fun m => if m = 0 then n else 0, fun m _ => ?_⟩
  have h1 : ((n : FRingQ)).coeff m = if m = 0 then (n : ℚ) else 0 := by
    rw [← map_natCast (C : ℚ →+* FRingQ), coeff_C]; simp [eq_comm]
  have h2 : ((n : FRing q)).coeff m = if m = 0 then (n : ZMod q) else 0 := by
    rw [← map_natCast (C : ZMod q →+* FRing q), coeff_C]; simp [eq_comm]
  dsimp only
  rw [h1, h2]
  by_cases h : m = 0
  · subst h; simp [rfac]
  · rw [if_neg h, if_neg h, if_neg h]; simp

lemma HRel.one : HRel q 1 1 := by simpa using HRel.natCast (q := q) 1

lemma HRel.X_inl (u : Fin 3 × Fin 3) : HRel q (X (Sum.inl u)) (X (Sum.inl u)) := by
  classical
  refine ⟨fun m => if Finsupp.single (Sum.inl u) 1 = m then 1 else 0, fun m _ => ?_⟩
  dsimp only
  rw [coeff_X', coeff_X']
  by_cases h : Finsupp.single (Sum.inl u) 1 = m
  · subst h
    simp [rfac]
  · simp [h]

lemma rfac_single_inr (u : Fin 3 × Fin 3) (k : ℕ) : rfac (Finsupp.single (Sum.inr u) k) = k ! := by
  classical
  rw [rfac, Finset.prod_eq_single u]
  · simp
  · intro v _ hv
    rw [Finsupp.single_apply, if_neg (fun h => hv (Sum.inr_injective h).symm), Nat.factorial_zero]
  · simp

/-- `r^k/k!` over `ℚ` and `[u^k] E(r u)` over `𝔽_q`. -/
lemma HRel.expTerm (u : Fin 3 × Fin 3) (k : ℕ) :
    HRel q (C ((k ! : ℚ)⁻¹) * X (Sum.inr u) ^ k)
      ((expSeries q (X (Sum.inr u) : FRing q)).coeff k) := by
  classical
  refine ⟨fun m => if Finsupp.single (Sum.inr u) k = m then 1 else 0, fun m hm => ?_⟩
  dsimp only
  rw [expSeries_coeff, C_mul_X_pow_eq_monomial, coeff_monomial]
  by_cases h1 : Finsupp.single (Sum.inr u) k = m
  · subst h1
    have hk : k < q := by simpa using hm u
    rw [if_pos rfl, if_pos rfl, if_pos hk, rfac_single_inr, MvPolynomial.algebraMap_eq,
      C_mul_X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    refine ⟨?_, ?_⟩
    · rw [mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos k).ne')]; simp
    · rw [mul_inv_cancel₀ (factorial_ne_zero_of_lt_p hk)]; simp
  · rw [if_neg h1, if_neg h1, mul_zero, Int.cast_zero]
    refine ⟨rfl, ?_⟩
    split_ifs with hk
    · rw [MvPolynomial.algebraMap_eq, C_mul_X_pow_eq_monomial, coeff_monomial, if_neg h1, mul_zero]; simp
    · simp

/-- The multinomial identity `(m₁ + m₂)_r! = mult · m₁_r! · m₂_r!`. -/
lemma rfac_add (m1 m2 : FVar →₀ ℕ) :
    rfac (m1 + m2) = (∏ u : Fin 3 × Fin 3, (m1 (Sum.inr u) + m2 (Sum.inr u)).choose (m1 (Sum.inr u))) *
      rfac m1 * rfac m2 := by
  rw [rfac, rfac, rfac, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finsupp.add_apply, mul_assoc, ← Nat.add_choose_mul_factorial_mul_factorial (m1 (Sum.inr u)) (m2 (Sum.inr u)),
    Nat.choose_symm_add]
  ring

lemma HRel.mul {F G : FRingQ} {F' G' : FRing q} (h1 : HRel q F F') (h2 : HRel q G G') :
    HRel q (F * G) (F' * G') := by
  classical
  obtain ⟨Z1, h1⟩ := h1
  obtain ⟨Z2, h2⟩ := h2
  refine ⟨fun m => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
    (∏ u : Fin 3 × Fin 3, (x.1 (Sum.inr u) + x.2 (Sum.inr u)).choose (x.1 (Sum.inr u)) : ℕ) * Z1 x.1 * Z2 x.2,
    fun m hm => ⟨?_, ?_⟩⟩
  · rw [coeff_mul, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hb1 : ∀ u, x.1 (Sum.inr u) < q := fun u => by
      have := hm u; rw [← hx'] at this; simp at this; omega
    have hb2 : ∀ u, x.2 (Sum.inr u) < q := fun u => by
      have := hm u; rw [← hx'] at this; simp at this; omega
    rw [← (h1 x.1 hb1).1, ← (h2 x.2 hb2).1, ← hx', rfac_add]
    push_cast
    ring
  · rw [coeff_mul, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hb1 : ∀ u, x.1 (Sum.inr u) < q := fun u => by
      have := hm u; rw [← hx'] at this; simp at this; omega
    have hb2 : ∀ u, x.2 (Sum.inr u) < q := fun u => by
      have := hm u; rw [← hx'] at this; simp at this; omega
    rw [(h1 x.1 hb1).2, (h2 x.2 hb2).2, ← hx', rfac_add]
    push_cast
    ring

/-- The coefficientwise relation between a power series over `ℚ` and a polynomial over `𝔽_q`. -/
def HRelT (F : PowerSeries FRingQ) (F' : Polynomial (FRing q)) : Prop :=
  ∀ k, HRel q (PowerSeries.coeff k F) (F'.coeff k)

lemma HRelT.add {F G : PowerSeries FRingQ} {F' G' : Polynomial (FRing q)} (h1 : HRelT F F') (h2 : HRelT G G') :
    HRelT (F + G) (F' + G') := fun k => by
  rw [map_add, Polynomial.coeff_add]; exact (h1 k).add (h2 k)

lemma HRelT.neg {F : PowerSeries FRingQ} {F' : Polynomial (FRing q)} (h1 : HRelT F F') : HRelT (-F) (-F') :=
  fun k => by rw [map_neg, Polynomial.coeff_neg]; exact (h1 k).neg

lemma HRelT.sub {F G : PowerSeries FRingQ} {F' G' : Polynomial (FRing q)} (h1 : HRelT F F') (h2 : HRelT G G') :
    HRelT (F - G) (F' - G') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h1.add h2.neg

lemma HRelT.mul {F G : PowerSeries FRingQ} {F' G' : Polynomial (FRing q)} (h1 : HRelT F F') (h2 : HRelT G G') :
    HRelT (F * G) (F' * G') := fun k => by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  exact HRel.sum _ fun x _ => (h1 x.1).mul (h2 x.2)

lemma HRelT.one : HRelT (1 : PowerSeries FRingQ) (1 : Polynomial (FRing q)) := fun k => by
  rw [PowerSeries.coeff_one, Polynomial.coeff_one]
  by_cases h : k = 0
  · simp only [h, if_true]; exact HRel.one
  · rw [if_neg h, if_neg h]; exact HRel.zero

lemma HRelT.prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries FRingQ} {F' : ι → Polynomial (FRing q)}
    (h : ∀ i ∈ s, HRelT (F i) (F' i)) : HRelT (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HRelT.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma HRelT.pow {F : PowerSeries FRingQ} {F' : Polynomial (FRing q)} (h : HRelT F F') (n : ℕ) :
    HRelT (F ^ n) (F' ^ n) := by
  have := HRelT.prod (Finset.range n) (F := fun _ => F) (F' := fun _ => F') (fun _ _ => h)
  simpa using this

lemma HRelT.sum {ι : Type*} (s : Finset ι) {F : ι → PowerSeries FRingQ} {F' : ι → Polynomial (FRing q)}
    (h : ∀ i ∈ s, HRelT (F i) (F' i)) : HRelT (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := fun k => by
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact HRel.sum _ fun i hi => h i hi k

lemma HRelT.derivative {F : PowerSeries FRingQ} {F' : Polynomial (FRing q)} (h : HRelT F F') :
    HRelT (PowerSeries.derivative F) (Polynomial.derivative F') := fun k => by
  rw [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]
  have := (h (k + 1)).mul (HRel.natCast (q := q) (k + 1))
  simpa using this

lemma HRelT.det {n : ℕ} {M : Matrix (Fin n) (Fin n) (PowerSeries FRingQ)} {M' : Matrix (Fin n) (Fin n) (Polynomial (FRing q))}
    (h : ∀ i j, HRelT (M i j) (M' i j)) : HRelT M.det M'.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine HRelT.sum _ fun τ _ => ?_
  have hp := HRelT.prod univ (F := fun i => M (τ i) i) (F' := fun i => M' (τ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
  · simpa using hp
  · rw [show ((-1 : ℤˣ) • ∏ i, M (τ i) i) = -∏ i, M (τ i) i by simp,
      show ((-1 : ℤˣ) • ∏ i, M' (τ i) i) = -∏ i, M' (τ i) i by simp]
    exact hp.neg

lemma HRelT.entry (i j : Fin 3) :
    HRelT (PowerSeries.C (X (Sum.inl (i, j)) : FRingQ) * expQ (X (Sum.inr (i, j))) - 1)
      (Polynomial.C (X (Sum.inl (i, j))) * expSeries q (X (Sum.inr (i, j)) : FRing q) - 1) := by
  refine HRelT.sub (fun k => ?_) HRelT.one
  rw [PowerSeries.coeff_C_mul, Polynomial.coeff_C_mul, expQ, PowerSeries.coeff_mk]
  exact (HRel.X_inl (i, j)).mul (HRel.expTerm (i, j) k)

lemma HRelT.g : HRelT gQ (gE q) := HRelT.det fun i j => by simpa using HRelT.entry (q := q) i j

end HRel

lemma rfac_mStarN (n : ℕ) : rfac (mStarN n) = (n !) ^ 9 := by
  simp [rfac, mStarN, Finset.prod_const]

/-- The relation for the product of the four coefficients. -/
lemma HRel_Tn (q : ℕ) [Fact q.Prime] (n : ℕ) :
    HRel q (PowerSeries.coeff 0 (NQ n) * PowerSeries.coeff (2 * n - 1) (NQ n) *
      PowerSeries.coeff (3 * n - 1) (NQ n) * PowerSeries.coeff (4 * n - 2) (NQ n))
      ((gE q ^ n * Polynomial.derivative (gE q)).coeff 0 * (gE q ^ n * Polynomial.derivative (gE q)).coeff (2 * n - 1) *
        (gE q ^ n * Polynomial.derivative (gE q)).coeff (3 * n - 1) *
          (gE q ^ n * Polynomial.derivative (gE q)).coeff (4 * n - 2)) := by
  have hN : HRelT (NQ n) (gE q ^ n * Polynomial.derivative (gE q)) := (HRelT.g.pow n).mul HRelT.g.derivative
  exact (((hN 0).mul (hN _)).mul (hN _)).mul (hN _)

/-- **Proposition 8.1, integrality**: `T_n ∈ ℤ`. -/
theorem Tn_int (n : ℕ) : ∃ z : ℤ, Tn n = z := by
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 1)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Z, hZ⟩ := HRel_Tn q n
  refine ⟨Z (mStarN n), ?_⟩
  have := (hZ (mStarN n) (fun u => by simp [mStarN]; omega)).1
  rw [rfac_mStarN] at this
  rw [Tn]
  exact_mod_cast this

variable {p : ℕ} [hp : Fact p.Prime]

lemma mStarN_pred : mStarN (p - 1) = mStar p := by
  have := hp.out.one_lt
  rw [mStarN, mStar, Nat.sub_add_cancel this.le]

/-- `T_(p-1) ≡ -Γ_p (mod p)`. -/
theorem Tn_mod (hp7 : 7 ≤ p) : ∃ z : ℤ, Tn (p - 1) = z ∧ (z : ZMod p) = -gammaP p := by
  obtain ⟨Z, hZ⟩ := HRel_Tn p (p - 1)
  have hm := hZ (mStarN (p - 1)) (fun u => by simp [mStarN]; omega)
  rw [rfac_mStarN, show 2 * (p - 1) - 1 = 2 * p - 3 by omega, show 3 * (p - 1) - 1 = 3 * p - 4 by omega,
    show 4 * (p - 1) - 2 = 4 * p - 6 by omega] at hm
  refine ⟨Z (mStarN (p - 1)), ?_, ?_⟩
  · rw [Tn, show 2 * (p - 1) - 1 = 2 * p - 3 by omega, show 3 * (p - 1) - 1 = 3 * p - 4 by omega,
      show 4 * (p - 1) - 2 = 4 * p - 6 by omega, ← hm.1]
    push_cast; ring
  · rw [hm.2, mStarN_pred, gammaP, calNE]
    push_cast
    rw [ZMod.wilsons_lemma]
    ring

/-- **Proposition 8.1.** For `p ≥ 7`, `T_(p-1)` is an integer `z` with `c_p ≡ -z/45 (mod p)`, and, given Theorem 1.1
at `p`, `D_4p/p^17 ≡ -(96/5) z (mod p)`. -/
theorem prop81 (hp7 : 7 ≤ p) : ∃ z : ℤ, Tn (p - 1) = z ∧ cp p = -(z : ZMod p) / 45 ∧
    (MainCongruence p → (((D (4 * p) / (p : ℤ) ^ 17 : ℤ)) : ZMod p) = -(96 / 5 : ZMod p) * z) := by
  obtain ⟨z, hz, hzmod⟩ := Tn_mod hp7
  have hg := gammaP_eq hp7
  have h45 : (45 : ZMod p) ≠ 0 := by
    intro h
    have : ((45 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hpr := hp.out
    have : p ∣ 3 ^ 2 * 5 := by norm_num; exact this
    rcases (Nat.Prime.dvd_mul hpr).mp this with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hc : cp p = -(z : ZMod p) / 45 := by
    rw [hzmod, hg]; field_simp
  refine ⟨z, hz, hc, fun hmain => ?_⟩
  rw [hmain.2, hc]
  field_simp
  ring

end AlonTarsiFourP
