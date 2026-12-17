/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.UniversalSequence.Degrees

/-!
# Proposition 8.1, fourth step: the Schur complement and `Γ_p = 45 c_p`

* `flat_detSeries`: after `flatY`, `det(y_e E(r_e u) B̂_e(u))` becomes `g_E(u) = det(y_u E(r_u u) - 1)`, the
  `3 × 3` determinant of Section 8.1 with `E(z) = ∑_(k ≤ b) z^k/k!` (Schur complement at the corner, `det_border`).
* `gammaP p = [∏ y^p r^b] 𝒩(0) 𝒩(2b-1) 𝒩(3b-1) 𝒩(4b-2)`, with `𝒩 = g_E^b g_E'` and `𝒩(k) = [u^k] 𝒩`; this is
  the number `Γ_p` of the proof of Proposition 8.1 (the extraction of `a^(2b-1) c^(3b-1) d^(4b-2)` from
  `𝒩(0) 𝒩(a) 𝒩(c) 𝒩(d)`).
* `gammaP_eq` (core of **Proposition 8.1**): `Γ_p = 45 c_p` for `p ≥ 7`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- A determinant with first row and first column equal to `1` is the determinant of the inner block minus `1`. -/
lemma det_border {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (h0 : ∀ j, M 0 j = 1) (h1 : ∀ i, M i 0 = 1) :
    M.det = (Matrix.of fun i j : Fin 3 => M i.succ j.succ - 1).det := by
  set B : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => if i = 0 then M i j else M i j - M 0 j
  have hB : M.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0 (by simp) fun i j => ?_
    by_cases hi : i = 0
    · subst hi; simp [B]
    · simp [B, hi]
  rw [hB, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin 3, B i.succ 0 = 0 := fun i => by simp [B, Fin.succ_ne_zero, h0, h1]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, B, Matrix.of_apply, h0, Fin.succAbove_zero]
  rw [if_pos trivial, one_mul]
  refine congrArg (fun N : Matrix (Fin 3) (Fin 3) R => N.det) (Matrix.ext fun i j => ?_)
  simp [Fin.succ_ne_zero, h0]

/-- `g_E(u) = det(y_u E(r_u u) - 1)` over `𝔽_p[y, r]`. -/
noncomputable def gE (p : ℕ) [Fact p.Prime] : Polynomial (FRing p) :=
  (Matrix.of fun i j : Fin 3 =>
    Polynomial.C (X (Sum.inl (i, j))) * expSeries p (X (Sum.inr (i, j)) : FRing p) - 1).det

lemma flatC_phaseVar (e : Fin 4 × Fin 4) :
    flatC (phaseVar p 3 e) = if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then X (Sum.inr (e.1.pred h.1, e.2.pred h.2)) else 0 := by
  rw [phaseVar]
  split_ifs
  · simp [flatC]
  · exact map_zero _

lemma map_flatC_normSeries (e : Fin 4 × Fin 4) :
    (normSeries p 3 e).map (flatC (p := p) : CRing p 3 →+* FRing p) = 1 := by
  rw [normSeries, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  split_ifs
  · exact Polynomial.map_zero _
  · simp [flatC]

lemma map_flatY_entrySeries (e : Fin 4 × Fin 4) :
    (entrySeries p 3 e).map (flatY (p := p)) =
      Polynomial.C (yvB e) * expSeries p (flatC (phaseVar p 3 e)) := by
  rw [entrySeries, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
  have h1 : (flatY (p := p)).comp (C : CRing p 3 →+* YRing p 3) = (flatC (p := p) : CRing p 3 →+* FRing p) := by
    ext x <;> simp [flatY]
  rw [h1, Polynomial.map_mul, map_flatC_normSeries, mul_one, map_expSeries]
  simp [flatY]

lemma flat_detSeries : (detSeries p 3).map (flatY (p := p)) = gE p := by
  rw [detSeries, map_det_poly, det_border]
  · rw [gE]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, map_flatY_entrySeries, flatC_phaseVar, yvB]
    simp [Fin.succ_ne_zero]
  · intro j
    simp [map_flatY_entrySeries, flatC_phaseVar, yvB, expSeries_zero]
  · intro i
    simp [map_flatY_entrySeries, flatC_phaseVar, yvB, expSeries_zero]

/-- `𝒩 = g_E^b g_E'`. -/
noncomputable def calNE (p : ℕ) [Fact p.Prime] : Polynomial (FRing p) := gE p ^ (p - 1) * Polynomial.derivative (gE p)

/-- `Γ_p = [∏ y^p r^b] 𝒩(0) 𝒩(2b-1) 𝒩(3b-1) 𝒩(4b-2)`. -/
noncomputable def gammaP (p : ℕ) [Fact p.Prime] : ZMod p :=
  ((calNE p).coeff 0 * (calNE p).coeff (2 * p - 3) * (calNE p).coeff (3 * p - 4) *
    (calNE p).coeff (4 * p - 6)).coeff (mStar p)

/-- The index vector `(b, 2, 3, 5)`. -/
def l8 (p : ℕ) : Fin 4 → ℕ := ![p - 1, 2, 3, 5]

lemma Pprod_l8 (hp7 : 7 ≤ p) {R : Type*} [CommRing R] [Algebra (ZMod p) R] (A : Polynomial R) :
    Pprod p (l8 p) A = algebraMap (ZMod p) R (-(30 : ZMod p))⁻¹ *
      ((A ^ (p - 1) * Polynomial.derivative A).coeff 0 * (A ^ (p - 1) * Polynomial.derivative A).coeff (2 * p - 3) *
        (A ^ (p - 1) * Polynomial.derivative A).coeff (3 * p - 4) *
          (A ^ (p - 1) * Polynomial.derivative A).coeff (4 * p - 6)) := by
  have i0 : (((0 : Fin 4) : ℕ) + 1) * p - l8 p 0 = 1 := by simp [l8]; omega
  have i1 : (((1 : Fin 4) : ℕ) + 1) * p - l8 p 1 = 2 * p - 2 := by simp [l8]
  have i2 : (((2 : Fin 4) : ℕ) + 1) * p - l8 p 2 = 3 * p - 3 := by simp [l8]
  have i3 : (((3 : Fin 4) : ℕ) + 1) * p - l8 p 3 = 4 * p - 5 := by simp [l8]
  rw [Pprod, Fin.prod_univ_four, i0, i1, i2, i3]
  simp only [P]
  have hc : ((1 : ℕ) : ZMod p)⁻¹ * ((2 * p - 2 : ℕ) : ZMod p)⁻¹ * ((3 * p - 3 : ℕ) : ZMod p)⁻¹ *
      ((4 * p - 5 : ℕ) : ZMod p)⁻¹ = (-(30 : ZMod p))⁻¹ := by
    have h2 : ((2 * p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    have h3 : ((3 * p - 3 : ℕ) : ZMod p) = -3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    have h5 : ((4 * p - 5 : ℕ) : ZMod p) = -5 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    rw [h2, h3, h5, Nat.cast_one, inv_one, one_mul, ← mul_inv, ← mul_inv]
    congr 1; ring
  rw [show 1 - 1 = 0 from rfl, show 2 * p - 2 - 1 = 2 * p - 3 by omega, show 3 * p - 3 - 1 = 3 * p - 4 by omega,
    show 4 * p - 5 - 1 = 4 * p - 6 by omega, ← hc]
  simp only [map_mul, map_neg]
  ring

lemma vdm_l8 (hp7 : 7 ≤ p) : vdm (fun i => ((l8 p i : ℕ) : ZMod p)) = 432 := by
  have h1 : (((p - 1 : ℕ)) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [vdm, Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} from by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} from by decide, show Finset.Ioi (2 : Fin 4) = {3} from by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ from by decide]
  simp [l8, h1]
  norm_num

/-- **The core of Proposition 8.1**: `Γ_p = 45 c_p`. -/
theorem gammaP_eq (hp7 : 7 ≤ p) : gammaP p = 45 * cp p := by
  have hl : ∀ i, 1 ≤ l8 p i ∧ l8 p i ≤ p - 1 := by
    intro i; fin_cases i <;> simp [l8] <;> (try omega)
  have hsum : ∑ i, l8 p i = (p - 1) + 10 := by
    simp [l8, Fin.sum_univ_four]; try omega
  have h1 := gaTR_Pprod hp7 (l8 p) hl hsum
  rw [← coeff_Pprod_detSeries (l8 p) hl, ← flatY_coeff_Pprod, ← Pprod_map, flat_detSeries, Pprod_l8 hp7,
    MvPolynomial.algebraMap_eq, coeff_C_mul, vdm_l8 hp7] at h1
  rw [gammaP]
  change (-(30 : ZMod p))⁻¹ * gammaP p = _ at h1
  have h30 : (30 : ZMod p) ≠ 0 := by
    intro h
    have : ((30 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hpr := hp.out
    have : p ∣ 2 * 3 * 5 := by norm_num; exact this
    rcases (Nat.Prime.dvd_mul hpr).mp this with h | h
    · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have h288 : (288 : ZMod p) ≠ 0 := by
    intro h
    have : ((288 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hpr := hp.out
    have : p ∣ 2 ^ 5 * 3 ^ 2 := by norm_num; exact this
    rcases (Nat.Prime.dvd_mul hpr).mp this with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
  unfold gammaP at h1
  field_simp at h1
  have h2 : (288 : ZMod p) * (((calNE p).coeff 0 * (calNE p).coeff (2 * p - 3) * (calNE p).coeff (3 * p - 4) *
      (calNE p).coeff (4 * p - 6)).coeff (mStar p) - 45 * cp p) = 0 := by linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h288)
end AlonTarsiFourP
