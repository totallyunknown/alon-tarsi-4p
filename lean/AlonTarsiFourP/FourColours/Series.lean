/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.GroupAlgebra
import AlonTarsiFourP.CyclicForms.NilpotentInvariance

/-!
# The series `f(t) = det(Y_e E(t r_e))` in the group algebra (Section 6.2)

In `𝔄` the entries `V_e(t) = Y_e E(t r_e)` (with `r_e = 0` on the double star `𝖳`) satisfy `V_e(t)^p = 1`, and the
coefficients of `f(t) = det V(t)` lie in the augmentation ideal, so that Lemma 3.4 applies to `f`
(`fser_nilpHyp`). Exponentials of multiples of one phase multiply: `E(a c t) E(b c t) = E((a + b) c t)` for `c^p = 0`.
-/

namespace AlonTarsiFourP

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma gaAug_algebraMap (a : ZMod p) : gaAug (algebraMap (ZMod p) (GA p) a) = a := by
  rw [algebraMap_GA, gaAug_mk, MvPolynomial.eval_C]

instance GA_charP : CharP (GA p) p :=
  charP_of_injective_algebraMap (fun a b h => by
    have := congrArg gaAug h
    rwa [gaAug_algebraMap, gaAug_algebraMap] at this) p

/-- The image of `Y_e` in `𝔄`. -/
noncomputable def gY (e : Fin 4 × Fin 4) : GA p := gaMk p (MvPolynomial.X (Sum.inl e))

/-- The image of the phase `r_u` in `𝔄`. -/
noncomputable def gR (u : Fin 3 × Fin 3) : GA p := gaMk p (MvPolynomial.X (Sum.inr u))

/-- The phase at a position: `r_e` on `𝖴`, `0` on `𝖳`. -/
noncomputable def gPh (e : Fin 4 × Fin 4) : GA p :=
  if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then gR (e.1.pred h.1, e.2.pred h.2) else 0

lemma gY_pow (e : Fin 4 × Fin 4) : (gY e : GA p) ^ p = 1 := by
  rw [gY, ← map_pow, ← sub_eq_zero, ← map_one (gaMk p), ← map_sub]
  exact (gaMk_eq_zero_iff _).mpr (Ideal.subset_span (Or.inl ⟨e, rfl⟩))

lemma gR_pow (u : Fin 3 × Fin 3) : (gR u : GA p) ^ p = 0 := by
  rw [gR, ← map_pow]
  exact (gaMk_eq_zero_iff _).mpr (Ideal.subset_span (Or.inr ⟨u, rfl⟩))

lemma gPh_pow (e : Fin 4 × Fin 4) : (gPh e : GA p) ^ p = 0 := by
  rw [gPh]
  split_ifs
  · exact gR_pow _
  · exact zero_pow hp.out.ne_zero

lemma gaAug_gY (e : Fin 4 × Fin 4) : gaAug (gY e : GA p) = 1 := by
  rw [gY, gaAug_mk]; simp

lemma gaAug_gPh (e : Fin 4 × Fin 4) : gaAug (gPh e : GA p) = 0 := by
  rw [gPh]
  split_ifs
  · rw [gR, gaAug_mk]; simp
  · exact map_zero _

/-- The entry `V_e(t) = Y_e E(t r_e)`. -/
noncomputable def Vser (e : Fin 4 × Fin 4) : Polynomial (GA p) := C (gY e) * expSeries p (gPh e)

/-- `f(t) = det V(t)`. -/
noncomputable def fser (p : ℕ) [Fact p.Prime] : Polynomial (GA p) := (Matrix.of fun i j => Vser (i, j)).det

lemma expSeries_zero {R : Type*} [CommRing R] [Algebra (ZMod p) R] : expSeries p (0 : R) = 1 := by
  ext n
  rw [expSeries_coeff, Polynomial.coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp [hp.out.pos]
  · simp [h0]

lemma map_gaAug_expSeries (c : GA p) : (expSeries p c).map gaAug = expSeries p (gaAug c) := by
  simp only [expSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_mul, map_pow, gaAug_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]

lemma map_gaAug_Vser (e : Fin 4 × Fin 4) : (Vser e : Polynomial (GA p)).map gaAug = 1 := by
  rw [Vser, Polynomial.map_mul, Polynomial.map_C, map_gaAug_expSeries, gaAug_gY, gaAug_gPh, expSeries_zero,
    map_one, mul_one]

/-- The coefficients of `f` lie in the augmentation ideal. -/
lemma map_gaAug_fser : (fser p).map gaAug = 0 := by
  rw [fser, ← Polynomial.coe_mapRingHom, RingHom.map_det (Polynomial.mapRingHom gaAug), RingHom.mapMatrix_apply]
  apply Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
  funext j
  simp [map_gaAug_Vser]

/-- Lemma 3.4 applies to `f` in `𝔄`, with the augmentation ideal. -/
lemma fser_nilpHyp : NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) (fser p) := by
  refine ⟨fun x hx => pow_p_eq_zero_of_aug (RingHom.mem_ker.mp hx), fun n => ?_⟩
  rw [RingHom.mem_ker, ← Polynomial.coeff_map, map_gaAug_fser, Polynomial.coeff_zero]

/-- `E(c t)^p = 1` for `c^p = 0`, in characteristic `p`. -/
lemma expSeries_pow_p {R : Type*} [CommRing R] [Algebra (ZMod p) R] [CharP R p] {c : R} (hc : c ^ p = 0) :
    expSeries p c ^ p = 1 := by
  rw [expSeries, sum_pow_char]
  rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro j _ hj
    have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    rw [mul_pow, ← C_pow, mul_pow, ← pow_mul, mul_comm (j : ℕ) p, pow_mul, hc, zero_pow hj', mul_zero,
      C_0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Vser_pow (e : Fin 4 × Fin 4) : (Vser e : Polynomial (GA p)) ^ p = 1 := by
  rw [Vser]
  simp only [mul_pow, ← C_pow, gY_pow, C_1, one_mul, expSeries_pow_p (gPh_pow e)]

/-- `E(a c t) E(b c t) = E((a + b) c t)` for `c^p = 0`. -/
lemma expSeries_mul_nil {R : Type*} [CommRing R] [Algebra (ZMod p) R] {c : R} (hc : c ^ p = 0) (a b : R) :
    expSeries p (a * c) * expSeries p (b * c) = expSeries p ((a + b) * c) := by
  ext n
  by_cases hn : n < p
  · rw [expSeries_mul_coeff _ _ hn, add_mul]
  · rw [expSeries_coeff, if_neg hn, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxn := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [expSeries_coeff, expSeries_coeff]
    split_ifs
    · have : c ^ (x.1 + x.2) = 0 := by
        rw [hxn, show n = p + (n - p) by omega, pow_add, hc, zero_mul]
      calc _ = algebraMap (ZMod p) R ((Nat.factorial x.1 : ZMod p)⁻¹) *
            algebraMap (ZMod p) R ((Nat.factorial x.2 : ZMod p)⁻¹) *
            (a ^ x.1 * b ^ x.2) * c ^ (x.1 + x.2) := by ring
        _ = 0 := by rw [this, mul_zero]
    all_goals simp

end AlonTarsiFourP
