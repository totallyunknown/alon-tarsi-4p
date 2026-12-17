/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.WeightedCoefficients.TopCoefficient
import AlonTarsiFourP.Basic.ResidueWeight

/-!
# The coefficients of `det(Y)^(p-1)` modulo `p` (equation (7.1))

For an `n × n` table `T` with all row and column sums `b = p - 1`,
`[Y^T] det(Y)^b ≡ (b!)^n / T!` modulo `p` (`detCoeff_b`). By Lemma 2.5 over the field of fractions of
`𝔽_p[Y]`, the top coefficient of `∏_i (∑_j y_ij z_j)^b` is `det(Y)^b` (`Qz_top`); the multinomial theorem gives
its coefficients (`coeff_Qz_top`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- The polynomial ring `𝔽_p[Y]`. -/
abbrev RY (n p : ℕ) := MvPolynomial (Fin n × Fin n) (ZMod p)

/-- The generic matrix over `𝔽_p`. -/
noncomputable def Ym (n p : ℕ) : Matrix (Fin n) (Fin n) (RY n p) := Matrix.of fun i k => X (i, k)

/-- `∏_i (∑_k y_ik z_k)^b`. -/
noncomputable def Qz (n p : ℕ) : MvPolynomial (Fin n) (RY n p) := ∏ i, (∑ k, C (X (i, k)) * X k) ^ (p - 1)

lemma Qz_top : (Qz n p).coeff (topExpo (Fin n) p) = (Ym n p).det ^ (p - 1) := by
  classical
  set K := FractionRing (RY n p)
  set f : RY n p →+* K := algebraMap (RY n p) K
  have hf : Function.Injective f := IsFractionRing.injective (RY n p) K
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply hf
  have h1 : MvPolynomial.map f (Qz n p) = linSubst ((Ym n p).map f) (monomial (topExpo (Fin n) p) 1) := by
    rw [linSubst_monomial, Qz]
    simp only [map_prod, map_pow, map_sum, map_mul, map_C, map_X, topExpo_apply]
    rfl
  have h2 := coeff_top_linSubst (p := p) ((Ym n p).map f) (monomial (topExpo (Fin n) p) (1 : K))
  rw [← h1, coeff_map, coeff_monomial, if_pos rfl, mul_one] at h2
  rw [h2, map_pow, RingHom.map_det]
  rfl

lemma factorial_ne_zero_of_le {i : ℕ} (hi : i ≤ p - 1) : ((i ! : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.Prime.dvd_factorial hp.out).mp h
  have := hp.out.one_lt
  omega

lemma multinomial_cast {s : Finset (Fin n)} {E : Fin n → ℕ} (hE : ∑ k ∈ s, E k = p - 1) :
    ((Nat.multinomial s E : ℕ) : ZMod p) = (((p - 1) ! : ℕ) : ZMod p) * (∏ k ∈ s, ((E k)! : ZMod p))⁻¹ := by
  have h := Nat.multinomial_spec s E
  rw [hE] at h
  have hne : (∏ k ∈ s, ((E k)! : ZMod p)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => factorial_ne_zero_of_le ?_
    rw [← hE]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  rw [← h]
  push_cast
  field_simp

lemma coeff_Qz_top (T : Matrix (Fin n) (Fin n) ℕ) (hrow : ∀ i, ∑ k, T i k = p - 1)
    (hcol : ∀ k, ∑ i, T i k = p - 1) :
    ((Qz n p).coeff (topExpo (Fin n) p)).coeff (AlonTarsiConstants.expOf T) =
      (((p - 1) ! : ℕ) : ZMod p) ^ n * (∏ i, ∏ k, ((T i k)! : ZMod p))⁻¹ := by
  classical
  rw [Qz]
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag]
  rw [Finset.prod_univ_sum, coeff_sum, coeff_sum]
  have hterm : ∀ E : Fin n → Fin n → ℕ,
      (∏ i, (Nat.multinomial univ (E i) : MvPolynomial (Fin n) (RY n p)) *
        ∏ k, (C (X (i, k)) * X k) ^ E i k) =
      C (C (∏ i, (Nat.multinomial univ (E i) : ZMod p)) * ∏ i, ∏ k, (X (i, k) : RY n p) ^ E i k) *
        monomial (Finsupp.equivFunOnFinite.symm fun k => ∑ i, E i k) 1 := by
    intro E
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      map_mul, map_natCast, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm (s := univ) (t := univ) (f := fun i k => (X k : MvPolynomial (Fin n) (RY n p)) ^ E i k)]
    rw [show (C (C (∏ i, (Nat.multinomial univ (E i) : ZMod p))) : MvPolynomial (Fin n) (RY n p)) =
      ∏ i, (Nat.multinomial univ (E i) : MvPolynomial (Fin n) (RY n p)) by simp [map_prod]]
    ring
  simp_rw [hterm, coeff_C_mul, coeff_monomial]
  have hmon : ∀ E : Fin n → Fin n → ℕ, (∏ i, ∏ k, (X (i, k) : RY n p) ^ E i k) =
      monomial (Finsupp.equivFunOnFinite.symm fun w : Fin n × Fin n => E w.1 w.2) 1 := by
    intro E
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
    rfl
  rw [Finset.sum_eq_single (fun i k => T i k)]
  · rw [if_pos, mul_one, coeff_C_mul, hmon, coeff_monomial, if_pos, mul_one]
    · rw [Finset.prod_congr rfl fun i _ => multinomial_cast (s := univ) (hrow i), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]
    · ext w; rfl
    · ext k; simp [topExpo, hcol k]
  · intro E _ hE
    by_cases htop : (Finsupp.equivFunOnFinite.symm fun k => ∑ i, E i k) = topExpo (Fin n) p
    · rw [if_pos htop, mul_one, coeff_C_mul, hmon, coeff_monomial, if_neg, mul_zero]
      intro h
      apply hE
      funext i k
      have := congrArg (fun m : Fin n × Fin n →₀ ℕ => m (i, k)) h
      simpa using this
    · rw [if_neg htop, mul_zero]; rfl
  · intro h
    exfalso; apply h
    simp only [Fintype.mem_piFinset, mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    exact fun i => hrow i

/-- **Equation (7.1).** For `T` with all row and column sums `b = p - 1`, `[Y^T] det(Y)^b · T! ≡ (b!)^n`. -/
theorem detCoeff_b (T : Matrix (Fin n) (Fin n) ℕ) (hrow : ∀ i, ∑ k, T i k = p - 1)
    (hcol : ∀ k, ∑ i, T i k = p - 1) :
    ((AlonTarsiConstants.detCoeff (p - 1) T : ℤ) : ZMod p) * ((tableFactorial T : ℕ) : ZMod p) =
      (((p - 1) ! : ℕ) : ZMod p) ^ n := by
  have h1 : ((AlonTarsiConstants.detCoeff (p - 1) T : ℤ) : ZMod p) =
      ((Ym n p).det ^ (p - 1)).coeff (AlonTarsiConstants.expOf T) := by
    rw [AlonTarsiConstants.detCoeff]
    change Int.castRingHom (ZMod p) _ = _
    rw [← coeff_map, map_pow, AlonTarsiConstants.detX, RingHom.map_det]
    have hm : (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) =
        Ym n p := Matrix.ext fun i k => by simp [Ym, Matrix.mvPolynomialX]
    rw [hm]
  rw [h1, ← Qz_top, coeff_Qz_top T hrow hcol, tableFactorial]
  have hne : (∏ i, ∏ k, ((T i k)! : ZMod p)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun k _ => factorial_ne_zero_of_le ?_
    rw [← hrow i]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  push_cast
  field_simp

end AlonTarsiFourP
