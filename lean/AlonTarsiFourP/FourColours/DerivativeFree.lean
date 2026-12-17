/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.TauValue

/-!
# The derivative-free formula (6.2)

For `e = (0, b - 1, b - 2, b - 3)`, `Δ(e) ≡ 48`, and Proposition 6.5 gives
`c_p = -6 [u^e] Q = -6 [a^(b-1) c^(b-2) d^(b-3)] Q(0, a, c, d)` (`derivFree_Q`). Since `τ ℛ ∏_i ℱ(u_i) = Δ(u)^p Q`
and only the diagonal term `u_1^p u_2^(2p) u_3^(3p)` of `Δ(u)^p` reaches the exponents `(0, 2b, 3b, 4b)`,
`c_p = -6 [a^(2b) c^(3b) d^(4b)] τ ℛ ℱ(0) ℱ(a) ℱ(c) ℱ(d)` (`derivFree_tau`). The coefficients are taken in
`𝔽_p[u_0, …, u_3]`; the exponent of `u_0` is `0`, which is the specialisation `u_0 = 0`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The exponent `e = (0, b - 1, b - 2, b - 3)`. -/
def eDF (p : ℕ) : Fin 4 → ℕ := ![0, p - 2, p - 3, p - 4]

/-- The exponent `(0, 2b, 3b, 4b)`. -/
def tDF (p : ℕ) : Fin 4 → ℕ := ![0, 2 * (p - 1), 3 * (p - 1), 4 * (p - 1)]

lemma vdm_eDF (hp7 : 7 ≤ p) : vdm (fun i => ((eDF p i : ℕ) : ZMod p)) = 48 := by
  have h2 : (((p - 2 : ℕ)) : ZMod p) = -2 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have h3 : (((p - 3 : ℕ)) : ZMod p) = -3 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have h4 : (((p - 4 : ℕ)) : ZMod p) = -4 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  rw [vdm, Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} from by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} from by decide, show Finset.Ioi (2 : Fin 4) = {3} from by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ from by decide]
  simp [eDF, h2, h3, h4]
  norm_num

lemma ne_zero_of_lt7 (hp7 : 7 ≤ p) {n : ℕ} (hn : 0 < n) (hlt : n < 7) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hn h) (by omega)

/-- **(6.2), first form**: `c_p = -6 [u^e] Q` with `e = (0, b - 1, b - 2, b - 3)`. -/
theorem derivFree_Q (hp7 : 7 ≤ p) (hdiv : ColourDivStatement p) :
    cp p = -6 * (colourQ hdiv).coeff (Finsupp.equivFunOnFinite.symm (eDF p)) := by
  rw [colourQ_coeff hp7 hdiv (eDF p) (fun i => by fin_cases i <;> simp [eDF] <;> omega)
    (by simp [eDF, Fin.sum_univ_four]; omega), vdm_eDF hp7]
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_lt7 hp7 (n := 2) (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast ne_zero_of_lt7 hp7 (n := 3) (by norm_num) (by norm_num)
  have h288 : (288 : ZMod p) ≠ 0 := by
    rw [show (288 : ZMod p) = 2 ^ 5 * 3 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  field_simp
  ring

/-- `Δ(u)^p = det(u_i^(p j))`. -/
lemma vandermonde_pow_det :
    (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p =
      (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin 4) (ZMod p)) ^ p).det := by
  rw [Matrix.det_vandermonde, vandermonde, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact sub_pow_char (p := p) (X j : MvPolynomial (Fin 4) (ZMod p)) (X i)

lemma sum_single_perm_apply (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℕ) (k : Fin 4) :
    (∑ i, Finsupp.single (σ i) (f i)) k = f (σ.symm k) := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single (σ.symm k)]
  · simp
  · intro i _ hi
    rw [if_neg]
    intro h
    apply hi
    rw [← h, Equiv.symm_apply_apply]
  · simp

lemma small_of_mul_le (hp7 : 7 ≤ p) (x c : ℕ) (hx : x < 4) (hc : c ≤ 4) (h : p * x ≤ c * (p - 1)) :
    x < c ∨ x = 0 := by
  interval_cases x <;> interval_cases c <;> omega

lemma eq_one_of_le (hp7 : 7 ≤ p) (σ : Equiv.Perm (Fin 4))
    (h : ∀ k, p * (σ.symm k : ℕ) ≤ tDF p k) : σ = 1 := by
  set τ := σ.symm
  have hv : ∀ k, (τ k : ℕ) < 4 := fun k => (τ k).isLt
  have hinj : ∀ a b : Fin 4, (τ a : ℕ) = (τ b : ℕ) → a = b := fun a b hab => τ.injective (Fin.ext hab)
  have h0 : (τ 0 : ℕ) = 0 := by
    have := small_of_mul_le hp7 (τ 0 : ℕ) 0 (hv 0) (by norm_num) (by simpa [tDF] using h 0)
    omega
  have h1 : (τ 1 : ℕ) = 1 := by
    have := small_of_mul_le hp7 (τ 1 : ℕ) 2 (hv 1) (by norm_num) (by simpa [tDF] using h 1)
    have hne : (τ 1 : ℕ) ≠ 0 := fun h' => absurd (hinj 1 0 (h'.trans h0.symm)) (by decide)
    omega
  have h2 : (τ 2 : ℕ) = 2 := by
    have := small_of_mul_le hp7 (τ 2 : ℕ) 3 (hv 2) (by norm_num) (by simpa [tDF] using h 2)
    have hne0 : (τ 2 : ℕ) ≠ 0 := fun h' => absurd (hinj 2 0 (h'.trans h0.symm)) (by decide)
    have hne1 : (τ 2 : ℕ) ≠ 1 := fun h' => absurd (hinj 2 1 (h'.trans h1.symm)) (by decide)
    omega
  have h3 : (τ 3 : ℕ) = 3 := by
    have := hv 3
    have hne0 : (τ 3 : ℕ) ≠ 0 := fun h' => absurd (hinj 3 0 (h'.trans h0.symm)) (by decide)
    have hne1 : (τ 3 : ℕ) ≠ 1 := fun h' => absurd (hinj 3 1 (h'.trans h1.symm)) (by decide)
    have hne2 : (τ 3 : ℕ) ≠ 2 := fun h' => absurd (hinj 3 2 (h'.trans h2.symm)) (by decide)
    omega
  have hτ : τ = 1 := by
    ext k
    fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have : σ = τ.symm := by simp [τ]
  rw [this, hτ]
  rfl

/-- The coefficient of `u^(0, 2b, 3b, 4b)` in `Δ(u)^p Q` is the coefficient of `u^e` in `Q`. -/
lemma coeff_vdmPow_mul_top (hp7 : 7 ≤ p) (Q : MvPolynomial (Fin 4) (ZMod p)) :
    ((vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p * Q).coeff (Finsupp.equivFunOnFinite.symm (tDF p)) =
      Q.coeff (Finsupp.equivFunOnFinite.symm (eDF p)) := by
  classical
  rw [vandermonde_pow_det, Matrix.det_apply, Finset.sum_mul, coeff_sum]
  set mσ : Equiv.Perm (Fin 4) → (Fin 4 →₀ ℕ) := fun σ => ∑ i, Finsupp.single (σ i) (p * (i : ℕ))
  have hterm : ∀ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ • ∏ i, (Matrix.vandermonde
      (fun i => (X i : MvPolynomial (Fin 4) (ZMod p)) ^ p)) (σ i) i) = C ((Equiv.Perm.sign σ : ℤ) : ZMod p) *
        monomial (mσ σ) 1 := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul,
      show (((Equiv.Perm.sign σ : ℤ)) : MvPolynomial (Fin 4) (ZMod p)) = C ((Equiv.Perm.sign σ : ℤ) : ZMod p) by simp]
    congr 1
    simp only [Matrix.vandermonde_apply, mσ]
    rw [monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, X_pow_eq_monomial]
  simp_rw [hterm]
  have hm : ∀ σ k, (mσ σ) k = p * (σ.symm k : ℕ) := fun σ k => sum_single_perm_apply σ _ k
  have hs1 : (1 : Equiv.Perm (Fin 4)).symm = 1 := rfl
  have hcoef : ∀ σ : Equiv.Perm (Fin 4), (C ((Equiv.Perm.sign σ : ℤ) : ZMod p) * monomial (mσ σ) 1 * Q).coeff
      (Finsupp.equivFunOnFinite.symm (tDF p)) =
      if σ = 1 then Q.coeff (Finsupp.equivFunOnFinite.symm (eDF p)) else 0 := by
    intro σ
    rw [mul_assoc, coeff_C_mul, coeff_monomial_mul', one_mul]
    by_cases h1 : σ = 1
    · subst h1
      have hle : mσ 1 ≤ Finsupp.equivFunOnFinite.symm (tDF p) := by
        intro k
        rw [hm, Finsupp.coe_equivFunOnFinite_symm, hs1]
        fin_cases k <;> simp [tDF] <;> omega
      rw [if_pos hle, if_pos rfl, Equiv.Perm.sign_one]
      simp only [Units.val_one, Int.cast_one, one_mul]
      congr 1
      ext k
      rw [Finsupp.coe_tsub, Pi.sub_apply, hm, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
        hs1]
      fin_cases k <;> simp [tDF, eDF] <;> omega
    · rw [if_neg h1, if_neg, mul_zero]
      intro hle
      apply h1
      refine eq_one_of_le hp7 σ fun k => ?_
      have := hle k
      rw [hm, Finsupp.coe_equivFunOnFinite_symm] at this
      exact this
  rw [Finset.sum_congr rfl fun σ _ => hcoef σ, Finset.sum_ite_eq']
  simp

/-- **(6.2), second form**: `c_p = -6 [u^(0, 2b, 3b, 4b)] τ ℛ ∏_i ℱ(u_i)`. -/
theorem derivFree_tau (hp7 : 7 ≤ p) :
    cp p = -6 * (cmap (gaTR (p := p)) (∏ i, Fu p i)).coeff (Finsupp.equivFunOnFinite.symm (tDF p)) := by
  have hodd : p ≠ 2 := by omega
  have hdiv := colourDiv hodd (square_zero hodd)
  rw [cmap_prod_Fu_bPat, colourPoly_univ_eq hdiv, mul_neg, ← neg_mul, ← map_neg, neg_neg, map_one, one_mul,
    coeff_vdmPow_mul_top hp7, ← derivFree_Q hp7 hdiv]

end AlonTarsiFourP
