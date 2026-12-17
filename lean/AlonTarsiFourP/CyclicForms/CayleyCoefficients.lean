/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.BordersAdd
import AlonTarsiConstants.Cayley

/-!
# Corollary 3.16 (b), first step: the iterated Cayley identity on coefficients

**`cayley_coeff`**: for `a ≤ s` and every exponent `N` of the `p × p` variables,

  `∑_(τ_1, ..., τ_a) sgn(τ_1) ⋯ sgn(τ_a) G_s(N + P_(τ_1) + ⋯ + P_(τ_a)) = c_a G_(s-a)(N)`,

`c_a = ∏_(i<a) ∏_(j<p) (s - i + j)`. This is `N! [Z^N]` of Cayley's identity `det(∂)^a det(Z)^s = c_a det(Z)^(s-a)`
(`AlonTarsiConstants.omega_detC_pow`), read through the Fischer pairing: `⟨x^N, Ω^a F⟩ = ⟨x^N det^a, F⟩`
(`fis_omega_iterate`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (omega detC fis mfact MatPoly detX permExp sgn)

section Omega

variable {n : ℕ}

lemma pderivList_C_mul (l : List (Fin n × Fin n)) (c : ℂ) (P : MatPoly n) :
    AlonTarsiConstants.pderivList l (C c * P) = C c * AlonTarsiConstants.pderivList l P := by
  induction l generalizing P with
  | nil => rfl
  | cons v l ih =>
    simp only [AlonTarsiConstants.pderivList]
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, ih]

lemma omega_C_mul (c : ℂ) (P : MatPoly n) : omega (C c * P) = C c * omega P := by
  rw [omega, omega, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [pderivList_C_mul]; ring

lemma fis_omega_iterate (a : ℕ) (q P : MatPoly n) : fis q (omega^[a] P) = fis (q * detC n ^ a) P := by
  induction a generalizing q with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ← AlonTarsiConstants.fis_mul_detC, ih, mul_assoc, ← pow_succ']

lemma omega_iterate_detC (hn : 0 < n) (s : ℕ) : ∀ a, a ≤ s →
    omega^[a] (detC n ^ s) = C (∏ i ∈ range a, ∏ j ∈ range n, ((s - i + j : ℕ) : ℂ)) * detC n ^ (s - a) := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro has
    rw [Function.iterate_succ_apply', ih (by omega), omega_C_mul,
      AlonTarsiConstants.omega_detC_pow hn _ (by omega), ← mul_assoc, ← C_mul, prod_range_succ,
      show s - a - 1 = s - (a + 1) by omega]

end Omega

variable {p : ℕ} [hp : Fact p.Prime]

lemma fis_monomial_detC_pow (N : Fin p × Fin p →₀ ℕ) (s : ℕ) :
    fis (monomial N (1 : ℂ)) (detC p ^ s) = ((G s (tabOf N) : ℤ) : ℂ) := by
  rw [AlonTarsiConstants.fis_monomial, AlonTarsiConstants.coeff_detC_pow, G_tabOf, mul_one,
    AlonTarsiConstants.mfact]
  push_cast
  rfl

/-- **The iterated Cayley identity on coefficients.** -/
theorem cayley_coeff (s a : ℕ) (has : a ≤ s) (N : Fin p × Fin p →₀ ℕ) :
    ∑ τ : Fin a → Equiv.Perm (Fin p), (∏ i, sgn (τ i)) * G s (tabOf (N + ∑ i, permExp (τ i))) =
      (∏ i ∈ range a, ∏ j ∈ range p, ((s - i + j : ℕ) : ℤ)) * G (s - a) (tabOf N) := by
  apply Int.cast_injective (α := ℂ)
  have h1 := fis_omega_iterate a (monomial N (1 : ℂ)) (detC p ^ s)
  rw [omega_iterate_detC hp.out.pos s a has, AlonTarsiConstants.fis_C_mul_right, fis_monomial_detC_pow] at h1
  rw [AlonTarsiConstants.detC_eq_map, ← map_pow, AlonTarsiConstants.detX_pow, map_sum, mul_sum,
    AlonTarsiConstants.fis_sum_left] at h1
  simp only [MvPolynomial.map_monomial, monomial_mul, one_mul, ← AlonTarsiConstants.detC_eq_map] at h1
  have h2 : ∀ τ : Fin a → Equiv.Perm (Fin p),
      fis (monomial (N + ∑ i, permExp (τ i)) ((Int.castRingHom ℂ) (∏ i, sgn (τ i)))) (detC p ^ s) =
        (((∏ i, sgn (τ i)) * G s (tabOf (N + ∑ i, permExp (τ i))) : ℤ) : ℂ) := by
    intro τ
    rw [show monomial (N + ∑ i, permExp (τ i)) ((Int.castRingHom ℂ) (∏ i, sgn (τ i))) =
      C ((Int.castRingHom ℂ) (∏ i, sgn (τ i))) * monomial (N + ∑ i, permExp (τ i)) 1 by
        rw [C_mul_monomial, mul_one], AlonTarsiConstants.fis_C_mul_left, fis_monomial_detC_pow]
    simp
  rw [sum_congr rfl fun τ _ => h2 τ] at h1
  push_cast at h1 ⊢
  rw [← h1]

end AlonTarsiFourP
