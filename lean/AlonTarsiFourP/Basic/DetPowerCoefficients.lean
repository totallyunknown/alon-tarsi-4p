/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.ResidueWeight

/-!
# The coefficients of `det(Y)^p` modulo `p` (Section 1.2)

Section 1.2 of the paper uses that `det(Y)^p ≡ det(y_ij^p) (mod p)`, so that `p` divides `a(M) = [Y^M] det(Y)^p` unless
`M = p P` for a permutation matrix `P`. This file proves this, and the exact value at the matrices `p P`.

* `p_dvd_aCoeff`: `p ∣ a_n(M)` unless `M = p P`.
* `aCoeff_permScale`: `a_n(p P_σ) = sgn σ` for odd `p` (only the tuple `(σ, …, σ)` contributes).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants Equiv

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

/-- The reduction of `a_n(M)` modulo `p` is the coefficient of `det(Y)^p` over `𝔽_p`. -/
lemma aCoeff_cast (M : Matrix (Fin n) (Fin n) ℕ) :
    ((aCoeff p M : ℤ) : ZMod p) = ((map (Int.castRingHom (ZMod p)) (detX n)) ^ p).coeff (expOf M) := by
  rw [aCoeff, detCoeff, ← map_pow, coeff_map]
  rfl

/-- A monomial with a nonzero coefficient in `det(Y)` over `𝔽_p` is a permutation matrix. -/
lemma exists_perm_of_coeff_detX_ne_zero {m : Fin n × Fin n →₀ ℕ}
    (h : (map (Int.castRingHom (ZMod p)) (detX n)).coeff m ≠ 0) : ∃ σ : Perm (Fin n), permExp σ = m := by
  classical
  rw [coeff_map] at h
  have h' : (detX n).coeff m ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [detX_eq, coeff_sum] at h'
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  rw [coeff_monomial] at hσ
  by_cases he : permExp σ = m
  · exact ⟨σ, he⟩
  · exact absurd (ite_eq_right_iff.mpr (fun h => absurd h he)) hσ

/-- `p` divides `a_n(M) = [Y^M] det(Y)^p` unless `M = p P` for a permutation matrix `P`. -/
theorem p_dvd_aCoeff (M : Matrix (Fin n) (Fin n) ℕ) (hM : ¬ IsPermScale p M) : (p : ℤ) ∣ aCoeff p M := by
  classical
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, aCoeff_cast, ← expand_zmod]
  by_cases hall : ∀ w : Fin n × Fin n, p ∣ expOf M w
  · set m' : Fin n × Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun w => M w.1 w.2 / p with hm'
    have hM' : expOf M = p • m' := by
      ext w
      have hw := (Nat.mul_div_cancel' (hall w)).symm
      simpa [hm'] using hw
    rw [hM', coeff_expand_smul p hp.out.ne_zero]
    by_contra hne
    obtain ⟨σ, hσ⟩ := exists_perm_of_coeff_detX_ne_zero hne
    apply hM
    refine ⟨σ⁻¹, fun i j => ?_⟩
    have := DFunLike.congr_fun hM' (i, j)
    rw [← hσ, Finsupp.smul_apply, permExp_apply, expOf_apply] at this
    rw [this]
    by_cases h : σ j = i
    · have h' : σ⁻¹ i = j := by rw [← h, perm_inv_apply]
      rw [if_pos h, smul_eq_mul, mul_one, if_pos h']
    · have h' : σ⁻¹ i ≠ j := fun h' => h (by rw [← h', perm_apply_inv])
      rw [if_neg h, smul_zero, if_neg h']
  · push Not at hall
    obtain ⟨w, hw⟩ := hall
    exact coeff_expand_of_not_dvd _ hw

omit hp in
/-- If `p` numbers `f s ≤ 1` add up to `p`, they are all `1`. -/
lemma all_one_of_sum {f : Fin p → ℕ} (hf : ∀ s, f s ≤ 1) (hs : ∑ s, f s = p) (s : Fin p) : f s = 1 := by
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := f) (g := fun _ => 1) (fun s _ => hf s)).mp
    (by simp [hs])
  exact h s (Finset.mem_univ s)

/-- `a_n(p P_σ) = sgn σ` for an odd prime `p`, where `p P_σ` has the entry `p` at `(i, σ i)`. -/
theorem aCoeff_permScale (hodd : p ≠ 2) (σ : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℕ)
    (hM : ∀ i j, M i j = if σ i = j then p else 0) : aCoeff p M = sgn σ := by
  classical
  rw [aCoeff, detCoeff_eq_sum]
  have key : ∀ τ : Fin p → Perm (Fin n), (∑ s, permExp (τ s) = expOf M) ↔ τ = fun _ => σ⁻¹ := by
    intro τ
    constructor
    · intro h
      funext s
      ext b
      have hb := DFunLike.congr_fun h (σ⁻¹ b, b)
      simp only [Finsupp.finsetSum_apply, permExp_apply, expOf_apply, hM, perm_apply_inv, ite_true] at hb
      have h1 := all_one_of_sum (f := fun s => if (τ s) b = σ⁻¹ b then 1 else 0)
        (fun s => by split_ifs <;> simp) hb s
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1
      rw [h1]
    · rintro rfl
      ext ⟨a, b⟩
      rw [expOf_apply, hM, Finsupp.finsetSum_apply]
      simp only [permExp_apply]
      by_cases h : σ⁻¹ b = a
      · have h' : σ a = b := by rw [← h, perm_apply_inv]
        rw [if_pos h']
        simp only [h, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      · have h' : σ a ≠ b := fun h' => h (by rw [← h', perm_inv_apply])
        rw [if_neg h']
        simp only [h, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_eq_single (fun _ => σ⁻¹)]
  · rw [if_pos ((key _).mpr rfl), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpo : Odd p := hp.out.odd_of_ne_two hodd
    simp only [sgn, Perm.sign_inv]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h
    · simp [h]
    · rw [h]; simp [hpo.neg_one_pow]
  · intro τ _ hτ
    rw [if_neg (fun h => hτ ((key τ).mp h))]
  · intro h; exact absurd (Finset.mem_univ _) h

end AlonTarsiFourP
