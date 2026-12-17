/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourExpansion
import AlonTarsiFourP.FourColours.TwoPoint

/-!
# The divisibility `Δ(u)^p ∣ C_S(u)` (Section 6.2, Step 2)

By the two-point divisibility (`two_point_dvd`, from `ℱ^2 = 0` and `ℱ' = f^b f'`), every `(u_j - u_i)^p` divides
`∏_k ℱ(u_k)` in `𝔄[u]`; applying the pattern functional gives `(u_j - u_i)^p ∣ C_S` in `𝔽_p[u]`. The linear forms
`u_j - u_i` are pairwise non-associated primes, so `Δ(u)^p ∣ C_S`.

* `colourDiv` : `ColourDivStatement p`, from Lemma 6.1 (`SquareZero p`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Primes and pairwise coprime products -/

lemma prime_X_zero_sub {K : Type*} [Field K] (k : Fin 3) : Prime (X 0 - X k.succ : MvPolynomial (Fin 4) K) := by
  have h : finSuccEquiv K 3 (X 0 - X k.succ) = Polynomial.X - Polynomial.C (X k) := by
    rw [map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  rw [← MulEquiv.prime_iff (finSuccEquiv K 3).toMulEquiv]
  change Prime (finSuccEquiv K 3 (X 0 - X k.succ))
  rw [h]
  exact Polynomial.prime_X_sub_C _

lemma prime_X_sub_X {K : Type*} [Field K] {i j : Fin 4} (hij : i ≠ j) :
    Prime (X j - X i : MvPolynomial (Fin 4) K) := by
  set π := Equiv.swap (0 : Fin 4) j
  have hπi : π i ≠ 0 := by
    intro h
    have : i = π 0 := by rw [← h, Equiv.swap_apply_self]
    rw [Equiv.swap_apply_left] at this
    exact hij this
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hπi
  have h : rename π (X 0 - X k.succ : MvPolynomial (Fin 4) K) = X j - X i := by
    rw [map_sub, rename_X, rename_X, hk, Equiv.swap_apply_left, Equiv.swap_apply_self]
  rw [← h]
  exact (MulEquiv.prime_iff (renameEquiv K π) (p := X 0 - X k.succ)).mpr (prime_X_zero_sub k)

lemma exists_sep : ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) →
    ∃ A : Finset (Fin 4), (k ∈ A ↔ l ∈ A) ∧ j ∈ A ∧ i ∉ A := by decide

lemma not_dvd_X_sub_X {K : Type*} [Field K] {i j k l : Fin 4} (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) : ¬ (X l - X k : MvPolynomial (Fin 4) K) ∣ X j - X i := by
  classical
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_sep i j k l hij hkl hne
  rintro ⟨h, hh⟩
  have := congrArg (eval fun t => if t ∈ A then (1 : K) else 0) hh
  simp only [map_sub, eval_X, map_mul, if_pos hA2, if_neg hA3] at this
  by_cases hk : k ∈ A
  · rw [if_pos hk, if_pos (hA1.mp hk), sub_self, zero_mul] at this; simp at this
  · rw [if_neg hk, if_neg (fun h => hk (hA1.mpr h)), sub_self, zero_mul] at this; simp at this

/-- A product of powers of pairwise non-associated primes divides every common multiple of the powers. -/
lemma prod_pow_dvd_of_prime {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q : ι → R) (n : ℕ) (hq : ∀ a ∈ s, Prime (q a)) (hnd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ q a ∣ q b) {C : R}
    (hC : ∀ a ∈ s, q a ^ n ∣ C) : ∏ a ∈ s, q a ^ n ∣ C := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨D, hD⟩ := ih (fun b hb => hq b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc => hnd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
      (fun b hb => hC b (Finset.mem_insert_of_mem hb))
    have hpa := hq a (Finset.mem_insert_self a s)
    have hnot : ¬ q a ∣ ∏ b ∈ s, q b ^ n := by
      intro h
      obtain ⟨b, hb, hdiv⟩ := (Prime.dvd_finset_prod_iff hpa _).mp h
      exact hnd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
        (hpa.dvd_of_dvd_pow hdiv)
    have h2 : q a ^ n ∣ D := by
      have := hC a (Finset.mem_insert_self a s)
      rw [hD] at this
      exact hpa.pow_dvd_of_dvd_mul_left n hnot this
    rw [hD]
    exact mul_comm (∏ b ∈ s, q b ^ n) D ▸ mul_dvd_mul_right h2 _ |>.trans (by rw [mul_comm])

/-- The pairs `i < j`. -/
def ltPairs : Finset (Fin 4 × Fin 4) := univ.filter fun x => x.1 < x.2

lemma vandermonde_pow_eq {K : Type} [CommRing K] :
    (vandermonde 4 : MvPolynomial (Fin 4) K) ^ p = ∏ x ∈ ltPairs, (X x.2 - X x.1 : MvPolynomial (Fin 4) K) ^ p := by
  classical
  rw [vandermonde, ← Finset.prod_pow, ltPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_filter]
  congr 1
  ext j; simp

/-- `Δ(u)^p` divides every common multiple of the `(u_j - u_i)^p`. -/
lemma vandermonde_pow_dvd {K : Type} [Field K] {C : MvPolynomial (Fin 4) K}
    (hC : ∀ i j : Fin 4, i < j → (X j - X i) ^ p ∣ C) : (vandermonde 4 : MvPolynomial (Fin 4) K) ^ p ∣ C := by
  classical
  rw [vandermonde_pow_eq]
  refine prod_pow_dvd_of_prime ltPairs (fun x => X x.2 - X x.1) p (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun x hx => ?_)
  · exact prime_X_sub_X (ne_of_lt (Finset.mem_filter.mp hx).2)
  · exact not_dvd_X_sub_X (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2 (Ne.symm hxy)
  · exact hC x.1 x.2 (Finset.mem_filter.mp hx).2

/-! ### The divisibility of the colour polynomials -/

/-- `(u_j - u_i)^p` divides `∏_k ℱ(u_k)` in `𝔄[u]`. -/
lemma pair_dvd_prod_Fu (hodd : p ≠ 2) (hsq : SquareZero p) {i j : Fin 4} (hij : i ≠ j) :
    (X j - X i : MvPolynomial (Fin 4) (GA p)) ^ p ∣ ∏ k, Fu p k := by
  classical
  have h2 := two_point_dvd hodd fser_nilpHyp (calF_sq hsq) (calF_derivative hodd) (k := 4) i j
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right h2 _

/-- **The divisibility in (6.1) and Lemma 6.4**: `Δ(u)^p ∣ C_S(u)` for every `S ⊂ 𝖴`. -/
theorem colourDiv (hodd : p ≠ 2) (hsq : SquareZero p) : ColourDivStatement p := by
  intro S
  refine vandermonde_pow_dvd fun i j hij => ?_
  obtain ⟨Z, hZ⟩ := pair_dvd_prod_Fu hodd hsq (ne_of_lt hij)
  have hmap : (X j - X i : MvPolynomial (Fin 4) (GA p)) ^ p =
      map (algebraMap (ZMod p) (GA p)) ((X j - X i) ^ p) := by simp
  have h := cmap_prod_Fu_patS (p := p) S
  rw [hZ, hmap, cmap_map_mul] at h
  have hunit : (C ((-1) ^ S.card) : MvPolynomial (Fin 4) (ZMod p)) * C ((-1) ^ S.card) = 1 := by
    rw [← C_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, C_1]
  have : colourPoly p S = C ((-1) ^ S.card) * ((X j - X i) ^ p * cmap (gaPatLin (patS_lt S)) Z) := by
    rw [h, ← mul_assoc, hunit, one_mul]
  rw [this]
  exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

end AlonTarsiFourP
