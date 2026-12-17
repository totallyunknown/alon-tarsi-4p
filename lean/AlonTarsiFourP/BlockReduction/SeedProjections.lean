/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.SeedMatrix

/-!
# Projections to degree `p` in the seeds and scaled binary evaluations

For a finite set of positions `β` and seed variables `β × Fin p`:

* `posDeg m e`: the degree of a monomial in the seed at `e`; `projP W P` keeps the monomials of degree exactly `p` in
  every seed at a position satisfying `W`.
* `seedPtB A`: the point of a binary array `A : β → Finset (Fin p)`.
* `psiT θ A`: the evaluation at `A` in which the seed at `e` is scaled by the variable `θ e` (or by `1` if
  `θ e = none`). If `θ` is a bijection from the positions with `θ e ≠ none` onto `γ`, the coefficient of
  `∏_g λ_g^p` is `eval_A (projP (θ · ≠ none) P)` (`coeff_psiT`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ}

section Generic

variable {β γ K : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [CommRing K]

/-- The degree of a seed monomial in the seed at `e`. -/
def posDeg (m : β × Fin p →₀ ℕ) (e : β) : ℕ := m.sum fun v k => if v.1 = e then k else 0

lemma posDeg_eq (m : β × Fin p →₀ ℕ) (e : β) : posDeg m e = ∑ t, m (e, t) := by
  classical
  rw [posDeg, Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The projection onto the monomials of degree `p` in every seed at a position in `W`. -/
noncomputable def projP (W : β → Prop) [DecidablePred W] (P : MvPolynomial (β × Fin p) K) :
    MvPolynomial (β × Fin p) K :=
  ∑ m ∈ P.support, if ∀ e, W e → posDeg m e = p then monomial m (P.coeff m) else 0

variable (W : β → Prop) [DecidablePred W]

lemma coeff_projP (P : MvPolynomial (β × Fin p) K) (m : β × Fin p →₀ ℕ) :
    (projP W P).coeff m = if ∀ e, W e → posDeg m e = p then P.coeff m else 0 := by
  classical
  rw [projP, coeff_sum, Finset.sum_eq_single m]
  · split_ifs <;> simp
  · intro m' _ hm'
    split_ifs
    · rw [coeff_monomial, if_neg hm']
    · rfl
  · intro hm; rw [notMem_support_iff.mp hm]; split_ifs <;> simp

lemma projP_add (P Q : MvPolynomial (β × Fin p) K) : projP W (P + Q) = projP W P + projP W Q := by
  ext m; rw [MvPolynomial.coeff_add, coeff_projP, coeff_projP, coeff_projP, MvPolynomial.coeff_add]
  split_ifs <;> simp

lemma projP_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (β × Fin p) K) :
    projP W (∑ i ∈ s, P i) = ∑ i ∈ s, projP W (P i) := by
  ext m; simp only [coeff_projP, coeff_sum]; split_ifs <;> simp

lemma projP_monomial (m : β × Fin p →₀ ℕ) (c : K) :
    projP W (monomial m c) = if ∀ e, W e → posDeg m e = p then monomial m c else 0 := by
  ext m'
  rw [coeff_projP, coeff_monomial]
  by_cases h : m = m'
  · subst h; split_ifs <;> simp_all
  · rw [if_neg h]; split_ifs <;> simp [coeff_monomial, h]

/-- The point of a binary array. -/
def seedPtB (A : β → Finset (Fin p)) : β × Fin p → K := fun v => if v.2 ∈ A v.1 then 1 else 0

/-- The evaluation at `A` with the seed at `e` scaled by `θ e`. -/
noncomputable def psiT (θ : β → Option γ) (A : β → Finset (Fin p)) :
    MvPolynomial (β × Fin p) K →ₐ[K] MvPolynomial γ K :=
  aeval fun v => if v.2 ∈ A v.1 then (θ v.1).elim 1 X else 0

/-- The degrees in the scaling variables. -/
noncomputable def degT (θ : β → Option γ) (m : β × Fin p →₀ ℕ) : γ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun g => ∑ v ∈ univ.filter (fun v : β × Fin p => θ v.1 = some g), m v

lemma eval_seedPtB_monomial (A : β → Finset (Fin p)) (m : β × Fin p →₀ ℕ) (c : K) :
    eval (seedPtB A) (monomial m c) = if ∀ v, m v ≠ 0 → v.2 ∈ A v.1 then c else 0 := by
  classical
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v _
    by_cases hv : m v = 0
    · rw [hv, pow_zero]
    · simp [seedPtB, h v hv]
  · push Not at h
    obtain ⟨v, hv, hvA⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [seedPtB, hvA, zero_pow hv]), mul_zero]

lemma psiT_monomial (θ : β → Option γ) (A : β → Finset (Fin p)) (m : β × Fin p →₀ ℕ) (c : K) :
    psiT θ A (monomial m c) = if ∀ v, m v ≠ 0 → v.2 ∈ A v.1 then monomial (degT θ m) c else 0 := by
  classical
  rw [psiT, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  split_ifs with h
  · have h1 : ∀ v, (if v.2 ∈ A v.1 then (θ v.1).elim 1 X else (0 : MvPolynomial γ K)) ^ m v =
        ((θ v.1).elim 1 X) ^ m v := by
      intro v
      by_cases hv : m v = 0
      · rw [hv, pow_zero, pow_zero]
      · rw [if_pos (h v hv)]
    rw [Finset.prod_congr rfl fun v _ => h1 v]
    rw [← Finset.prod_fiberwise univ (fun v : β × Fin p => θ v.1)
      (fun v => ((θ v.1).elim (1 : MvPolynomial γ K) X) ^ m v)]
    rw [Fintype.prod_option]
    have hnone : ∏ v ∈ univ.filter (fun v : β × Fin p => θ v.1 = none),
        ((θ v.1).elim (1 : MvPolynomial γ K) X) ^ m v = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]; simp
    have hsome : ∀ g, ∏ v ∈ univ.filter (fun v : β × Fin p => θ v.1 = some g),
        ((θ v.1).elim (1 : MvPolynomial γ K) X) ^ m v = X g ^ (degT θ m g) := by
      intro g
      rw [Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hnone, one_mul, Finset.prod_congr rfl fun g _ => hsome g, monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  · push Not at h
    obtain ⟨v, hv, hvA⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvA, zero_pow hv]), mul_zero]

/-- The exponent `p` on every scaling variable. -/
noncomputable def constP (γ : Type*) [Fintype γ] (p : ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p

theorem coeff_psiT (θ : β → Option γ) (hθ : ∀ g, ∃! e, θ e = some g) (A : β → Finset (Fin p))
    (P : MvPolynomial (β × Fin p) K) :
    (psiT θ A P).coeff (constP γ p) = eval (seedPtB A) (projP (fun e => θ e ≠ none) P) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, projP_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [psiT_monomial, projP_monomial]
  have hiff : degT θ m = constP γ p ↔ ∀ e, θ e ≠ none → posDeg m e = p := by
    have hdeg : ∀ e g, θ e = some g → degT θ m g = posDeg m e := by
      intro e g he
      rw [degT, Finsupp.coe_equivFunOnFinite_symm, posDeg_eq]
      have : univ.filter (fun v : β × Fin p => θ v.1 = some g) = univ.image (fun t : Fin p => (e, t)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          obtain ⟨e', -, huniq⟩ := hθ g
          have h1 := huniq v.1 hv
          have h2 := huniq e he
          exact ⟨v.2, Prod.ext (h2.trans h1.symm) rfl⟩
        · rintro ⟨t, rfl⟩; exact he
      rw [this, Finset.sum_image (fun t _ t' _ h => (Prod.mk.inj h).2)]
    constructor
    · intro h e he
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp he
      rw [← hdeg e g hg]
      have := congrArg (fun f : γ →₀ ℕ => f g) h
      simpa [constP] using this
    · intro h
      ext g
      obtain ⟨e, he, -⟩ := hθ g
      rw [hdeg e g he, h e (by rw [he]; simp)]
      simp [constP]
  by_cases hA : ∀ v, m v ≠ 0 → v.2 ∈ A v.1
  · rw [if_pos hA, coeff_monomial]
    by_cases hd : ∀ e, θ e ≠ none → posDeg m e = p
    · rw [if_pos (hiff.mpr hd), if_pos hd, eval_seedPtB_monomial, if_pos hA]
    · rw [if_neg (fun h' => hd (hiff.mp h')), if_neg hd, map_zero]
  · rw [if_neg hA]
    split_ifs
    · rw [eval_seedPtB_monomial, if_neg hA]; rfl
    · rw [map_zero]; rfl

end Generic

end AlonTarsiFourP
