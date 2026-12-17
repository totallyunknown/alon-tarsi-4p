/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Residue.Constancy

/-!
# The trivial seeds (Lemma 5.3)

At the trivial seeds `B_e = δ_0` all moments `z_(e,j)`, `j ≥ 1`, vanish, so `ℱ_G((δ_0))` is the constant term of
`ℱ_G`. For a form of weight `9b` the sum over the nine phases keeps only the monomial `∏_(e ∈ 𝖴) r_e^b`.

* `sum_pow_eq`: `∑_(t ∈ 𝔽_p) t^i = -1` if `i > 0` and `b ∣ i`, and `0` otherwise.
* `phaseTop`: the exponent `∏_(e ∈ 𝖴) r_e^b` (no moments).
* `trivial_seeds` (**Lemma 5.3**): for `G` of weight `9b`, `ℱ_G((δ_0)) = -[∏_e y_e^p] ℛ G(X)`, where `ℛ` extracts
  `∏_(e ∈ 𝖴) r_e^b` at `z = 0`; in Lean the right side is `-(phaseFormal p 3 G).coeff phaseTop`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_pow_eq (i : ℕ) : ∑ t : ZMod p, t ^ i = if 0 < i ∧ (p - 1) ∣ i then -1 else 0 := by
  classical
  split_ifs with h
  · have hsplit : ∑ t : ZMod p, t ^ i = (0 : ZMod p) ^ i + ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      refine Finset.sum_bij' (fun t ht => Units.mk0 t (Finset.ne_of_mem_erase ht)) (fun x _ => (x : ZMod p))
        ?_ ?_ ?_ ?_ ?_
      · intros; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_univ _⟩
      · intros; rfl
      · intros; simp
      · intros; rfl
    rw [hsplit, FiniteField.sum_pow_units, ZMod.card, if_pos h.2, zero_pow h.1.ne', zero_add]
  · by_contra hne
    exact h (sum_pow_ne_zero hne)

/-- The exponent `∏_(e ∈ 𝖴) r_e^b` in the coefficient ring (no moments). -/
noncomputable def phaseTop (p k : ℕ) : PVar p k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => p - 1) (fun _ => 0))

/-- The constant term of the phase sum of a homogeneous polynomial of weight `k^2 b` is `(-1)^(k^2)` times its
coefficient at `∏_(e ∈ 𝖴) r_e^b`. -/
lemma coeff_zero_phaseSum {k : ℕ} (P : CRing p k)
    (hP : IsWeightedHomogeneous (Sum.elim (fun _ => 1) (fun x => (x.2.2 : ℕ)) : PVar p k → ℕ) P (k ^ 2 * (p - 1))) :
    (∑ r : Fin k × Fin k → ZMod p, evalPhases p k r P).coeff 0 = (-1) ^ (k ^ 2) * P.coeff (phaseTop p k) := by
  classical
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum, evalPhases_monomial]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, coeff_C_mul, coeff_monomial]
  rw [Finset.sum_comm]
  have hterm : ∀ μ ∈ P.support, (∑ r : Fin k × Fin k → ZMod p,
      (P.coeff μ * ∏ u, r u ^ μ (Sum.inl u)) * if zPart μ = 0 then 1 else 0) =
      if μ = phaseTop p k then (-1) ^ (k ^ 2) * P.coeff μ else 0 := by
    intro μ hμ
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum (fun u t => t ^ μ (Sum.inl u))]
    simp_rw [sum_pow_eq]
    have hw := hP (Finsupp.mem_support_iff.mp hμ)
    rw [weight_split] at hw
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one] at hw
    by_cases hμt : μ = phaseTop p k
    · subst hμt
      have hz : zPart (phaseTop p k) = 0 := by ext x; rfl
      simp only [hz, if_true, mul_one, if_true]
      rw [Finset.prod_congr rfl (g := fun _ => (-1 : ZMod p))]
      · simp [mul_comm, Finset.card_univ, sq]
      · intro u _
        have hb : 0 < p - 1 := by have := hp.out.one_lt; omega
        rw [if_pos ⟨by simpa [phaseTop] using hb, by simp [phaseTop]⟩]
    · rw [if_neg hμt]
      by_cases hz : zPart μ = 0
      · rw [if_pos hz, mul_one]
        -- some phase exponent is not `b`
        have hz' : ∀ x, μ (Sum.inr x) = 0 := fun x => by
          have := congr_arg (fun f => f x) hz; simpa [zPart] using this
        have hsum : ∑ u, μ (Sum.inl u) = k ^ 2 * (p - 1) := by
          rw [← hw]; simp [hz']
        by_cases hall : ∀ u, 0 < μ (Sum.inl u) ∧ (p - 1) ∣ μ (Sum.inl u)
        · exfalso
          apply hμt
          have hge : ∀ u, p - 1 ≤ μ (Sum.inl u) := fun u => Nat.le_of_dvd (hall u).1 (hall u).2
          have heq : ∀ u, μ (Sum.inl u) = p - 1 := by
            intro u
            by_contra hne
            have hlt : ∑ v : Fin k × Fin k, (p - 1) < ∑ v, μ (Sum.inl v) :=
              Finset.sum_lt_sum (fun v _ => hge v) ⟨u, Finset.mem_univ _, lt_of_le_of_ne (hge u) (Ne.symm hne)⟩
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hlt
            rw [hsum] at hlt
            nlinarith
          ext v
          rcases v with u | x
          · simp [phaseTop, heq u]
          · simp [phaseTop, hz' x]
        · push Not at hall
          obtain ⟨u, hu⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ u), mul_zero]
          rw [if_neg (fun h => hu h.1 h.2)]
      · rw [if_neg hz, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, mul_zero]

/-- **Lemma 5.3.** For `G` of weight `9b`, `ℱ_G((δ_0)) = -[∏_e y_e^p] ℛ G(X)`: the constant term of `ℱ_G` (its value
at the trivial seeds) is minus the coefficient of `∏_e y_e^p ∏_(e ∈ 𝖴) r_e^b` (at `z = 0`) in `G(X)`. -/
theorem trivial_seeds {G : MvPolynomial (Fin p) (ZMod p)} (hG : ∀ α ∈ G.support, weight α = 9 * (p - 1)) :
    (phaseF p 3 G).coeff 0 = -(phaseFormal p 3 G).coeff (phaseTop p 3) := by
  have h := coeffHom_momentEval (ω := Sum.elim (fun _ => 1) (fun x => (x.2.2 : ℕ))) (a := 1) (fun _ => rfl)
    (fun x j _ => by simp) hG (yTopExp p 3)
  rw [phaseF, coeff_zero_phaseSum (k := 3) _ (by rw [phaseFormal]; simpa using h)]
  norm_num

end AlonTarsiFourP
