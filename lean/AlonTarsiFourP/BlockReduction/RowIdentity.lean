/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.BinaryExtraction

/-!
# The row identity behind Lemma 4.1 (a)

For a row of variables `y = (y_c)_(c ∈ I)`, a matrix `L ∈ R^(I × k)` and `t ∈ ℕ^k` with `∑_j t_j = |I|`,
`[∏_c y_c] ∏_j (∑_c y_c L_(c j))^(t_j) = t! · a_t(L)`, `a_t(L) = [z^t] ∏_c (∑_j L_(c j) z_j)` (`row_identity`):
both sides are `t!` times the sum over the maps `κ : I → [k]` with fibres of sizes `t` of `∏_c L_(c, κ c)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {k : ℕ}

/-- `a_t(L) = [z^t] ∏_c (∑_j L_(c j) z_j)`. -/
noncomputable def aCoef (L : I → Fin k → R) (t : Fin k → ℕ) : R :=
  (∏ c, ∑ j, C (L c j) * X j : MvPolynomial (Fin k) R).coeff (Finsupp.equivFunOnFinite.symm t)

/-- The fibre sizes of a map `κ : I → [k]`. -/
def fiberCount (κ : I → Fin k) : Fin k → ℕ := fun j => (univ.filter fun c => κ c = j).card

lemma prod_linear_eq_sum (L : I → Fin k → R) :
    (∏ c, ∑ j, C (L c j) * X j : MvPolynomial (Fin k) R) =
      ∑ κ : I → Fin k, C (∏ c, L c (κ c)) * monomial (Finsupp.equivFunOnFinite.symm (fiberCount κ)) 1 := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, fiberCount]
  rw [← Finset.prod_fiberwise univ κ (fun c => (X (κ c) : MvPolynomial (Fin k) R))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => (X j : MvPolynomial (Fin k) R)) (fun c hc => by
    rw [(Finset.mem_filter.mp hc).2]), Finset.prod_const]

lemma aCoef_eq_sum (L : I → Fin k → R) (t : Fin k → ℕ) :
    aCoef L t = ∑ κ : I → Fin k, if fiberCount κ = t then ∏ c, L c (κ c) else 0 := by
  classical
  rw [aCoef, prod_linear_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [coeff_C_mul, coeff_monomial]
  by_cases h : fiberCount κ = t
  · rw [if_pos (by rw [h]), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (by
      have := congrArg (fun m : Fin k →₀ ℕ => (m : Fin k → ℕ)) h'
      simpa using this)), if_neg h, mul_zero]

/-- The `0/1` matrix of a map `κ : I → [k]`. -/
def graphExp (κ : I → Fin k) : Fin k → I → ℕ := fun j c => if κ c = j then 1 else 0

lemma graphExp_injective : Function.Injective (graphExp (I := I) (k := k)) := by
  intro κ κ' h
  funext c
  have := congrFun (congrFun h (κ c)) c
  simp only [graphExp, if_true] at this
  by_contra hne
  rw [if_neg (Ne.symm hne)] at this
  exact one_ne_zero this

lemma sum_graphExp (κ : I → Fin k) (j : Fin k) : ∑ c, graphExp κ j c = fiberCount κ j := by
  simp [graphExp, fiberCount, Finset.sum_boole]

lemma multinomial_graphExp (κ : I → Fin k) (j : Fin k) :
    (Nat.multinomial univ (graphExp κ j) : R) = ((fiberCount κ j).factorial : ℕ) := by
  have h := Nat.multinomial_spec (s := univ) (f := graphExp κ j)
  have h1 : ∏ c ∈ (univ : Finset I), (graphExp κ j c).factorial = 1 :=
    Finset.prod_eq_one fun c _ => by simp only [graphExp]; split_ifs <;> rfl
  rw [h1, one_mul, sum_graphExp] at h
  rw [h]

/-- **The row identity.** `[∏_c y_c] ∏_j (∑_c y_c L_(c j))^(t_j) = (∏_j t_j!) a_t(L)` for `∑_j t_j = |I|`. -/
theorem row_identity (L : I → Fin k → R) (t : Fin k → ℕ) :
    (∏ j, (∑ c, C (L c j) * X c) ^ t j : MvPolynomial I R).coeff (oneExp I) =
      ((∏ j, (t j).factorial : ℕ) : R) * aCoef L t := by
  classical
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag]
  rw [Finset.prod_univ_sum, coeff_sum]
  -- the terms
  have hterm : ∀ E : (j : Fin k) → (I → ℕ),
      (∏ j, (Nat.multinomial univ (E j) : MvPolynomial I R) * ∏ c, (C (L c j) * X c) ^ E j c).coeff (oneExp I) =
      if ∀ c, ∑ j, E j c = 1 then (∏ j, (Nat.multinomial univ (E j) : R)) * ∏ c, ∏ j, L c j ^ E j c else 0 := by
    intro E
    have hprod : (∏ j, (Nat.multinomial univ (E j) : MvPolynomial I R) * ∏ c, (C (L c j) * X c) ^ E j c) =
        C ((∏ j, (Nat.multinomial univ (E j) : R)) * ∏ c, ∏ j, L c j ^ E j c) *
          monomial (Finsupp.equivFunOnFinite.symm fun c => ∑ j, E j c) 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        map_mul, map_natCast, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm (s := univ) (t := univ) (f := fun j c => L c j ^ E j c)]
      rw [Finset.prod_comm (s := univ) (t := univ) (f := fun j c => (X c : MvPolynomial I R) ^ E j c)]
      rw [show (C (∏ j, (Nat.multinomial univ (E j) : R)) : MvPolynomial I R) =
        ∏ j, (Nat.multinomial univ (E j) : MvPolynomial I R) by rw [map_prod]; simp]
      ring
    rw [hprod, coeff_C_mul, coeff_monomial]
    by_cases h : ∀ c, ∑ j, E j c = 1
    · rw [if_pos, if_pos h, mul_one]
      ext c; simp [oneExp, h c]
    · rw [if_neg, if_neg h, mul_zero]
      intro h'
      apply h
      intro c
      have := congrArg (fun m : I →₀ ℕ => m c) h'
      simpa [oneExp] using this
  rw [Finset.sum_congr rfl fun E _ => hterm E, ← Finset.sum_filter, aCoef_eq_sum, Finset.mul_sum]
  -- the filtered set is the image of the maps with fibres `t`
  have hset : (Fintype.piFinset fun j => piAntidiag (univ : Finset I) (t j)).filter
      (fun E : (j : Fin k) → (I → ℕ) => ∀ c, ∑ j, E j c = 1) =
      (univ.filter fun κ : I → Fin k => fiberCount κ = t).image graphExp := by
    ext E
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Finset.mem_image, true_and]
    constructor
    · rintro ⟨hrow, hcol⟩
      have hone : ∀ c, ∃ j, E j c = 1 ∧ ∀ j', j' ≠ j → E j' c = 0 := by
        intro c
        have hc := hcol c
        obtain ⟨j, hj⟩ : ∃ j, E j c ≠ 0 := by
          by_contra h; push Not at h; simp [h] at hc
        have hle : E j c ≤ 1 := hc ▸ Finset.single_le_sum (f := fun j => E j c) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
        refine ⟨j, by omega, fun j' hj' => ?_⟩
        have := Finset.add_sum_erase univ (fun j => E j c) (Finset.mem_univ j)
        rw [hc, show E j c = 1 by omega] at this
        have h0 : ∑ x ∈ univ.erase j, E x c = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp h0) j' (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩)
      choose κ hκ1 hκ0 using hone
      have hE : graphExp κ = E := by
        funext j c
        simp only [graphExp]
        split_ifs with h
        · rw [← h, hκ1]
        · rw [hκ0 c j (Ne.symm h)]
      refine ⟨κ, ?_, hE⟩
      funext j
      rw [← sum_graphExp, hE, hrow j]
    · rintro ⟨κ, hκ, rfl⟩
      refine ⟨fun j => by rw [sum_graphExp, hκ], fun c => ?_⟩
      simp [graphExp, Finset.sum_boole]
  rw [hset, Finset.sum_image (fun κ _ κ' _ h => graphExp_injective h)]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have hκ' := (Finset.mem_filter.mp hκ).2
  simp_rw [multinomial_graphExp, hκ']
  congr 1
  · push_cast; rfl
  · refine Finset.prod_congr rfl fun c _ => ?_
    simp only [graphExp, pow_ite, pow_one, pow_zero]
    rw [Finset.prod_ite_eq]
    simp

end AlonTarsiFourP
