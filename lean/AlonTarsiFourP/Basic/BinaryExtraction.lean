/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.ResidueWeight

/-!
# Squarefree extraction by binary points (Section 4.2)

For a polynomial `P` in `r` variables whose monomials have total degree at most `r`,
`[x_1 ⋯ x_r] P = ∑_(x ∈ {0,1}^r) (-1)^(r - |x|) P(x)` (`coeff_one_eq_sum_binary`): the alternating sum over the
binary points annihilates every monomial that misses a variable.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- The binary point of a set of variables. -/
def binPt (s : Finset σ) : σ → R := fun v => if v ∈ s then 1 else 0

/-- The exponent vector `𝟏`. -/
noncomputable def oneExp (σ : Type*) [Fintype σ] : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

lemma sum_binary_monomial (m : σ →₀ ℕ) :
    ∑ s : Finset σ, (-1 : R) ^ (Fintype.card σ - s.card) * eval (binPt s) (monomial m (1 : R)) =
      ∏ v, (if m v = 0 then 0 else 1) := by
  classical
  have hrhs : ∏ v, (if m v = 0 then (0 : R) else 1) = ∏ v, ((fun _ => (1 : R)) v + (fun v => -((0 : R) ^ m v)) v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : m v = 0
    · rw [if_pos h]; simp only [h, pow_zero]; ring
    · rw [if_neg h]; simp only [zero_pow h]; ring
  rw [hrhs, Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), one_mul, Finset.prod_const_one, one_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ s)]
  have h1 : ∏ v ∈ univ.filter (· ∈ s), binPt (R := R) s v ^ m v = 1 :=
    Finset.prod_eq_one fun v hv => by rw [binPt, if_pos (Finset.mem_filter.mp hv).2, one_pow]
  have h2 : ∏ v ∈ univ.filter (· ∉ s), binPt (R := R) s v ^ m v = ∏ v ∈ univ \ s, (0 : R) ^ m v := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_congr rfl fun v hv => by rw [binPt, if_neg (Finset.mem_sdiff.mp hv).2]
  rw [h1, h2, one_mul, Finset.prod_neg, Finset.card_sdiff, Finset.card_univ, Finset.inter_univ]

/-- **Squarefree extraction by binary points.** For `P` of total degree at most `r = |σ|`,
`[∏_v x_v] P = ∑_(s ⊆ σ) (-1)^(r - |s|) P(𝟏_s)`. -/
theorem coeff_one_eq_sum_binary (P : MvPolynomial σ R) (hP : P.totalDegree ≤ Fintype.card σ) :
    P.coeff (oneExp σ) = ∑ s : Finset σ, (-1 : R) ^ (Fintype.card σ - s.card) * eval (binPt s) P := by
  classical
  conv_rhs => rw [P.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ P.support, ∑ s : Finset σ, (-1 : R) ^ (Fintype.card σ - s.card) *
      eval (binPt s) (monomial m (P.coeff m)) = if m = oneExp σ then P.coeff m else 0 := by
    intro m hm
    have : ∀ s : Finset σ, (-1 : R) ^ (Fintype.card σ - s.card) * eval (binPt s) (monomial m (P.coeff m)) =
        P.coeff m * ((-1 : R) ^ (Fintype.card σ - s.card) * eval (binPt s) (monomial m (1 : R))) := by
      intro s
      rw [show monomial m (P.coeff m) = C (P.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one], map_mul,
        eval_C]
      ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_binary_monomial]
    by_cases hall : ∀ v, m v ≠ 0
    · have hm1 : m = oneExp σ := by
        have hdeg := le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
        ext v
        simp only [oneExp, Finsupp.coe_equivFunOnFinite_symm]
        by_contra hne
        have hv : 2 ≤ m v := by have := hall v; omega
        have : ∑ w, m w > ∑ _w : σ, 1 := by
          apply Finset.sum_lt_sum (fun w _ => Nat.one_le_iff_ne_zero.mpr (hall w)) ⟨v, Finset.mem_univ _, by omega⟩
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
        omega
      rw [if_pos hm1, Finset.prod_eq_one (fun v _ => by rw [if_neg (hall v)]), mul_one]
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [if_pos hv]), mul_zero, if_neg]
      rintro rfl
      simp [oneExp] at hv
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h)

end AlonTarsiFourP
