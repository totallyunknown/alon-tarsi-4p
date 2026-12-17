/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.TwistedCyclic

/-!
# The fixed monomials of `det Z_n(t)`

A monomial in the `x_(i,j)` is fixed by the shift of the row index iff its exponent depends only on `j`. In
`det Z_n(t)` the only such monomials are `∏_i x_(i,j)` (the permutation with the constant step `j`), with the
coefficient `t^j` when `n` is odd (`coeff_det_Zt_single`, `coeff_det_Zt_unpsiT`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {n w : ℕ} [NeZero n]

/-- The exponent with `x_(i,j)` to the power `a_j` for every row `i`. -/
noncomputable def unpsiT (a : Fin (w + 1) →₀ ℕ) : Fin n × Fin (w + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => a v.2

@[simp] lemma unpsiT_apply (a : Fin (w + 1) →₀ ℕ) (v : Fin n × Fin (w + 1)) :
    unpsiT (n := n) a v = a v.2 := rfl

/-- The monomial of a choice `g` of steps along a permutation `σ`. -/
noncomputable def monoT (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin (w + 1)) : Fin n × Fin (w + 1) →₀ ℕ :=
  ∑ i, Finsupp.single (σ i, g i) 1

lemma monoT_apply (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin (w + 1)) (r : Fin n) (j : Fin (w + 1)) :
    monoT σ g (r, j) = if g (σ.symm r) = j then 1 else 0 := by
  classical
  rw [monoT, Finsupp.finsetSum_apply]
  rw [Fintype.sum_eq_single (σ.symm r)]
  · rw [Finsupp.single_apply, Equiv.apply_symm_apply]
    by_cases h : g (σ.symm r) = j
    · simp [h]
    · rw [if_neg (fun h' => h (Prod.ext_iff.1 h').2), if_neg h]
  · intro i hi
    rw [Finsupp.single_apply, if_neg]
    intro h
    have h1 : σ i = r := (Prod.ext_iff.1 h).1
    exact hi (by rw [← h1, Equiv.symm_apply_apply])

/-- The Leibniz expansion of `det Z_n(t)` along choices of steps. -/
lemma det_Zt_eq : (Zt n w).det = ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin (w + 1),
    ((Equiv.Perm.sign σ : ℤ) : Polynomial (RX n w)) *
      (if ∀ i, i = σ i + stp (g i) then
        Polynomial.C (monomial (monoT σ g) (1 : ℤ)) * Polynomial.X ^ (∑ i, wrapN (σ i) (g i)) else 0) := by
  classical
  rw [Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  unfold Zt
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  congr 1
  rw [Fintype.prod_ite_zero]
  congr 1
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, monoT, monomial_sum_one]
  rfl

lemma coeff_det_Zt (k : ℕ) (μ : Fin n × Fin (w + 1) →₀ ℕ) :
    ((Zt n w).det.coeff k).coeff μ = ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin (w + 1),
      if (∀ i, i = σ i + stp (g i)) ∧ k = ∑ i, wrapN (σ i) (g i) ∧ μ = monoT σ g then
        (Equiv.Perm.sign σ : ℤ) else 0 := by
  classical
  rw [det_Zt_eq, Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun g _ => ?_
  have hz : ∀ (z : ℤ) (P : RX n w), ((z : RX n w) * P).coeff μ = z * P.coeff μ := by
    intro z P
    rw [show (z : RX n w) = C z by rw [← map_intCast (C : ℤ →+* RX n w), Int.cast_id], coeff_C_mul]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  split_ifs with h1 h2 h2
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos h2.2.1, hz, h2.2.2, coeff_monomial, if_pos rfl, mul_one]
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h3
    · rw [hz, coeff_monomial, if_neg (fun h => h2 ⟨h1, h3, h.symm⟩), mul_zero]
    · simp
  · exact absurd h2.1 h1
  · simp

lemma eq_single_of_unpsiT_eq_monoT {a : Fin (w + 1) →₀ ℕ} {σ : Equiv.Perm (Fin n)} {g : Fin n → Fin (w + 1)}
    (h : unpsiT a = monoT σ g) : a = Finsupp.single (g 0) 1 ∧ ∀ i, g i = g 0 := by
  have ha : ∀ r, a = Finsupp.single (g (σ.symm r)) 1 := by
    intro r
    ext j
    have := congrArg (fun f => f (r, j)) h
    simp only [unpsiT_apply, monoT_apply] at this
    rw [this, Finsupp.single_apply]
  have h0 := ha (σ 0)
  rw [Equiv.symm_apply_apply] at h0
  refine ⟨h0, fun i => ?_⟩
  have hi := ha (σ i)
  rw [Equiv.symm_apply_apply] at hi
  exact Finsupp.single_left_injective one_ne_zero (hi.symm.trans h0)

lemma sum_wrapN_const (hw : w < n) (j : Fin (w + 1)) :
    ∑ i : Fin n, wrapN ((Equiv.subRight (stp j)) i) j = j.val := by
  classical
  rw [Fintype.sum_equiv (Equiv.subRight (stp j)) _ (fun r => wrapN r j) (fun _ => rfl)]
  simp only [wrapN]
  rw [Fin.sum_univ_eq_sum_range (fun r => if n ≤ r + j.val then 1 else 0) n, sum_boole]
  have : (range n).filter (fun r => n ≤ r + j.val) = Ico (n - j.val) n := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]
  have := j.isLt
  push_cast
  omega

lemma unpsiT_single_eq_monoT (j : Fin (w + 1)) :
    unpsiT (n := n) (Finsupp.single j 1) = monoT (Equiv.subRight (stp j)) (fun _ => j) := by
  ext ⟨r, j'⟩
  rw [unpsiT_apply, monoT_apply, Finsupp.single_apply]

/-- **The fixed monomial `∏_i x_(i,j)`** has the coefficient `t^j` in `det Z_n(t)` (`n` odd). -/
theorem coeff_det_Zt_single (hw : w < n) (hn : Odd n) (j : Fin (w + 1)) (k : ℕ) :
    ((Zt n w).det.coeff k).coeff (unpsiT (Finsupp.single j 1)) = if k = j.val then 1 else 0 := by
  classical
  rw [coeff_det_Zt, Fintype.sum_eq_single (Equiv.subRight (stp j))]
  · rw [Fintype.sum_eq_single (fun _ => j)]
    · have hc : ∀ i : Fin n, i = (Equiv.subRight (stp (n := n) j)) i + stp ((fun _ => j) i) := fun i => by
        rw [Equiv.subRight_apply, sub_add_cancel]
      rw [sum_wrapN_const hw]
      have hs : (Equiv.Perm.sign (Equiv.subRight (stp (n := n) j)) : ℤ) = 1 := by
        rw [show (Equiv.subRight (stp (n := n) j)) = Equiv.addRight (-stp j) by
          ext i; simp [sub_eq_add_neg], sign_addRight_of_odd hn]
        rfl
      by_cases hk : k = j.val
      · rw [if_pos ⟨hc, hk, unpsiT_single_eq_monoT j⟩, if_pos hk, hs]
      · rw [if_neg (fun h => hk h.2.1), if_neg hk]
    · intro g hg
      rw [if_neg]
      rintro ⟨-, -, h⟩
      obtain ⟨h1, h2⟩ := eq_single_of_unpsiT_eq_monoT h
      have : g 0 = j := Finsupp.single_left_injective one_ne_zero h1.symm
      exact hg (funext fun i => by rw [h2, this])
  · intro σ hσ
    refine sum_eq_zero fun g _ => ?_
    rw [if_neg]
    rintro ⟨hc, -, h⟩
    obtain ⟨h1, h2⟩ := eq_single_of_unpsiT_eq_monoT h
    have hg : ∀ i, g i = j := fun i => by
      rw [h2]; exact Finsupp.single_left_injective one_ne_zero h1.symm
    apply hσ
    refine Equiv.ext fun i => ?_
    have := hc i
    rw [hg] at this
    rw [Equiv.subRight_apply]
    conv_rhs => rw [this]
    rw [add_sub_cancel_right]

/-- **The other fixed monomials** do not occur in `det Z_n(t)`. -/
theorem coeff_det_Zt_unpsiT_eq_zero {a : Fin (w + 1) →₀ ℕ} (ha : ∀ j, a ≠ Finsupp.single j 1) (k : ℕ) :
    ((Zt n w).det.coeff k).coeff (unpsiT a) = 0 := by
  classical
  rw [coeff_det_Zt]
  refine sum_eq_zero fun σ _ => sum_eq_zero fun g _ => ?_
  rw [if_neg]
  rintro ⟨-, -, h⟩
  exact ha _ (eq_single_of_unpsiT_eq_monoT h).1

end AlonTarsiFourP
