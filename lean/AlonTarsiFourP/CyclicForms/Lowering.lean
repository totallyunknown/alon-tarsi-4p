/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceInfinitesimal

/-!
# The lowering equations (3.2)

**Equation (3.2)** (`lowering_H : LoweringStatement p s`): for `s ≤ bp`, `D_k H_s = 0` in the truncated moment ring
for `1 ≤ k ≤ b`.

## Proof

In the moments the seed derivation `∂_c x_d = x_(d-c)` is `∑_(k ≤ b) c^k/k! D_k` (`ofMoments_Dc`), by the binomial
theorem `(j + c)^i/i! = ∑_k c^k/k! j^(i-k)/(i-k)!`. By `seedLowering`, `∑_(k ≥ 1) c^k/k! D_k H_s = 0` for every
`c ≠ 0` (the term `k = 0` is the Euler operator, `D_0 H_s = s H_s`), and a polynomial of degree `≤ b` in `c`
vanishing on all of `𝔽_p` is zero.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Moments

lemma toMoments_ofMoments (F : MvPolynomial (Fin p) (ZMod p)) : toMoments p (ofMoments p F) = F := by
  have : (toMoments p).comp (ofMoments p) = AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, ofMoments, aeval_X, momentY_eq, map_sum, AlgHom.id_apply]
    simp only [map_mul, algHom_C, MvPolynomial.algebraMap_eq, toMoments, aeval_X, mul_sum]
    rw [sum_comm]
    have hinv := Matrix.mul_nonsing_inv (Vmat p) (isUnit_iff_ne_zero.2 det_Vmat_ne_zero)
    rw [sum_eq_single i]
    · simp only [← mul_assoc, ← map_mul]
      rw [← sum_mul, ← map_sum]
      rw [show ∑ k, Vmat p i k * (Vmat p)⁻¹ k i = (Vmat p * (Vmat p)⁻¹) i i from rfl, hinv,
        Matrix.one_apply_eq, map_one, one_mul]
    · intro k _ hk
      simp only [← mul_assoc, ← map_mul]
      rw [← sum_mul, ← map_sum]
      rw [show ∑ m, Vmat p i m * (Vmat p)⁻¹ m k = (Vmat p * (Vmat p)⁻¹) i k from rfl, hinv,
        Matrix.one_apply_ne (Ne.symm hk), map_zero, zero_mul]
    · simp
  rw [← AlgHom.comp_apply, this, AlgHom.id_apply]

/-- `∑_(k ≤ b) c^k/k! D_k`. -/
noncomputable def Dc (c : Fin p) : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)) :=
  ∑ k : Fin p, ((((c : ℕ) : ZMod p) ^ (k : ℕ)) * (((k : ℕ)! : ZMod p))⁻¹) • lowering p (k : ℕ)

lemma binom_factorial_identity' {n : ℕ} (hn : n < p) (j c : ZMod p) :
    (j + c) ^ n * ((n ! : ℕ) : ZMod p)⁻¹ =
      ∑ k ∈ range (n + 1), c ^ k * ((k ! : ℕ) : ZMod p)⁻¹ * (j ^ (n - k) * (((n - k) ! : ℕ) : ZMod p)⁻¹) := by
  rw [add_comm, add_pow, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have h1 := Nat.choose_mul_factorial_mul_factorial hk'
  have hf : ∀ m, m ≤ n → ((m ! : ℕ) : ZMod p) ≠ 0 := fun m hm => factorial_ne_zero_zmod (by omega)
  have h2 : ((n.choose k : ℕ) : ZMod p) = ((n ! : ℕ) : ZMod p) * ((k ! : ℕ) : ZMod p)⁻¹ *
      (((n - k) ! : ℕ) : ZMod p)⁻¹ := by
    rw [← h1]; push_cast
    field_simp [hf k hk', hf (n - k) (by omega)]
  rw [h2]
  field_simp [hf n le_rfl]

lemma natCast_add_fin (j c : Fin p) : (((j + c : Fin p) : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) + ((c : ℕ) : ZMod p) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

lemma dC_momentY (c : Fin p) (i : Fin p) :
    dC c (momentY p (i : ℕ)) =
      ∑ k ∈ range ((i : ℕ) + 1), C (((c : ℕ) : ZMod p) ^ k * ((k ! : ℕ) : ZMod p)⁻¹) * momentY p ((i : ℕ) - k) := by
  have hL : dC c (momentY p (i : ℕ)) = ∑ j : Fin p,
      C ((((j : ℕ) : ZMod p) + ((c : ℕ) : ZMod p)) ^ (i : ℕ) * (((i : ℕ)! : ℕ) : ZMod p)⁻¹) * X j := by
    rw [momentY, momentX, der_C_mul, map_sum, mul_sum]
    simp only [der_C_mul, dC, mkDerivation_X]
    rw [← Equiv.sum_comp (Equiv.addRight c)]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, natCast_add_fin, map_mul]
    ring
  have hR : ∑ k ∈ range ((i : ℕ) + 1), C (((c : ℕ) : ZMod p) ^ k * ((k ! : ℕ) : ZMod p)⁻¹) * momentY p ((i : ℕ) - k) =
      ∑ j : Fin p, C (∑ k ∈ range ((i : ℕ) + 1), ((c : ℕ) : ZMod p) ^ k * ((k ! : ℕ) : ZMod p)⁻¹ *
        (((j : ℕ) : ZMod p) ^ ((i : ℕ) - k) * ((((i : ℕ) - k) ! : ℕ) : ZMod p)⁻¹)) * X j := by
    simp only [momentY, momentX, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [hL, hR]
  refine sum_congr rfl fun j _ => ?_
  rw [binom_factorial_identity' i.2]

lemma ofMoments_Dc_X (c i : Fin p) : ofMoments p (Dc c (X i)) = dC c (ofMoments p (X i)) := by
  rw [ofMoments, aeval_X, dC_momentY, ← ofMoments, Dc, derivation_sum_apply, map_sum]
  simp only [Derivation.smul_apply, lowering_X, map_smul]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((((c : ℕ) : ZMod p) ^ k) * ((k ! : ℕ) : ZMod p)⁻¹) •
      ofMoments p (if h : k ≤ (i : ℕ) then X ⟨(i : ℕ) - k, by omega⟩ else 0)) p]
  rw [← sum_range_add_sum_Ico _ (show (i : ℕ) + 1 ≤ p from i.2)]
  rw [sum_eq_zero (s := Ico ((i : ℕ) + 1) p) (fun k hk => by
    rw [dif_neg (by have := (mem_Ico.1 hk).1; omega), map_zero, smul_zero]), add_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [dif_pos (Nat.lt_succ_iff.1 (mem_range.1 hk)), ofMoments, aeval_X, smul_eq_C_mul]

lemma ofMoments_Dc (c : Fin p) (F : MvPolynomial (Fin p) (ZMod p)) :
    ofMoments p (Dc c F) = dC c (ofMoments p F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, algHom_C, MvPolynomial.algebraMap_eq, derivation_C]
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG, map_add]
  | mul_X F i hF =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ofMoments_Dc_X, hF, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma Dc_toMoments (c : Fin p) (G : MvPolynomial (Fin p) (ZMod p)) :
    Dc c (toMoments p G) = toMoments p (dC c G) := by
  have h := ofMoments_Dc c (toMoments p G)
  rw [ofMoments_toMoments] at h
  rw [← toMoments_ofMoments (Dc c (toMoments p G)), h]

lemma toMoments_truncIdeal :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, toMoments p F ∈ truncIdeal (Fin p) (ZMod p) p := by
  intro F hF
  have : Ideal.map (toMoments p) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin p) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_pow, toMoments, aeval_X]
    exact linear_pow_mem _
  exact this (Ideal.mem_map_of_mem _ hF)

/-- The relation `∑_(k ≥ 1) c^k/k! D_k H_s = 0` in the truncated moment ring. -/
lemma sum_lowering_eq_zero {s : ℕ} (hs : s ≤ (p - 1) * p) {c : Fin p} (hc : c ≠ 0) :
    ∑ k ∈ Ico 1 p, ((((c : ℕ) : ZMod p) ^ k) * ((k ! : ℕ) : ZMod p)⁻¹) • trunc p (lowering p k (Hmom p s)) = 0 := by
  have h1 := seedLowering hs hc
  rw [← mem_truncIdeal_iff] at h1
  have h2 := toMoments_truncIdeal _ h1
  rw [map_sub, map_mul, algHom_C, MvPolynomial.algebraMap_eq, ← Dc_toMoments, mem_truncIdeal_iff, map_sub,
    sub_eq_zero] at h2
  have h3 : trunc p (Dc c (Hmom p s)) = (s : ZMod p) • Hmom p s := by
    rw [Hmom, trunc_derivation_trunc, h2, C_mul', map_smul]
  rw [Dc, derivation_sum_apply, map_sum] at h3
  simp only [Derivation.smul_apply, map_smul] at h3
  rw [Fin.sum_univ_eq_sum_range (fun k => ((((c : ℕ) : ZMod p) ^ k) * ((k ! : ℕ) : ZMod p)⁻¹) •
      trunc p (lowering p k (Hmom p s))) p] at h3
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ p from hp.out.pos), sum_range_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, mul_one, one_smul, lowering_zero_of_isHomogeneous (isHomogeneous_Hmom s), map_smul,
    Hmom, trunc_trunc, ← Hmom] at h3
  have := congrArg (fun F => F - (s : ZMod p) • Hmom p s) h3
  simp only [add_sub_cancel_left, sub_self] at this
  exact this

/-- **Equation (3.2)** (lowering equations): `D_k H_s = 0` for `1 ≤ k ≤ b`, for every border `s ≤ bp`. -/
theorem lowering_H {s : ℕ} (hs : s ≤ (p - 1) * p) : LoweringStatement p s := by
  classical
  intro k hk1 hk
  refine MvPolynomial.ext _ _ fun m => ?_
  change _ = (0 : ZMod p)
  set a : ℕ → ZMod p := fun j => (trunc p (lowering p j (Hmom p s))).coeff m * ((j ! : ℕ) : ZMod p)⁻¹ with ha
  set P : Polynomial (ZMod p) := ∑ j ∈ Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j with hP
  have hdeg : P.natDegree < Fintype.card (Fin p) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := p - 1) fun j hj => ?_)
      (by have := hp.out.one_lt; omega)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := (mem_Ico.1 hj).2; omega
  have heval : ∀ c : Fin p, P.eval (((c : ℕ) : ZMod p)) = 0 := by
    intro c
    rw [hP, Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hc : c = 0
    · rw [hc]
      refine sum_eq_zero fun j hj => ?_
      rw [Fin.val_zero, Nat.cast_zero, zero_pow (by have := (mem_Ico.1 hj).1; omega), mul_zero]
    · have := congrArg (fun F : MvPolynomial (Fin p) (ZMod p) => F.coeff m) (sum_lowering_eq_zero hs hc)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      rw [← this]
      refine sum_congr rfl fun j _ => ?_
      rw [ha]; ring
  have hinj : Function.Injective fun c : Fin p => (((c : ℕ) : ZMod p)) := by
    intro a b hab
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hab
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  have hP0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj heval hdeg
  have hcoef := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff k) hP0
  simp only [hP, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoef
  rw [sum_eq_single k (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd (mem_Ico.2 ⟨hk1, by omega⟩) h),
    if_pos rfl, ha] at hcoef
  have hf : ((k ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  exact (mul_eq_zero.1 hcoef).resolve_right (inv_ne_zero hf)

/-- **Theorem 3.13** (moment form) from Proposition 3.11 alone: `H_dp = ε_d 𝒫_(1,...,d)(A)`. -/
theorem productFormula_of_alternating {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) (halt : AlternatingStatement p d) :
    ProductFormulaMomentStatement p d :=
  productFormula hd1 hd (lowering_H (Nat.mul_le_mul_right p hd)) halt

end Moments

end AlonTarsiFourP
