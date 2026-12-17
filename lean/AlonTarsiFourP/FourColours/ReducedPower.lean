/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.Series
import AlonTarsiFourP.FourColours.SquareZero

/-!
# The reduced `p`-th power `Ξ_p` and `ℱ' = f^b f'` (Section 6.2, Step 2)

Over the integers `p Ξ_p(Y) = det(Y)^p - det(Y^[p])`, with `Ξ_p = ∑_M (a(M)/p) Y^M` over the regular box matrices `M`
not of the form `p P` (`XiZ_spec`). Hence `∂_e Ξ_p = det(Y)^b ∂_e det(Y) - K_e(Y)`, where `K_e` collects the
permutation monomials through `e` with one factor `Y_e` removed (`pderiv_XiZ`).

In `𝔄[t]` put `ℱ(t) = Ξ_p(V(t))`. Since `V_e(t)^p = 1` and the signed count of the permutations through a position
vanishes, `K_e(V(t)) = 0`, and the chain rule gives **`ℱ' = f^b f'`** (`calF_derivative`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants Equiv

variable {p : ℕ} [hp : Fact p.Prime]

open scoped Classical in
/-- The regular box matrices not of the form `p P`. -/
noncomputable def xiSet (p : ℕ) : Finset (Matrix (Fin 4) (Fin 4) ℕ) :=
  (boxMatrices p 4).filter fun M => ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p) ∧ ¬ IsPermScale p M

/-- `Ξ_p = ∑_M (a(M)/p) Y^M` over the integers. -/
noncomputable def XiZ (p : ℕ) : MvPolynomial (Fin 4 × Fin 4) ℤ :=
  ∑ M ∈ xiSet p, monomial (expOf M) (aCoeff p M / p)

/-- `det(Y^[p]) = ∑_σ sgn(σ) Y^(p P_σ)`. -/
noncomputable def permPoly (p : ℕ) : MvPolynomial (Fin 4 × Fin 4) ℤ :=
  ∑ σ : Perm (Fin 4), monomial (expOf (permScale p σ)) (sgn σ)

open scoped Classical in
/-- `p Ξ_p = det(Y)^p - det(Y^[p])`. -/
lemma XiZ_spec (hodd : p ≠ 2) : (p : MvPolynomial (Fin 4 × Fin 4) ℤ) * XiZ p = detX 4 ^ p - permPoly p := by
  rw [eq_sub_iff_add_eq, detX_pow_eq_box, ← Finset.sum_filter_add_sum_filter_not _ (IsPermScale p)]
  have hpP : ∑ M ∈ (boxMatrices p 4).filter (IsPermScale p), monomial (expOf M) (aCoeff p M) = permPoly p := by
    rw [filter_permScale, Finset.sum_image (fun σ _ τ _ h => permScale_injective h), permPoly]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [aCoeff_permScale hodd σ (permScale p σ) (fun i j => rfl)]
  rw [hpP, add_comm]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun M => (∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)]
  have hnr : ∑ M ∈ ((boxMatrices p 4).filter fun M => ¬ IsPermScale p M).filter
      (fun M => ¬ ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)), monomial (expOf M) (aCoeff p M) = 0 := by
    refine Finset.sum_eq_zero fun M hM => ?_
    rw [aCoeff_eq_zero_of_not_regular M (Finset.mem_filter.mp hM).2, monomial_zero]
  rw [hnr, add_zero, Finset.filter_filter, XiZ, Finset.mul_sum]
  refine Finset.sum_congr (by ext M; simp only [Finset.mem_filter, xiSet]; tauto) fun M hM => ?_
  have hM' : ¬ IsPermScale p M := by
    exact (Finset.mem_filter.mp hM).2.1
  rw [show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from (map_natCast C p).symm, C_mul_monomial,
    Int.mul_ediv_cancel' (p_dvd_aCoeff M hM')]

/-- `K_e`: the permutation monomials through `e` with one factor `Y_e` removed. -/
noncomputable def Kpoly (p : ℕ) (e : Fin 4 × Fin 4) : MvPolynomial (Fin 4 × Fin 4) ℤ :=
  ∑ σ : Perm (Fin 4), if σ e.1 = e.2 then monomial (expOf (permScale p σ) - Finsupp.single e 1) (sgn σ)
    else 0

lemma pderiv_permPoly (e : Fin 4 × Fin 4) :
    pderiv e (permPoly p) = (p : MvPolynomial (Fin 4 × Fin 4) ℤ) * Kpoly p e := by
  rw [permPoly, map_sum, Kpoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv_monomial, expOf_apply]
  simp only [permScale]
  split_ifs with h
  · rw [show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from (map_natCast C p).symm, C_mul_monomial,
      mul_comm]
  · simp

lemma natCast_ne_zero_mvpoly : (p : MvPolynomial (Fin 4 × Fin 4) ℤ) ≠ 0 := by
  rw [show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from (map_natCast C p).symm, Ne, C_eq_zero]
  exact_mod_cast hp.out.ne_zero

/-- `∂_e Ξ_p = det(Y)^b ∂_e det(Y) - K_e`. -/
lemma pderiv_XiZ (hodd : p ≠ 2) (e : Fin 4 × Fin 4) :
    pderiv e (XiZ p) = detX 4 ^ (p - 1) * pderiv e (detX 4) - Kpoly p e := by
  apply mul_left_cancel₀ (natCast_ne_zero_mvpoly (p := p))
  have h := congrArg (pderiv e) (XiZ_spec hodd)
  rw [show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from (map_natCast C p).symm] at h ⊢
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_sub, Derivation.leibniz_pow,
    pderiv_permPoly, show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from (map_natCast C p).symm] at h
  rw [h, nsmul_eq_mul, smul_eq_mul, show (p : MvPolynomial (Fin 4 × Fin 4) ℤ) = C (p : ℤ) from
    (map_natCast C p).symm]
  ring

/-- **The chain rule** for `t ↦ F(v(t))`, `F` an integer polynomial. -/
lemma derivative_aeval {ι S : Type*} [Fintype ι] [CommRing S] (v : ι → Polynomial S)
    (F : MvPolynomial ι ℤ) :
    Polynomial.derivative (aeval v F) = ∑ i, aeval v (pderiv i F) * Polynomial.derivative (v i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    rw [show algebraMap ℤ (Polynomial S) a = (a : Polynomial S) from rfl, Polynomial.derivative_intCast]
  | add F G hF hG =>
    rw [map_add, Polynomial.derivative_add, hF, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X F j h =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, h, Finset.sum_mul]
    have : ∀ i, aeval v (pderiv i (F * X j)) * Polynomial.derivative (v i) =
        aeval v (pderiv i F) * Polynomial.derivative (v i) * v j +
          (if i = j then aeval v F * Polynomial.derivative (v i) else 0) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same, map_one, mul_one, if_true]; ring
      · simp only [Pi.single_apply, if_neg (Ne.symm hij), if_neg hij, map_zero, mul_zero, zero_add]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `ℱ(t) = Ξ_p(V(t))` in `𝔄[t]`. -/
noncomputable def calF (p : ℕ) [Fact p.Prime] : Polynomial (GA p) := aeval (fun e => Vser e) (XiZ p)

lemma aeval_detX : aeval (fun e => (Vser e : Polynomial (GA p))) (detX 4) = fser p := by
  rw [detX, AlgHom.map_det, fser]
  congr 1
  ext i j
  simp [AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_apply]

/-- The signed count of the permutations through a position vanishes. -/
lemma sum_sgn_through (e : Fin 4 × Fin 4) :
    ∑ σ : Perm (Fin 4), (if σ e.1 = e.2 then sgn σ else 0) = 0 := by
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin 4, a ≠ b ∧ a ≠ e.1 ∧ b ≠ e.1 := by
    fin_cases e <;> simp <;> decide
  set τ := swap a b
  have h := Equiv.sum_comp (Equiv.mulRight τ) (fun σ => if σ e.1 = e.2 then sgn σ else 0)
  have hfix : τ e.1 = e.1 := swap_apply_of_ne_of_ne ha.symm hb.symm
  have hτ : ((Perm.sign τ : ℤˣ) : ℤ) = -1 := by simp [τ, Perm.sign_swap hab]
  simp only [Equiv.coe_mulRight, Perm.mul_apply, hfix, sgn, Perm.sign_mul, Units.val_mul, hτ, mul_neg,
    mul_one] at h
  have h2 : ∑ σ : Perm (Fin 4), (if σ e.1 = e.2 then -((Perm.sign σ : ℤˣ) : ℤ) else 0) =
      -∑ σ : Perm (Fin 4), (if σ e.1 = e.2 then ((Perm.sign σ : ℤˣ) : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [h2] at h
  show ∑ σ : Perm (Fin 4), (if σ e.1 = e.2 then ((Perm.sign σ : ℤˣ) : ℤ) else 0) = 0
  omega

lemma aeval_Kpoly (e : Fin 4 × Fin 4) : aeval (fun e => (Vser e : Polynomial (GA p))) (Kpoly p e) = 0 := by
  rw [Kpoly, map_sum]
  have hterm : ∀ σ : Perm (Fin 4), aeval (fun e => (Vser e : Polynomial (GA p)))
      (if σ e.1 = e.2 then monomial (expOf (permScale p σ) - Finsupp.single e 1) (sgn σ) else 0) =
      (if σ e.1 = e.2 then (sgn σ : Polynomial (GA p)) else 0) * Vser e ^ (p - 1) := by
    intro σ
    split_ifs with h
    · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      rw [show algebraMap ℤ (Polynomial (GA p)) (sgn σ) = (sgn σ : Polynomial (GA p))
        from rfl]
      congr 1
      rw [Finset.prod_congr rfl (g := fun i => if i = e then Vser e ^ (p - 1) else 1) (fun i _ => ?_),
        Finset.prod_ite_eq' Finset.univ e, if_pos (Finset.mem_univ e)]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, expOf_apply, permScale, Finsupp.single_apply]
      by_cases hi : i = e
      · subst hi; simp [h]
      · rw [if_neg (Ne.symm hi), if_neg hi, Nat.sub_zero]
        split_ifs
        · exact Vser_pow i
        · exact pow_zero _
    · simp
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.sum_mul]
  have := sum_sgn_through e
  have h' : ∑ σ : Perm (Fin 4), (if σ e.1 = e.2 then (sgn σ : Polynomial (GA p)) else 0) = 0 := by
    have := congrArg (fun z : ℤ => (z : Polynomial (GA p))) this
    simpa [Int.cast_sum, apply_ite] using this
  rw [h', zero_mul]

/-- **`ℱ' = f^b f'`.** -/
theorem calF_derivative (hodd : p ≠ 2) :
    Polynomial.derivative (calF p) = fser p ^ (p - 1) * Polynomial.derivative (fser p) := by
  rw [calF, derivative_aeval, ← aeval_detX, derivative_aeval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pderiv_XiZ hodd, map_sub, map_mul, map_pow, aeval_Kpoly, sub_zero, mul_assoc]

end AlonTarsiFourP
