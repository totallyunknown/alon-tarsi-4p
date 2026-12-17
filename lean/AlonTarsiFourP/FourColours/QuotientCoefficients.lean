/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSum
import AlonTarsiFourP.Basic.BinomialDeterminant
import AlonTarsiFourP.WeightedCoefficients.TopCoefficient

/-!
# The coefficients of the quotient (Proposition 6.5)

**Proposition 6.5** (abstract form). Let `Q ∈ 𝔽_p[u_0, …, u_3]` be alternating, translation invariant and of total
degree at most `3b - 6`, and put `c = ∑_(a,c,d ∈ 𝔽_p) Δ(0,a,c,d) Q(0,a,c,d)`. Then for every exponent vector `e` with
`0 ≤ e_i < p` and `∑_i e_i = 3b - 6`,
`[u^e] Q = -(c/288) Δ(e)`.

The proof follows the paper: antisymmetrisation against `det(u_i^(a_j))`, `a = b𝟏 - e` (`coeff_mul_altSum`), the
change of coordinates `u_0 = t`, `u_i = t + x_i` of determinant `1` (Lemma 2.5, `topCoefficient`), translation
invariance, the shifted alternant `coeff_altShift` and `12 det(binom(a_j, k)) = Δ(a)` (`twelve_mul_binomDet`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- `Q` is alternating: `Q(u ∘ σ) = sgn(σ) Q(u)`. -/
def IsAltPoly (Q : MvPolynomial (Fin 4) (ZMod p)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4), rename σ Q = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) * Q

/-- `Q` is translation invariant: `Q(u - u_0 𝟏) = Q(u)`. -/
def IsTransInv (Q : MvPolynomial (Fin 4) (ZMod p)) : Prop :=
  aeval (fun i => X i - X 0) Q = Q

/-- The alternant `det(u_i^(a_j)) = ∑_σ sgn(σ) ∏_i u_i^(a_(σ i))`. -/
noncomputable def altSum (p : ℕ) (a : Fin 4 → ℕ) : MvPolynomial (Fin 4) (ZMod p) :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) * ∏ i, X i ^ a (σ i)

/-- The exponent vector `b𝟏`. -/
noncomputable def bOne (p n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p - 1

lemma prod_X_pow_eq_monomial' (n : Fin 4 → ℕ) :
    (∏ i, X i ^ n i : MvPolynomial (Fin 4) (ZMod p)) = monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

lemma coeff_perm_of_alt {Q : MvPolynomial (Fin 4) (ZMod p)} (hQ : IsAltPoly Q) (σ : Equiv.Perm (Fin 4))
    (e : Fin 4 → ℕ) :
    Q.coeff (Finsupp.equivFunOnFinite.symm (e ∘ σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ZMod p) * Q.coeff (Finsupp.equivFunOnFinite.symm e) := by
  have h := coeff_rename_mapDomain σ σ.injective Q (Finsupp.equivFunOnFinite.symm (e ∘ σ))
  have hmap : (Finsupp.equivFunOnFinite.symm (e ∘ σ)).mapDomain σ = Finsupp.equivFunOnFinite.symm e := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [Finsupp.mapDomain_apply_of_injective σ.injective]
    simp
  rw [hmap, hQ σ] at h
  rw [← h]
  rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) = C ((Equiv.Perm.sign σ : ℤ) : ZMod p) by simp,
    coeff_C_mul]

/-- **Antisymmetrisation.** `[u^(b𝟏)] Q det(u_i^(a_j)) = 24 [u^e] Q` for `a = b𝟏 - e`. -/
lemma coeff_mul_altSum {Q : MvPolynomial (Fin 4) (ZMod p)} (hQ : IsAltPoly Q) (e : Fin 4 → ℕ)
    (he : ∀ i, e i ≤ p - 1) :
    (Q * altSum p (fun i => p - 1 - e i)).coeff (bOne p 4) = 24 * Q.coeff (Finsupp.equivFunOnFinite.symm e) := by
  rw [altSum, Finset.mul_sum, coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (Q * (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) * ∏ i, X i ^ (p - 1 - e (σ i)))).coeff
        (bOne p 4) = Q.coeff (Finsupp.equivFunOnFinite.symm e) := by
    intro σ
    rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) (ZMod p)) = C ((Equiv.Perm.sign σ : ℤ) : ZMod p) by simp,
      mul_left_comm, coeff_C_mul, prod_X_pow_eq_monomial', coeff_mul_monomial']
    rw [if_pos (Finsupp.le_def.mpr fun i => by simp [bOne])]
    have hsub : bOne p 4 - Finsupp.equivFunOnFinite.symm (fun i => p - 1 - e (σ i)) =
        Finsupp.equivFunOnFinite.symm (e ∘ σ) := by
      ext i
      simp only [bOne, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply]
      have := he (σ i)
      omega
    rw [hsub, mul_one, coeff_perm_of_alt hQ, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ZMod p) * ((Equiv.Perm.sign σ : ℤ) : ZMod p) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    rw [hsq, one_mul]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  simp [nsmul_eq_mul]
  norm_num

/-! ### The sum over the points `(0, a, c, d)` -/

/-- The exponent vector `(0, b, b, b)`. -/
noncomputable def zbbb (p : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, p - 1, p - 1, p - 1]

/-- For total degree at most `3b`, the sum over the points `(0, a, c, d)` is `-[u_1^b u_2^b u_3^b] P`. -/
lemma sum_eval_eq_neg_coeff (P : MvPolynomial (Fin 4) (ZMod p)) (h : P.totalDegree ≤ 3 * (p - 1)) :
    ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] P = -P.coeff (zbbb p) := by
  classical
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum]
  have hval : ∀ m : Fin 4 →₀ ℕ, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
      eval ![0, a, c, d] (monomial m (P.coeff m)) =
        P.coeff m * ((0 : ZMod p) ^ m 0 * ((if 0 < m 1 ∧ p - 1 ∣ m 1 then -1 else 0) *
          ((if 0 < m 2 ∧ p - 1 ∣ m 2 then -1 else 0) * (if 0 < m 3 ∧ p - 1 ∣ m 3 then -1 else 0)))) := by
    intro m
    simp_rw [eval_monomial_pt]
    simp_rw [← Finset.mul_sum]
    have hsplit : ∑ a : ZMod p, a ^ m 1 * ∑ c : ZMod p, c ^ m 2 * ∑ d : ZMod p, d ^ m 3 =
        (∑ a : ZMod p, a ^ m 1) * ((∑ c : ZMod p, c ^ m 2) * ∑ d : ZMod p, d ^ m 3) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    rw [hsplit, sum_pow_eq, sum_pow_eq, sum_pow_eq]
  have hswap : ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ m ∈ P.support, eval ![0, a, c, d] (monomial m (P.coeff m))
      = ∑ m ∈ P.support, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) := by
    calc _ = ∑ a : ZMod p, ∑ c : ZMod p, ∑ m ∈ P.support, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : ZMod p, ∑ m ∈ P.support, ∑ c : ZMod p, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  simp_rw [hval]
  have hb : 0 < p - 1 := by have := hp.out.two_le; omega
  rw [Finset.sum_eq_single (zbbb p)]
  · have e0 : zbbb p 0 = 0 := rfl
    have e1 : zbbb p 1 = p - 1 := rfl
    have e2 : zbbb p 2 = p - 1 := rfl
    have e3 : zbbb p 3 = p - 1 := rfl
    rw [e0, e1, e2, e3, if_pos ⟨hb, dvd_refl _⟩, pow_zero]
    ring
  · intro m hm hne
    by_cases h0 : m 0 = 0
    · by_cases h1 : 0 < m 1 ∧ p - 1 ∣ m 1
      · by_cases h2 : 0 < m 2 ∧ p - 1 ∣ m 2
        · by_cases h3 : 0 < m 3 ∧ p - 1 ∣ m 3
          · exfalso
            have hdeg := le_totalDegree hm
            rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hdeg
            have e1 := Nat.le_of_dvd h1.1 h1.2
            have e2 := Nat.le_of_dvd h2.1 h2.2
            have e3 := Nat.le_of_dvd h3.1 h3.2
            apply hne
            ext i
            fin_cases i <;> simp [zbbb] <;> omega
          · rw [if_neg h3]; ring
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
    · rw [zero_pow h0]; ring
  · intro hm
    rw [notMem_support_iff.mp hm, zero_mul]

/-! ### The change of coordinates `u_0 = t`, `u_i = t + x_i` -/

/-- The matrix of the substitution `u_0 ↦ u_0`, `u_i ↦ u_0 + u_i`. -/
def shiftMat (p : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p) := fun i k => if k = 0 then 1 else if k = i then 1 else 0

lemma shiftMat_det : (shiftMat p).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [shiftMat, Fin.prod_univ_four]
  · intro i j hij
    have hij' : i < j := hij
    have hj : j ≠ 0 := fun h => by subst h; exact absurd hij' (Fin.not_lt_zero _)
    simp [shiftMat, hj, (ne_of_lt hij').symm]

/-- The substituted variables `∑_k G_(i k) u_k`. -/
noncomputable def shiftVar (p : ℕ) (i : Fin 4) : MvPolynomial (Fin 4) (ZMod p) := ∑ k, C (shiftMat p i k) * X k

lemma shiftVar_eq (i : Fin 4) : shiftVar p i = if i = 0 then X 0 else X 0 + X i := by
  fin_cases i <;> simp [shiftVar, shiftMat, Fin.sum_univ_four]

/-- `u ↦ (0, u_1, u_2, u_3)`. -/
noncomputable def zeroFirst (p : ℕ) (i : Fin 4) : MvPolynomial (Fin 4) (ZMod p) := if i = 0 then 0 else X i

lemma aeval_shiftVar_of_transInv {Q : MvPolynomial (Fin 4) (ZMod p)} (hQ : IsTransInv Q) :
    aeval (shiftVar p) Q = aeval (zeroFirst p) Q := by
  conv_lhs => rw [← hQ]
  rw [comp_aeval_apply]
  have : (fun i : Fin 4 => aeval (shiftVar p) (X i - X 0 : MvPolynomial (Fin 4) (ZMod p))) = zeroFirst p := by
    funext i
    simp only [map_sub, aeval_X, shiftVar_eq, zeroFirst]
    split_ifs <;> simp_all
  rw [this]

/-- Evaluation at `u_0 = 0`, landing in `𝔽_p[x_1, x_2, x_3]`. -/
noncomputable def ev0 (p : ℕ) : MvPolynomial (Fin 4) (ZMod p) →+* MvPolynomial (Fin 3) (ZMod p) :=
  (Polynomial.evalRingHom 0).comp (finSuccEquiv (ZMod p) 3).toRingEquiv.toRingHom

/-- The point `(0, x_1, x_2, x_3)`. -/
noncomputable def cvec (p : ℕ) : Fin 4 → MvPolynomial (Fin 3) (ZMod p) := ![0, X 0, X 1, X 2]

lemma finSuccEquiv_X' (i : Fin 4) :
    finSuccEquiv (ZMod p) 3 (X i) = if i = 0 then Polynomial.X else Polynomial.C (cvec p i) := by
  fin_cases i
  · simp [finSuccEquiv_X_zero]
  · exact finSuccEquiv_X_succ (j := 0)
  · exact finSuccEquiv_X_succ (j := 1)
  · exact finSuccEquiv_X_succ (j := 2)

lemma ev0_X (i : Fin 4) : ev0 p (X i) = cvec p i := by
  simp only [ev0, RingHom.comp_apply]
  erw [finSuccEquiv_X' i]
  split_ifs with h
  · subst h; simp [cvec]
  · simp

lemma coeff_cons_zero (F : MvPolynomial (Fin 4) (ZMod p)) (m : Fin 3 →₀ ℕ) :
    F.coeff (m.cons 0) = (ev0 p F).coeff m := by
  rw [← finSuccEquiv_coeff_coeff, Polynomial.coeff_zero_eq_eval_zero]
  rfl

lemma finSuccEquiv_aeval_zeroFirst (Q : MvPolynomial (Fin 4) (ZMod p)) :
    finSuccEquiv (ZMod p) 3 (aeval (zeroFirst p) Q) = Polynomial.C (ev0 p Q) := by
  have h : ((finSuccEquiv (ZMod p) 3).toRingEquiv.toRingHom.comp (aeval (zeroFirst p)).toRingHom) =
      Polynomial.C.comp (ev0 p) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev0, finSuccEquiv_apply]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, ev0_X]
      by_cases h0 : i = 0
      · subst h0; simp [zeroFirst, cvec]
      · simp only [zeroFirst, if_neg h0]
        erw [finSuccEquiv_X' i]
        rw [if_neg h0]
  exact RingHom.congr_fun h Q

lemma finSuccEquiv_shiftVar (i : Fin 4) :
    finSuccEquiv (ZMod p) 3 (shiftVar p i) = Polynomial.X + Polynomial.C (cvec p i) := by
  rw [shiftVar_eq]
  split_ifs with h
  · subst h; simp [finSuccEquiv_X_zero, cvec]
  · rw [map_add, finSuccEquiv_X_zero, finSuccEquiv_X' i, if_neg h]

lemma ev0_vandermonde : ev0 p (vandermonde 4) = vdm (cvec p) := by
  simp only [vandermonde, vdm, map_prod, map_sub, ev0_X]

lemma bOne_four : bOne p 4 = Finsupp.cons (p - 1) (bOne p 3) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [bOne]
  · simp [bOne]

lemma zbbb_eq : zbbb p = Finsupp.cons 0 (bOne p 3) := by
  ext i
  fin_cases i <;> rfl

lemma vdm_sub_const (t : ZMod p) (e : Fin 4 → ZMod p) : vdm (fun i => t - e i) = vdm e := by
  simp only [vdm_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp only [vdm, Finset.univ_eq_empty, Finset.prod_empty]
  ring

/-- **Proposition 6.5** (abstract form). For an alternating, translation invariant `Q` of total degree at most
`3b - 6` and `e` with `e_i ≤ b`, `∑_i e_i = 3b - 6`: `[u^e] Q = -(c/288) Δ(e)`, where
`c = ∑_(a,c,d ∈ 𝔽_p) Δ(0,a,c,d) Q(0,a,c,d)`. -/
theorem q_coeff (hp5 : 5 ≤ p) {Q : MvPolynomial (Fin 4) (ZMod p)} (halt : IsAltPoly Q) (htr : IsTransInv Q)
    (hdeg : Q.totalDegree ≤ 3 * (p - 1) - 6) (e : Fin 4 → ℕ) (he : ∀ i, e i ≤ p - 1)
    (hsum : ∑ i, e i = 3 * (p - 1) - 6) :
    Q.coeff (Finsupp.equivFunOnFinite.symm e) =
      -((∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (vandermonde 4 * Q)) *
        vdm (fun i => (e i : ZMod p))) * (288 : ZMod p)⁻¹ := by
  set a : Fin 4 → ℕ := fun i => p - 1 - e i with ha
  have hsa : ∑ i, a i = (p - 1) + 6 := by
    simp only [ha, Fin.sum_univ_four] at hsum ⊢
    have := he 0; have := he 1; have := he 2; have := he 3
    omega
  -- antisymmetrisation and the change of coordinates
  have h1 := coeff_mul_altSum halt e he
  have h2 := topCoefficient p hp.out (ZMod p) 4 (shiftMat p) (Q * altSum p a)
  rw [shiftMat_det, one_pow, one_mul] at h2
  change (aeval (shiftVar p) (Q * altSum p a)).coeff (bOne p 4) = (Q * altSum p a).coeff (bOne p 4) at h2
  rw [map_mul, aeval_shiftVar_of_transInv htr, bOne_four, ← finSuccEquiv_coeff_coeff, map_mul,
    finSuccEquiv_aeval_zeroFirst, Polynomial.coeff_C_mul] at h2
  have h3 : finSuccEquiv (ZMod p) 3 (aeval (shiftVar p) (altSum p a)) =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : Polynomial (MvPolynomial (Fin 3) (ZMod p))) *
        ∏ i, (Polynomial.X + Polynomial.C (cvec p i)) ^ (a (σ i)) := by
    simp only [altSum, map_sum, map_mul, map_intCast, map_prod, map_pow, aeval_X, finSuccEquiv_shiftVar]
  rw [h3, coeff_altShift (cvec p) a (p - 1) hsa] at h2
  -- the sum over `(0, a, c, d)`
  have hdegP : (vandermonde 4 * Q : MvPolynomial (Fin 4) (ZMod p)).totalDegree ≤ 3 * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    have := (vandermonde_isHomogeneous (p := p)).totalDegree_le
    omega
  rw [sum_eval_eq_neg_coeff _ hdegP, zbbb_eq, coeff_cons_zero, map_mul, ev0_vandermonde]
  -- arithmetic
  have h12 : (12 : ZMod p) * (binomDet a : ZMod p) = vdm (fun i => (e i : ZMod p)) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) (twelve_mul_binomDet a)
    simp only [Int.cast_mul, Int.cast_ofNat] at this
    rw [this]
    have hmap : (((vdm fun i => (a i : ℤ)) : ℤ) : ZMod p) = vdm fun i => ((p - 1 : ℕ) : ZMod p) - (e i : ZMod p) := by
      simp only [vdm, Int.cast_prod, Int.cast_sub, Int.cast_natCast, ha]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.cast_sub (he j), Nat.cast_sub (he i)]
    rw [hmap, vdm_sub_const]
  have h288 : (288 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((288 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have h2 : (2 : ℕ) ∣ 288 := by norm_num
    have hp' := hp.out
    have : p ∣ 2 ^ 5 * 3 ^ 2 := by norm_num; exact h'
    rcases (Nat.Prime.dvd_mul hp').mp this with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h); omega
  rw [eq_mul_inv_iff_mul_eq₀ h288]
  have key : (24 : ZMod p) * Q.coeff (Finsupp.equivFunOnFinite.symm e) =
      (binomDet a : ZMod p) * (vdm (cvec p) * ev0 p Q).coeff (bOne p 3) := by
    change (Q * altSum p a).coeff (bOne p 4) = _ at h1
    rw [bOne_four] at h1
    rw [← h1, ← h2]
    rw [show ev0 p Q * ((binomDet a : MvPolynomial (Fin 3) (ZMod p)) * vdm (cvec p)) =
      C (binomDet a : ZMod p) * (vdm (cvec p) * ev0 p Q) by rw [map_intCast]; ring, coeff_C_mul]
  linear_combination 12 * key + (vdm (cvec p) * ev0 p Q).coeff (bOne p 3) * h12

end AlonTarsiFourP
