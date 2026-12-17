/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.WeightedCoefficients.TopCoefficient
import AlonTarsiFourP.CyclicForms.RaisingPower

/-!
# The interpolation identity (Lemma 3.5)

Let `f(t) = ∑_{j=0}^d x_j t^j` with variables `x_0, ..., x_d`, `phi` homogeneous of degree `b - d`, and `u_1, ..., u_d`
further variables. **Lemma 3.5** (`interpolation`), in the form used here:
`[x_0^b ⋯ x_d^b] phi(x) ∏_i f(u_i)^b f'(u_i) = (-1)^q Δ(u)^(p+1) phi(h_0(u), ..., h_d(u))`, where
`∏_k (u_k - t) = ∑_r h_r(u) t^r`. Dividing by `Δ(u)^p` gives the paper's statement (with `v_i = -1/u_i`, the
`h_r(u)/∏_k u_k` are the coefficients of `∏_k (1 + v_k t)`).

## Proof (as in the paper)

Over the field `K = 𝔽_p(u)` the change of coordinates `a_0 = f(0)`, `a_i = f(u_i)` has determinant
`∏_i u_i Δ(u)` (`det_interpMat`), and by Lemma 2.5 the top coefficient is multiplied by its `b`-th power. The factors
`a_i^b` saturate `a_1, ..., a_d`, so only `a_1 = ⋯ = a_d = 0` matters; there `f(t) = a_0 h(t)/h(0)`
(`interpMat_inv_col`), and `f'(u_i) = a_0 h'(u_i)/h(0)` with `∏_i h'(u_i) = (-1)^q Δ(u)^2`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix
open scoped Nat

/-! ## The polynomial `h(t) = ∏_k (c_k - t)` -/

section HPoly

variable {R : Type*} [CommRing R] {d : ℕ}

/-- `h(t) = ∏_k (c_k - t)`. -/
noncomputable def hPoly (c : Fin d → R) : Polynomial R := ∏ k, (Polynomial.C (c k) - Polynomial.X)

lemma hPoly_eval_self (c : Fin d → R) (i : Fin d) : (hPoly c).eval (c i) = 0 := by
  classical
  rw [hPoly, Polynomial.eval_prod, prod_eq_zero (mem_univ i)]
  simp

lemma hPoly_coeff_zero (c : Fin d → R) : (hPoly c).coeff 0 = ∏ k, c k := by
  rw [hPoly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

lemma hPoly_natDegree_le (c : Fin d → R) : (hPoly c).natDegree ≤ d := by
  unfold hPoly
  have h1 : ∀ k, (Polynomial.C (c k) - Polynomial.X : Polynomial R).natDegree ≤ 1 := fun k => by
    compute_degree
  calc _ ≤ ∑ k, (Polynomial.C (c k) - Polynomial.X : Polynomial R).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k : Fin d, 1 := sum_le_sum fun k _ => h1 k
    _ = d := by simp

lemma hPoly_derivative_eval (c : Fin d → R) (i : Fin d) :
    (Polynomial.derivative (hPoly c)).eval (c i) = -∏ k ∈ univ.erase i, (c k - c i) := by
  classical
  have h : hPoly c = (Polynomial.C (c i) - Polynomial.X) * ∏ k ∈ univ.erase i, (Polynomial.C (c k) - Polynomial.X) := by
    rw [hPoly]
    exact (mul_prod_erase univ (fun k => Polynomial.C (c k) - Polynomial.X) (mem_univ i)).symm
  rw [h, Polynomial.derivative_mul]
  simp [Polynomial.eval_prod]

/-- `∏_i ∏_{k ≠ i} (c_k - c_i) = (-1)^binom(d,2) Δ(c)^2`. -/
lemma prod_prod_erase_sub (c : Fin d → R) :
    ∏ i, ∏ k ∈ univ.erase i, (c k - c i) = (-1) ^ d.choose 2 * vdm c ^ 2 := by
  classical
  have hsplit : ∀ i : Fin d, ∏ k ∈ univ.erase i, (c k - c i) =
      (∏ k ∈ Ioi i, (c k - c i)) * ∏ k ∈ Iio i, (c k - c i) := by
    intro i
    rw [← prod_union]
    · congr 1
      ext k
      simp only [mem_union, mem_Ioi, mem_Iio, mem_erase, mem_univ, and_true]
      constructor
      · intro h; rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    · exact disjoint_left.2 fun k h1 h2 => by simp at h1 h2; omega
  simp only [hsplit, prod_mul_distrib]
  have h2 : ∏ i : Fin d, ∏ k ∈ Iio i, (c k - c i) = (-1) ^ d.choose 2 * vdm c := by
    have : ∏ i : Fin d, ∏ k ∈ Iio i, (c k - c i) = ∏ i : Fin d, ∏ k ∈ Iio i, (-1 : R) * (c i - c k) :=
      prod_congr rfl fun i _ => prod_congr rfl fun k _ => by ring
    rw [this]
    simp only [prod_mul_distrib, prod_const]
    rw [vdm, prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      have : ∑ i : Fin d, (Iio i).card = ∑ i : Fin d, (i : ℕ) := sum_congr rfl fun i _ => by simp
      rw [this, sum_fin_val]
    · rw [prod_sigma', prod_sigma']
      refine prod_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [h2, vdm]; ring

end HPoly

/-! ## The interpolation matrix -/

section InterpMat

variable {K : Type*} [Field K] {d : ℕ}

/-- The matrix of the coordinates `a_0 = f(0)`, `a_(i+1) = f(c_i)`: row `0` is `(1, 0, ..., 0)`, row `i + 1` is
`(1, c_i, ..., c_i^d)`. -/
def interpMat (c : Fin d → K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun r k => Fin.cases (if k = 0 then 1 else 0) (fun i => c i ^ (k : ℕ)) r

@[simp] lemma interpMat_zero (c : Fin d → K) (k : Fin (d + 1)) : interpMat c 0 k = if k = 0 then 1 else 0 := rfl

@[simp] lemma interpMat_succ (c : Fin d → K) (i : Fin d) (k : Fin (d + 1)) :
    interpMat c i.succ k = c i ^ (k : ℕ) := rfl

lemma det_interpMat (c : Fin d → K) : (interpMat c).det = (∏ i, c i) * vdm c := by
  rw [det_succ_row_zero, sum_eq_single 0]
  · simp only [interpMat_zero, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have : (interpMat c).submatrix Fin.succ Fin.succ =
        Matrix.of fun i k : Fin d => c i * Matrix.vandermonde c i k := by
      ext i k; simp [pow_succ, mul_comm, Matrix.vandermonde_apply]
    rw [this, det_mul_column, ← vdm_eq_det]
  · intro j _ hj; rw [interpMat_zero, if_neg hj]; simp
  · simp

/-- The coefficient vector of `h` is mapped to `h(0) e_0`. -/
lemma interpMat_mulVec_hPoly (c : Fin d → K) :
    interpMat c *ᵥ (fun r : Fin (d + 1) => (hPoly c).coeff r) = Pi.single 0 (∏ i, c i) := by
  funext r
  refine Fin.cases ?_ (fun i => ?_) r
  · simp [mulVec, dotProduct, hPoly_coeff_zero]
  · simp only [mulVec, dotProduct, interpMat_succ, Pi.single_apply, Fin.succ_ne_zero, if_false]
    rw [← hPoly_eval_self c i, Polynomial.eval_eq_sum_range' (n := d + 1) (by have := hPoly_natDegree_le c; omega),
      Fin.sum_univ_eq_sum_range (fun k => c i ^ k * (hPoly c).coeff k)]
    exact sum_congr rfl fun k _ => mul_comm _ _

/-- The first column of the inverse: `(G⁻¹)_(r 0) h(0) = h_r`. -/
lemma interpMat_inv_col (c : Fin d → K) (hdet : (interpMat c).det ≠ 0) (r : Fin (d + 1)) :
    (interpMat c)⁻¹ r 0 * ∏ i, c i = (hPoly c).coeff r := by
  have hu : IsUnit (interpMat c).det := isUnit_iff_ne_zero.2 hdet
  have h := congrArg (fun v => (interpMat c)⁻¹ *ᵥ v) (interpMat_mulVec_hPoly c)
  simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at h
  have := congrFun h r
  rw [this]
  simp [mulVec, dotProduct, Pi.single_apply]

end InterpMat

/-! ## The top coefficient -/

section TopCoeff

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {d : ℕ}

/-- The linear form `f(c) = ∑_k c^k x_k`. -/
noncomputable def ellK (c : K) : MvPolynomial (Fin (d + 1)) K := ∑ k : Fin (d + 1), C (c ^ (k : ℕ)) * X k

/-- The linear form `f'(c) = ∑_k k c^(k-1) x_k`. -/
noncomputable def ellDK (c : K) : MvPolynomial (Fin (d + 1)) K :=
  ∑ k : Fin (d + 1), C (((k : ℕ) : K) * c ^ ((k : ℕ) - 1)) * X k

lemma linSubst_interpMat_succ (c : Fin d → K) (i : Fin d) :
    linSubst (interpMat c) (X i.succ : MvPolynomial (Fin (d + 1)) K) = ellK (c i) := by
  rw [linSubst_X]; simp [ellK]

lemma linSubst_inv_ellK (c : Fin d → K) (hdet : (interpMat c).det ≠ 0) (i : Fin d) :
    linSubst (interpMat c)⁻¹ (ellK (c i) : MvPolynomial (Fin (d + 1)) K) = X i.succ := by
  rw [← linSubst_interpMat_succ, linSubst_linSubst, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), linSubst_one,
    AlgHom.id_apply]

/-- The collapse `x_0 ↦ x_0`, `x_r ↦ 0` for `r ≠ 0`. -/
noncomputable def collapseVal (r : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K :=
  Fin.cases (X 0) (fun _ => 0) r

/-- Collapsing to `x_0` does not change the coefficient of `x_0^n`. -/
lemma coeff_collapse (Ψ : MvPolynomial (Fin (d + 1)) K) (n : ℕ) :
    (aeval collapseVal Ψ).coeff (Finsupp.single 0 n) = Ψ.coeff (Finsupp.single 0 n) := by
  classical
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum, coeff_sum]
  have hmono : ∀ m : Fin (d + 1) →₀ ℕ, aeval collapseVal (monomial m (Ψ.coeff m)) =
      if ∀ r : Fin d, m r.succ = 0 then monomial (Finsupp.single 0 (m 0)) (Ψ.coeff m) else 0 := by
    intro m
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), algebraMap_eq, Fin.prod_univ_succ]
    simp only [collapseVal, Fin.cases_zero, Fin.cases_succ]
    split_ifs with h
    · rw [prod_eq_one fun r _ => by rw [h r, pow_zero], mul_one, X_pow_eq_monomial, C_mul_monomial, mul_one]
    · push Not at h
      obtain ⟨r, hmr⟩ := h
      rw [prod_eq_zero (mem_univ r) (by rw [zero_pow hmr]), mul_zero, mul_zero]
  simp only [hmono]
  rw [sum_eq_single (Finsupp.single 0 n)]
  · rw [if_pos (fun r => by simp [Finsupp.single_apply, Fin.succ_ne_zero]), Finsupp.single_eq_same, coeff_monomial,
      if_pos rfl]
  · intro m _ hm
    split_ifs with h
    · rw [coeff_monomial, if_neg]
      intro he; apply hm; ext r
      refine Fin.cases ?_ (fun r' => ?_) r
      · rw [← he]; simp
      · rw [h r']; simp [Finsupp.single_apply, Fin.succ_ne_zero]
    · rfl
  · intro h; rw [Finsupp.notMem_support_iff.1 h]; split_ifs <;> simp

/-- Substituting `x_r ↦ γ_r x_0` into a homogeneous form of degree `n`. -/
lemma aeval_scale_homogeneous {phi : MvPolynomial (Fin (d + 1)) K} {n : ℕ} (hphi : phi.IsHomogeneous n)
    (γ : Fin (d + 1) → K) :
    aeval (fun r => C (γ r) * (X 0 : MvPolynomial (Fin (d + 1)) K)) phi = C (eval γ phi) * X 0 ^ n := by
  classical
  conv_lhs => rw [phi.as_sum]
  conv_rhs => rw [phi.as_sum]
  rw [map_sum, map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : ∑ r, m r = n := by
    have := hphi (MvPolynomial.mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply]; simp [Finsupp.sum_fintype]
  rw [aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    algebraMap_eq]
  simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, prod_pow_eq_pow_sum, hdeg, map_mul]
  ring

lemma eval_scale_homogeneous {phi : MvPolynomial (Fin (d + 1)) K} {n : ℕ} (hphi : phi.IsHomogeneous n)
    (w : Fin (d + 1) → K) (t : K) : eval (fun r => w r * t) phi = t ^ n * eval w phi := by
  classical
  conv_lhs => rw [phi.as_sum]
  conv_rhs => rw [phi.as_sum]
  rw [map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : ∑ r, m r = n := by
    have := hphi (MvPolynomial.mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply]; simp [Finsupp.sum_fintype]
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]
  ring

/-- The top coefficient after the change of coordinates. -/
lemma coeff_top_interp (c : Fin d → K) (hdet : (interpMat c).det ≠ 0) (hd : d ≤ p - 1)
    {phi : MvPolynomial (Fin (d + 1)) K} (hphi : phi.IsHomogeneous (p - 1 - d)) :
    (phi * ∏ i, (ellK (c i) ^ (p - 1) * ellDK (c i))).coeff (topExpo (Fin (d + 1)) p) =
      (interpMat c).det ^ (p - 1) * (eval (fun r => (interpMat c)⁻¹ r 0) phi *
        ∏ i, ∑ k : Fin (d + 1), ((k : ℕ) : K) * c i ^ ((k : ℕ) - 1) * (interpMat c)⁻¹ k 0) := by
  classical
  have hu : IsUnit (interpMat c).det := isUnit_iff_ne_zero.2 hdet
  have hF : phi * ∏ i, (ellK (c i) ^ (p - 1) * ellDK (c i)) =
      linSubst (interpMat c) (linSubst (interpMat c)⁻¹ (phi * ∏ i, (ellK (c i) ^ (p - 1) * ellDK (c i)))) := by
    rw [linSubst_linSubst, nonsing_inv_mul _ hu, linSubst_one, AlgHom.id_apply]
  rw [hF, coeff_top_linSubst]
  congr 1
  have hZ : linSubst (interpMat c)⁻¹ (phi * ∏ i, (ellK (c i) ^ (p - 1) * ellDK (c i))) =
      (linSubst (interpMat c)⁻¹ phi * ∏ i, linSubst (interpMat c)⁻¹ (ellDK (c i))) *
        monomial (∑ i : Fin d, Finsupp.single i.succ (p - 1)) 1 := by
    rw [map_mul, map_prod]
    simp only [map_mul, map_pow, linSubst_inv_ellK c hdet]
    rw [monomial_sum_one]
    simp only [X_pow_eq_monomial, prod_mul_distrib]
    ring
  have hsing : ∀ r : Fin (d + 1), (∑ i : Fin d, Finsupp.single i.succ (p - 1)) r =
      Fin.cases 0 (fun _ => p - 1) r := by
    intro r
    rw [Finsupp.finsetSum_apply]
    refine Fin.cases ?_ (fun r' => ?_) r
    · rw [Fin.cases_zero]; exact sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm
    · rw [Fin.cases_succ, sum_eq_single r']
      · simp
      · intro i _ hi; exact Finsupp.single_eq_of_ne (fun h => hi (Fin.succ_injective _ h.symm))
      · simp
  have hle : (∑ i : Fin d, Finsupp.single i.succ (p - 1)) ≤ topExpo (Fin (d + 1)) p := by
    rw [Finsupp.le_def]
    intro r
    rw [hsing, topExpo_apply]
    refine Fin.cases ?_ (fun r' => ?_) r <;> simp
  rw [hZ, coeff_mul_monomial', if_pos hle, mul_one]
  have htop : topExpo (Fin (d + 1)) p - ∑ i : Fin d, Finsupp.single i.succ (p - 1) = Finsupp.single 0 (p - 1) := by
    ext r
    rw [Finsupp.tsub_apply, hsing, topExpo_apply]
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp
    · simp [Finsupp.single_apply, Fin.succ_ne_zero]
  rw [htop, ← coeff_collapse]
  have hcomp : (aeval collapseVal).comp (linSubst (interpMat c)⁻¹) =
      aeval fun r => C ((interpMat c)⁻¹ r 0) * (X 0 : MvPolynomial (Fin (d + 1)) K) := by
    refine MvPolynomial.algHom_ext fun r => ?_
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X, Fin.sum_univ_succ]
    simp [collapseVal, Fin.cases_zero, Fin.cases_succ]
  have happ : ∀ Ψ, aeval collapseVal (linSubst (interpMat c)⁻¹ Ψ) =
      aeval (fun r => C ((interpMat c)⁻¹ r 0) * (X 0 : MvPolynomial (Fin (d + 1)) K)) Ψ := fun Ψ => by
    rw [← hcomp]; rfl
  rw [map_mul, map_prod, happ, aeval_scale_homogeneous hphi]
  simp only [happ]
  have hD : ∀ i, aeval (fun r => C ((interpMat c)⁻¹ r 0) * (X 0 : MvPolynomial (Fin (d + 1)) K)) (ellDK (c i)) =
      C (∑ k : Fin (d + 1), ((k : ℕ) : K) * c i ^ ((k : ℕ) - 1) * (interpMat c)⁻¹ k 0) * X 0 := by
    intro i
    simp only [ellDK, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    ring
  simp only [hD]
  have hprod : ∏ i : Fin d, (C (∑ k : Fin (d + 1), ((k : ℕ) : K) * c i ^ ((k : ℕ) - 1) * (interpMat c)⁻¹ k 0) *
      (X 0 : MvPolynomial (Fin (d + 1)) K)) =
      C (∏ i : Fin d, ∑ k : Fin (d + 1), ((k : ℕ) : K) * c i ^ ((k : ℕ) - 1) * (interpMat c)⁻¹ k 0) * X 0 ^ d := by
    rw [prod_mul_distrib, ← map_prod, prod_const, card_univ, Fintype.card_fin]
  rw [hprod]
  have h2 : ∀ (a S : K), C a * (X 0 : MvPolynomial (Fin (d + 1)) K) ^ (p - 1 - d) * (C S * X 0 ^ d) =
      C (a * S) * X 0 ^ (p - 1) := fun a S => by
    have e : (X 0 : MvPolynomial (Fin (d + 1)) K) ^ (p - 1 - d) * X 0 ^ d = X 0 ^ (p - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [map_mul]
    linear_combination (C a * C S) * e
  rw [h2, X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]

lemma derivative_eval_hPoly_fin (c : Fin d → K) (x : K) :
    (Polynomial.derivative (hPoly c)).eval x =
      ∑ k : Fin (d + 1), ((k : ℕ) : K) * x ^ ((k : ℕ) - 1) * (hPoly c).coeff k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) (d + 1)
    (by have := hPoly_natDegree_le c; omega)]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℕ) : K) * x ^ (k - 1) * (hPoly c).coeff k)]
  exact sum_congr rfl fun k _ => by ring

/-- **Lemma 3.5** over a field: for distinct nonzero `c_i` and `φ` homogeneous of degree `b - d`,
`[x^(b𝟙)] φ(x) ∏_i f(c_i)^b f'(c_i) = (-1)^q Δ(c)^(p+1) φ(h_0, ..., h_d)` with `∏_k (c_k - t) = ∑_r h_r t^r`. -/
theorem coeff_top_interp_closed (c : Fin d → K) (hc : ∀ i, c i ≠ 0) (hv : vdm c ≠ 0) (hd : d ≤ p - 1)
    {phi : MvPolynomial (Fin (d + 1)) K} (hphi : phi.IsHomogeneous (p - 1 - d)) :
    (phi * ∏ i, (ellK (c i) ^ (p - 1) * ellDK (c i))).coeff (topExpo (Fin (d + 1)) p) =
      (-1) ^ (d + 1).choose 2 * vdm c ^ (p + 1) * eval (fun r : Fin (d + 1) => (hPoly c).coeff (r : ℕ)) phi := by
  set P := ∏ i, c i
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun i _ => hc i
  have hdet : (interpMat c).det ≠ 0 := by rw [det_interpMat]; exact mul_ne_zero hP hv
  have hγ : (fun r : Fin (d + 1) => (interpMat c)⁻¹ r 0) = fun r : Fin (d + 1) => (hPoly c).coeff (r : ℕ) * P⁻¹ := by
    funext r
    rw [← interpMat_inv_col c hdet r, mul_assoc, mul_inv_cancel₀ hP, mul_one]
  have hγk : ∀ k : Fin (d + 1), (interpMat c)⁻¹ k 0 = (hPoly c).coeff (k : ℕ) * P⁻¹ := fun k => congrFun hγ k
  have hs : ∀ i, ∑ k : Fin (d + 1), ((k : ℕ) : K) * c i ^ ((k : ℕ) - 1) * (interpMat c)⁻¹ k 0 =
      P⁻¹ * -∏ k ∈ univ.erase i, (c k - c i) := by
    intro i
    rw [← hPoly_derivative_eval, derivative_eval_hPoly_fin, mul_sum]
    exact sum_congr rfl fun k _ => by rw [hγk]; ring
  rw [coeff_top_interp c hdet hd hphi]
  simp only [hs]
  rw [hγ, eval_scale_homogeneous hphi, det_interpMat]
  simp only [hs, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_neg, prod_prod_erase_sub]
  have hpow : P ^ (p - 1) * P⁻¹ ^ (p - 1 - d) * P⁻¹ ^ d = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd, ← mul_pow, mul_inv_cancel₀ hP, one_pow]
  have hq : (-1 : K) ^ (d + 1).choose 2 = (-1) ^ d * (-1) ^ d.choose 2 := by
    rw [choose_succ_two, pow_add, mul_comm]
  rw [hq, show p + 1 = (p - 1) + 2 by have := hp.out.two_le; omega, pow_add]
  linear_combination ((-1) ^ d * (-1) ^ d.choose 2 * vdm c ^ (p - 1) * vdm c ^ 2 *
    eval (fun r : Fin (d + 1) => (hPoly c).coeff (r : ℕ)) phi) * hpow

end TopCoeff

end AlonTarsiFourP
