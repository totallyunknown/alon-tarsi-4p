/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Statements

/-!
# Top coefficients under linear changes of variables (Lemma 2.5)

Let `K` be a field of characteristic `p` and `b = p - 1`. For a matrix `G` let `linSubst G` be the substitution
`z_i ↦ ∑_k G_ik z_k`. **Lemma 2.5** (`coeff_top_linSubst`, `topCoefficient`): for every polynomial `F`,
`[z_1^b ⋯ z_n^b] F(Gz) = det(G)^b [z_1^b ⋯ z_n^b] F(z)`.

## Proof

* Only the top monomial of `F` contributes (`coeff_top_linSubst_monomial`): a monomial with an exponent at least `p`
  contains `z_i^p`, whose image `(∑_k G_ik z_k)^p = ∑_k G_ik^p z_k^p` has no top coefficient after multiplication;
  a reduced monomial other than the top one has smaller degree, and the substitution preserves degrees.
* Hence `[top] F(Gz) = χ(G) [top] F` with `χ(G) = [top] (Gz)^(b 𝟙)`, and `χ` is multiplicative because the
  substitutions compose (`linSubst_linSubst`).
* `χ(diag D) = ∏ D_i^b`; for a transvection `t(c)`, `χ(t(c))^p = χ(t(pc)) = χ(1) = 1`, so `χ(t(c)) = 1` in the field
  `K` of characteristic `p`. This replaces the paper's direct computation for elementary matrices.
* Every matrix over a field is a product of transvections, a diagonal matrix and transvections (Mathlib), so
  `χ(G) = det(G)^b`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

/-- The exponent vector of `z_1^b ⋯ z_n^b`. -/
noncomputable def topExpo (ι : Type*) [Fintype ι] (p : ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p - 1

@[simp] lemma topExpo_apply {ι : Type*} [Fintype ι] (p : ℕ) (i : ι) : topExpo ι p i = p - 1 := rfl

section Top

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear change of variables `z_i ↦ ∑_k G_ik z_k`. -/
noncomputable def linSubst (G : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval fun i => ∑ k, C (G i k) * X k


/-- `χ(G)`, the top coefficient of the image of the top monomial. -/
noncomputable def chi (p : ℕ) (G : Matrix ι ι K) : K := (linSubst G (monomial (topExpo ι p) 1)).coeff (topExpo ι p)

lemma linSubst_X (G : Matrix ι ι K) (i : ι) : linSubst G (X i) = ∑ k, C (G i k) * X k := by
  simp [linSubst]

lemma linSubst_monomial (G : Matrix ι ι K) (M : ι →₀ ℕ) :
    linSubst G (monomial M 1) = ∏ i, (∑ k, C (G i k) * X k) ^ M i := by
  rw [linSubst, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]

lemma isHomogeneous_linForm (G : Matrix ι ι K) (i : ι) :
    (∑ k, C (G i k) * X k : MvPolynomial ι K).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun k _ => by
    simpa using (isHomogeneous_C ι (G i k)).mul (isHomogeneous_X K k)

lemma isHomogeneous_linSubst_monomial (G : Matrix ι ι K) (M : ι →₀ ℕ) :
    (linSubst G (monomial M 1)).IsHomogeneous M.degree := by
  rw [linSubst_monomial, Finsupp.degree_eq_sum]
  refine (IsHomogeneous.prod _ _ (fun i => M i) fun i _ => ?_)
  simpa using (isHomogeneous_linForm G i).pow (M i)

lemma degree_topExpo : (topExpo ι p).degree = Fintype.card ι * (p - 1) := by
  rw [Finsupp.degree_eq_sum]; simp

/-- Only the top monomial contributes to the top coefficient. -/
lemma coeff_top_linSubst_monomial (G : Matrix ι ι K) (M : ι →₀ ℕ) (hM : M ≠ topExpo ι p) :
    (linSubst G (monomial M 1)).coeff (topExpo ι p) = 0 := by
  by_cases hbig : ∃ i, p ≤ M i
  · obtain ⟨i, hi⟩ := hbig
    have hsplit : monomial M (1 : K) = X i ^ p * monomial (M - Finsupp.single i p) 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)]
    rw [hsplit, map_mul, map_pow, linSubst_X, sum_pow_char, sum_mul, coeff_sum]
    refine sum_eq_zero fun k _ => ?_
    rw [mul_pow, ← map_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial_mul']
    rw [ite_eq_right]
    intro hle
    have := hle k
    simp at this
    have := hp.out.one_lt
    omega
  · push Not at hbig
    have hle : ∀ i, M i ≤ p - 1 := fun i => by have := hbig i; omega
    have hdeg : M.degree ≠ (topExpo ι p).degree := by
      intro hd
      apply hM
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hd
      have := (Finset.sum_eq_sum_iff_of_le (s := univ) (fun i _ => (hle i : M i ≤ topExpo ι p i))).1 hd
      ext i
      exact this i (mem_univ i)
    exact (isHomogeneous_linSubst_monomial G M).coeff_eq_zero hdeg.symm

/-- The top coefficient of `F(Gz)` is `χ(G)` times the top coefficient of `F`. -/
lemma coeff_top_linSubst_eq_mul_chi (G : Matrix ι ι K) (F : MvPolynomial ι K) :
    (linSubst G F).coeff (topExpo ι p) = F.coeff (topExpo ι p) * chi p G := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ M, (linSubst G (monomial M (F.coeff M))).coeff (topExpo ι p) =
      F.coeff M * (linSubst G (monomial M 1)).coeff (topExpo ι p) := fun M => by
    rw [show monomial M (F.coeff M) = C (F.coeff M) * monomial M 1 by rw [C_mul_monomial, mul_one], map_mul,
      linSubst, aeval_C, algebraMap_eq, coeff_C_mul]
  simp only [hterm]
  by_cases htop : topExpo ι p ∈ F.support
  · rw [sum_eq_single (topExpo ι p) (fun M _ hM => by rw [coeff_top_linSubst_monomial G M hM, mul_zero])
      (fun h => absurd htop h)]
    rfl
  · rw [Finsupp.notMem_support_iff.1 htop, zero_mul]
    exact sum_eq_zero fun M hM => by
      have : M ≠ topExpo ι p := fun h => htop (h ▸ hM)
      rw [coeff_top_linSubst_monomial G M this, mul_zero]

/-- The substitutions compose: `(F(Hz))(Gz) = F(HGz)`. -/
lemma linSubst_linSubst (G H : Matrix ι ι K) (F : MvPolynomial ι K) :
    linSubst G (linSubst H F) = linSubst (H * G) F := by
  have : (linSubst G).comp (linSubst H) = linSubst (H * G) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, linSubst, aeval_C, algebraMap_eq,
      aeval_X, Matrix.mul_apply, map_sum, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    ring
  rw [← this]; rfl

lemma chi_mul (G H : Matrix ι ι K) : chi p (H * G) = chi p H * chi p G := by
  rw [chi, ← linSubst_linSubst, coeff_top_linSubst_eq_mul_chi]
  rfl

lemma linSubst_one : (linSubst (1 : Matrix ι ι K)) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [linSubst_X]
  simp [Matrix.one_apply]

lemma chi_one : chi p (1 : Matrix ι ι K) = 1 := by
  rw [chi, linSubst_one, AlgHom.id_apply, coeff_monomial, if_pos rfl]

lemma chi_pow (G : Matrix ι ι K) (n : ℕ) : chi p (G ^ n) = chi p G ^ n := by
  induction n with
  | zero => simp [chi_one]
  | succ n ih => rw [pow_succ, chi_mul, ih, pow_succ]

lemma chi_diagonal (D : ι → K) : chi p (diagonal D) = (∏ i, D i) ^ (p - 1) := by
  have h : linSubst (diagonal D) (monomial (topExpo ι p) 1) = C ((∏ i, D i) ^ (p - 1)) * monomial (topExpo ι p) 1 := by
    rw [linSubst_monomial]
    have : ∀ i, (∑ k, C (diagonal D i k) * X k : MvPolynomial ι K) = C (D i) * X i := fun i => by
      rw [sum_eq_single i (fun k _ hk => by simp [diagonal_apply_ne _ (Ne.symm hk)]) (by simp)]
      simp
    simp only [this, mul_pow, prod_mul_distrib, topExpo_apply, ← map_pow, ← map_prod, ← prod_pow]
    congr 1
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  rw [chi, h, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]

lemma transvection_pow (i j : ι) (hij : i ≠ j) (c : K) (n : ℕ) :
    transvection i j c ^ n = transvection i j (n * c) := by
  induction n with
  | zero => simp [transvection_zero]
  | succ n ih => rw [pow_succ, ih, transvection_mul_transvection_same (h := hij)]; push_cast; ring_nf

lemma chi_transvection (i j : ι) (hij : i ≠ j) (c : K) : chi p (transvection i j c) = 1 := by
  have h1 : chi p (transvection i j c) ^ p = 1 := by
    rw [← chi_pow, transvection_pow i j hij, CharP.cast_eq_zero, zero_mul, transvection_zero, chi_one]
  have h2 : (chi p (transvection i j c) - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h2)

lemma chi_list_prod (L : List (Matrix.TransvectionStruct ι K)) :
    chi p (L.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
  induction L with
  | nil => simp [chi_one]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, chi_mul, ih, mul_one]
    exact chi_transvection _ _ t.hij _

lemma det_list_prod (L : List (Matrix.TransvectionStruct ι K)) :
    (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, det_mul, ih, mul_one]
    exact det_transvection_of_ne _ _ t.hij _

/-- `χ(G) = det(G)^b`. -/
lemma chi_eq (G : Matrix ι ι K) : chi p G = G.det ^ (p - 1) := by
  obtain ⟨L, L', D, hG⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec G
  rw [hG, det_mul, det_mul, det_list_prod, det_list_prod, one_mul, mul_one, det_diagonal]
  rw [chi_mul, chi_mul, chi_list_prod, chi_list_prod, one_mul, mul_one, chi_diagonal]

/-- **Lemma 2.5.** Over a field of characteristic `p`, the linear change of variables `z ↦ Gz` multiplies the
coefficient of `z_1^b ⋯ z_n^b` by `det(G)^b`: `[z^(b𝟙)] F(Gz) = det(G)^b [z^(b𝟙)] F(z)` for every polynomial `F`. -/
theorem coeff_top_linSubst (G : Matrix ι ι K) (F : MvPolynomial ι K) :
    (linSubst G F).coeff (topExpo ι p) = G.det ^ (p - 1) * F.coeff (topExpo ι p) := by
  rw [coeff_top_linSubst_eq_mul_chi, chi_eq, mul_comm]

end Top

/-- **Lemma 2.5** in the form of `TopCoefficientStatement`. -/
theorem topCoefficient (p : ℕ) : TopCoefficientStatement p := by
  intro hpr K _ _ n G F
  have : Fact p.Prime := ⟨hpr⟩
  exact coeff_top_linSubst (p := p) G F

end AlonTarsiFourP
