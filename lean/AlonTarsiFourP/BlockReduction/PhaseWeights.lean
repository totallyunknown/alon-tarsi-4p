/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.DoubleStar

/-!
# The weights of the phase functional (Lemma 4.7)

Give the phases `r_e` the weight `1` and the moments `z_(e,j)` the weight `j`. Then the scaled moments
`Y_i = [u^i] det(y_e E(r_e u) B̂_e(u))` are homogeneous of weight `i` in the phases and moments, and the sum over the
phases `r ∈ 𝔽_p^𝖴` keeps only the monomials in which every phase has a positive exponent divisible by `b = p - 1`.

* `sum_pow_ne_zero`: `∑_(t ∈ 𝔽_p) t^i ≠ 0` only if `i > 0` and `b ∣ i`.
* `mem_support_phaseSum`: the monomials of `∑_r P(r, z)` come from monomials of `P` in which every phase has a positive
  exponent divisible by `b`.
* `phaseFormal_isWeightedHomogeneous`: `[y^p] G(Y)` is homogeneous of weight `a w` for a form `G` of weight `w` and
  any weight function with phases of weight `a` and `z_(e,j)` of weight `a j` (`j ≥ 1`).
* `phase_weights` (**Lemma 4.7**): if `G` has weight `w`, every monomial `z^ν` of `ℱ_G` has weight `w - m b` with
  `m ≥ (d - 1)^2`, and it does not contain the variables `z_(e,0)` (which do not occur in `B̂_e`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p k : ℕ} [hp : Fact p.Prime]

/-- `∑_(t ∈ 𝔽_p) t^i` vanishes unless `i > 0` and `p - 1 ∣ i`. -/
lemma sum_pow_ne_zero {i : ℕ} (h : ∑ t : ZMod p, t ^ i ≠ 0) : 0 < i ∧ (p - 1) ∣ i := by
  classical
  have hsplit : ∑ t : ZMod p, t ^ i = (0 : ZMod p) ^ i + ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    refine Finset.sum_bij' (fun t ht => Units.mk0 t (Finset.ne_of_mem_erase ht)) (fun x _ => (x : ZMod p))
      ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _; exact Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_univ _⟩
    · intros; rfl
    · intros; simp
    · intros; rfl
  rw [hsplit, FiniteField.sum_pow_units, ZMod.card] at h
  by_cases hi : i = 0
  · subst hi
    simp at h
  · refine ⟨Nat.pos_of_ne_zero hi, ?_⟩
    by_contra hd
    rw [if_neg hd, zero_pow hi, add_zero] at h
    exact h rfl

/-- The `z`-part of an exponent vector of the coefficient ring. -/
noncomputable def zPart (μ : PVar p k →₀ ℕ) : Fin (k + 1) × Fin (k + 1) × Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => μ (Sum.inr x)

lemma evalPhases_monomial (r : Fin k × Fin k → ZMod p) (μ : PVar p k →₀ ℕ) (c : ZMod p) :
    evalPhases p k r (monomial μ c) = C (c * ∏ u, r u ^ μ (Sum.inl u)) * monomial (zPart μ) 1 := by
  rw [evalPhases, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_mul, C_1, one_mul, mul_assoc]
  rfl

/-- The monomials of `∑_r P(r, z)` come from monomials of `P` in which every phase has a positive exponent divisible
by `p - 1`. -/
lemma mem_support_phaseSum (P : CRing p k) {ν : Fin (k + 1) × Fin (k + 1) × Fin p →₀ ℕ}
    (hν : ν ∈ (∑ r : Fin k × Fin k → ZMod p, evalPhases p k r P).support) :
    ∃ μ ∈ P.support, zPart μ = ν ∧ ∀ u, 0 < μ (Sum.inl u) ∧ (p - 1) ∣ μ (Sum.inl u) := by
  classical
  by_contra hcon
  push Not at hcon
  apply Finsupp.mem_support_iff.mp hν
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum, evalPhases_monomial]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases hz : zPart μ = ν
  · simp only [hz, if_true]
    obtain ⟨u, hu⟩ := hcon μ hμ hz
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun u t => t ^ μ (Sum.inl u))]
    rw [Finset.prod_eq_zero (Finset.mem_univ u), mul_zero]
    by_contra h
    exact hu (sum_pow_ne_zero h).1 (sum_pow_ne_zero h).2
  · simp [hz]

section Homogeneity

variable (ω : PVar p k → ℕ) (a : ℕ)

/-- Series whose `n`-th coefficient is homogeneous of weight `a n`. -/
def SerHom (A : Polynomial (CRing p k)) : Prop := ∀ n, IsWeightedHomogeneous ω (A.coeff n) (a * n)

/-- Elements of the scalar ring all of whose coefficients are homogeneous of weight `d`. -/
def PhCoeffHom (d : ℕ) (F : YRing p k) : Prop := ∀ m, IsWeightedHomogeneous ω (F.coeff m) d

variable {ω a}

lemma SerHom.mul {A B : Polynomial (CRing p k)} (hA : SerHom ω a A) (hB : SerHom ω a B) : SerHom ω a (A * B) := by
  intro n
  rw [Polynomial.coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h := (hA x.1).mul (hB x.2)
  rwa [← mul_add, this] at h

lemma SerHom.one : SerHom ω a (1 : Polynomial (CRing p k)) := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs with h
  · subst h; simpa using isWeightedHomogeneous_one (ZMod p) ω
  · exact isWeightedHomogeneous_zero _ _ _

lemma SerHom.prod {ι : Type*} (s : Finset ι) (A : ι → Polynomial (CRing p k)) (h : ∀ i ∈ s, SerHom ω a (A i)) :
    SerHom ω a (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SerHom.one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma serHom_expSeries (hω1 : ∀ u, ω (Sum.inl u) = a) (e : Fin (k + 1) × Fin (k + 1)) :
    SerHom ω a (expSeries p (phaseVar p k e)) := by
  intro n
  rw [expSeries_coeff]
  split_ifs with hn
  · rw [MvPolynomial.algebraMap_eq]
    refine IsWeightedHomogeneous.C_mul ?_ _
    by_cases h : e.1 ≠ 0 ∧ e.2 ≠ 0
    · rw [phaseVar_of_mem h]
      have := (isWeightedHomogeneous_X (R := ZMod p) ω (Sum.inl (uIdx e h))).pow n
      rwa [hω1, smul_eq_mul, mul_comm] at this
    · rw [phaseVar_of_not_mem h]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simpa using isWeightedHomogeneous_one (ZMod p) ω
      · rw [zero_pow h0.ne']; exact isWeightedHomogeneous_zero _ _ _
  · exact isWeightedHomogeneous_zero _ _ _

lemma normSeries_coeff (e : Fin (k + 1) × Fin (k + 1)) (n : ℕ) :
    (normSeries p k e).coeff n = if n = 0 then 1 else if h : n < p then
      C (((n ! : ℕ) : ZMod p)⁻¹) * X (Sum.inr (e.1, e.2, ⟨n, h⟩)) else 0 := by
  classical
  rw [normSeries, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_zero, add_zero]
    intro j _
    split_ifs with hj
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
  · rw [if_neg h0, if_neg h0, zero_add]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · rw [if_neg h0, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro j _ hj
        split_ifs
        · simp
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h'; exact hj (Fin.ext h'.symm)
      · simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · simp
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro h'; exact hn (h' ▸ j.isLt)

lemma serHom_normSeries (hω2 : ∀ (x : Fin (k + 1) × Fin (k + 1)) (j : Fin p), (j : ℕ) ≠ 0 →
    ω (Sum.inr (x.1, x.2, j)) = a * j) (e : Fin (k + 1) × Fin (k + 1)) : SerHom ω a (normSeries p k e) := by
  intro n
  rw [normSeries_coeff]
  split_ifs with h0 hn
  · subst h0; simpa using isWeightedHomogeneous_one (ZMod p) ω
  · refine IsWeightedHomogeneous.C_mul ?_ _
    have := isWeightedHomogeneous_X (R := ZMod p) ω (Sum.inr (e.1, e.2, ⟨n, hn⟩))
    rwa [hω2 e ⟨n, hn⟩ h0] at this
  · exact isWeightedHomogeneous_zero _ _ _

lemma serHom_sigSeries (hω1 : ∀ u, ω (Sum.inl u) = a)
    (hω2 : ∀ (x : Fin (k + 1) × Fin (k + 1)) (j : Fin p), (j : ℕ) ≠ 0 → ω (Sum.inr (x.1, x.2, j)) = a * j)
    (σ : Equiv.Perm (Fin (k + 1))) : SerHom ω a (sigSeries p k σ) :=
  SerHom.prod _ _ fun i _ => (serHom_expSeries hω1 _).mul (serHom_normSeries hω2 _)

lemma PhCoeffHom.mul {d₁ d₂ : ℕ} {F G : YRing p k} (hF : PhCoeffHom ω d₁ F) (hG : PhCoeffHom ω d₂ G) :
    PhCoeffHom ω (d₁ + d₂) (F * G) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun x _ => (hF x.1).mul (hG x.2)

lemma PhCoeffHom.add {d : ℕ} {F G : YRing p k} (hF : PhCoeffHom ω d F) (hG : PhCoeffHom ω d G) :
    PhCoeffHom ω d (F + G) := fun m => by rw [AddMonoidAlgebra.coeff_add]; exact (hF m).add (hG m)

lemma PhCoeffHom.sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → YRing p k) (h : ∀ i ∈ s, PhCoeffHom ω d (F i)) :
    PhCoeffHom ω d (∑ i ∈ s, F i) := fun m => by
  rw [MvPolynomial.coeff_sum]; exact IsWeightedHomogeneous.sum _ _ _ fun i hi => h i hi m

lemma coeffHom_monomial {d : ℕ} (s : Fin (k + 1) × Fin (k + 1) →₀ ℕ) {c : CRing p k}
    (hc : IsWeightedHomogeneous ω c d) : PhCoeffHom ω d (monomial s c) := by
  classical
  intro m
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact isWeightedHomogeneous_zero _ _ _

lemma coeffHom_one : PhCoeffHom ω 0 (1 : YRing p k) := by
  classical
  intro m
  rw [MvPolynomial.coeff_one]
  split_ifs
  · exact isWeightedHomogeneous_one (ZMod p) ω
  · exact isWeightedHomogeneous_zero _ _ _

lemma PhCoeffHom.pow {d : ℕ} {F : YRing p k} (hF : PhCoeffHom ω d F) (n : ℕ) : PhCoeffHom ω (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using coeffHom_one
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hF

lemma coeffHom_detSeries (hω1 : ∀ u, ω (Sum.inl u) = a)
    (hω2 : ∀ (x : Fin (k + 1) × Fin (k + 1)) (j : Fin p), (j : ℕ) ≠ 0 → ω (Sum.inr (x.1, x.2, j)) = a * j)
    (n : ℕ) : PhCoeffHom ω (a * n) ((detSeries p k).coeff n) := by
  rw [detSeries_coeff_monomial]
  refine PhCoeffHom.sum _ _ fun σ _ => coeffHom_monomial _ ?_
  have h := (serHom_sigSeries hω1 hω2 σ n).C_mul (((Equiv.Perm.sign σ : ℤ) : ZMod p))
  rw [← map_intCast (C : ZMod p →+* CRing p k)]
  exact h

/-- `G(Y)` is homogeneous of weight `a w` for a form `G` of weight `w` in the moment variables. -/
lemma coeffHom_momentEval (hω1 : ∀ u, ω (Sum.inl u) = a)
    (hω2 : ∀ (x : Fin (k + 1) × Fin (k + 1)) (j : Fin p), (j : ℕ) ≠ 0 → ω (Sum.inr (x.1, x.2, j)) = a * j)
    {G : MvPolynomial (Fin p) (ZMod p)} {w : ℕ} (hG : ∀ α ∈ G.support, weight α = w) :
    PhCoeffHom ω (a * w) (momentEval p k G) := by
  classical
  rw [momentEval, G.as_sum, map_sum]
  refine PhCoeffHom.sum _ _ fun α hα => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_apply]
  have hprod : PhCoeffHom ω (a * ∑ i : Fin p, (i : ℕ) * α i)
      (∏ i : Fin p, ((detSeries p k).coeff (i : ℕ)) ^ α i) := by
    rw [Finset.mul_sum]
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simpa using coeffHom_one
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have := (coeffHom_detSeries hω1 hω2 (x : ℕ)).pow (α x)
      rw [mul_assoc] at this
      exact this.mul ih
  rw [← hG α hα, weight]
  have hC : PhCoeffHom ω 0 (C (algebraMap (ZMod p) (CRing p k) (G.coeff α)) : YRing p k) := by
    intro m
    rw [coeff_C]
    split_ifs
    · rw [MvPolynomial.algebraMap_eq]; exact isWeightedHomogeneous_C _ _
    · exact isWeightedHomogeneous_zero _ _ _
  simpa using hC.mul hprod

end Homogeneity

lemma weight_split (ω : PVar p k → ℕ) (μ : PVar p k →₀ ℕ) :
    Finsupp.weight ω μ = ∑ u, μ (Sum.inl u) * ω (Sum.inl u) + ∑ x, μ (Sum.inr x) * ω (Sum.inr x) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [smul_eq_mul]

/-- **Lemma 4.7.** If `G` has weight `w`, every monomial `z^ν` of `ℱ_G` has weight `w - m b` for some
`m ≥ (d - 1)^2 = k^2`; moreover no variable `z_(e,0)` occurs. -/
theorem phase_weights {G : MvPolynomial (Fin p) (ZMod p)} {w : ℕ} (hG : ∀ α ∈ G.support, weight α = w)
    {ν : Fin (k + 1) × Fin (k + 1) × Fin p →₀ ℕ} (hν : ν ∈ (phaseF p k G).support) :
    ∃ m, k ^ 2 ≤ m ∧ (∑ x, ν x * (x.2.2 : ℕ)) + m * (p - 1) = w ∧ ∀ x, (x.2.2 : ℕ) = 0 → ν x = 0 := by
  classical
  obtain ⟨μ, hμ, hzν, hph⟩ := mem_support_phaseSum _ hν
  have hcoeff : (phaseFormal p k G).coeff μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
  -- the standard weight
  let ω : PVar p k → ℕ := Sum.elim (fun _ => 1) (fun x => (x.2.2 : ℕ))
  have h1 := coeffHom_momentEval (ω := ω) (a := 1) (fun _ => rfl) (fun x j _ => by simp [ω]) hG (yTopExp p k)
    hcoeff
  -- the weight that counts the variables `z_(e,0)`
  let ω₀ : PVar p k → ℕ := Sum.elim (fun _ => 0) (fun x => if (x.2.2 : ℕ) = 0 then 1 else 0)
  have h0 := coeffHom_momentEval (ω := ω₀) (a := 0) (fun _ => rfl) (fun x j hj => by
    show (if ((j : ℕ) = 0) then 1 else 0) = 0 * (j : ℕ)
    rw [if_neg hj, zero_mul]) hG
    (yTopExp p k) hcoeff
  rw [weight_split] at h1 h0
  have hzν' : ∀ x, μ (Sum.inr x) = ν x := fun x => by rw [← hzν]; rfl
  choose t ht using fun u => (hph u).2
  refine ⟨∑ u, t u, ?_, ?_, ?_⟩
  · have : ∀ u, 1 ≤ t u := by
      intro u
      have := (hph u).1
      rw [ht u] at this
      exact Nat.pos_of_mul_pos_left this
    calc k ^ 2 = ∑ _u : Fin k × Fin k, 1 := by simp [sq]
      _ ≤ ∑ u, t u := Finset.sum_le_sum fun u _ => this u
  · simp only [ω, Sum.elim_inl, Sum.elim_inr, mul_one, one_mul] at h1
    rw [← h1]
    simp_rw [hzν', ht]
    rw [Finset.sum_mul]
    simp only [mul_comm (p - 1)]
    ring
  · intro x hx
    simp only [ω₀, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
      zero_mul] at h0
    have := (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ _)
    rw [if_pos hx, hzν'] at this
    exact this

end AlonTarsiFourP
