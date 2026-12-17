/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.BinaryRepresentatives

/-!
# The double star and the phases (Section 4.4)

* `DoubleStarStatement p k`: the statement of **Theorem 4.6** for `d = k + 1`: `p^(e_d)` divides `D_(dp)`, and
  `D_(dp)/p^(e_d) ≡ -∑_((a_e) ∈ 𝓑^(d^2)) (∏_e w(a_e)) ℱ_H((B_(a_e)))` modulo `p`, for every set of representatives
  `𝓑` of the nonconstant binary seeds modulo translation, with `e_d = binom(d+1, 2) + 2d - 1`. The cyclic form enters
  through its reduced representative `Hmom p (dp)` in the moments (`H^M` of the paper); by Lemma 4.5 this is the
  same as the paper's `H^S`.
* `phaseF_add`, `phaseF_C_mul`, `phaseF_zero`: `G ↦ ℱ_G` is linear.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

/-- The exponent `e_d = binom(d+1, 2) + 2d - 1` of Section 4. -/
def eExp (d : ℕ) : ℕ := (d + 1).choose 2 + 2 * d - 1

/-- The statement of **Theorem 4.6** for `d = k + 1`: `p^(e_d) ∣ D_(dp)` and
`D_(dp)/p^(e_d) ≡ -∑_((a_e) ∈ 𝓑^(d^2)) (∏_e w(a_e)) ℱ_H((B_(a_e)))` modulo `p`. -/
def DoubleStarStatement (p k : ℕ) [Fact p.Prime] : Prop :=
  (p : ℤ) ^ eExp (k + 1) ∣ D ((k + 1) * p) ∧
    ∀ 𝓑 : Finset (Finset (Fin p)), IsBinReps p 𝓑 →
      ((D ((k + 1) * p) / (p : ℤ) ^ eExp (k + 1) : ℤ) : ZMod p) =
        -∑ a ∈ Fintype.piFinset (fun _ : Fin (k + 1) × Fin (k + 1) => 𝓑),
          (∏ e, binWeight p (a e)) * phaseFAt p k (Hmom p ((k + 1) * p)) a

section Linear

variable (p k : ℕ)

lemma momentEval_add (G G' : MvPolynomial (Fin p) (ZMod p)) :
    momentEval p k (G + G') = momentEval p k G + momentEval p k G' := by
  simp [momentEval]

lemma momentEval_C_mul (c : ZMod p) (G : MvPolynomial (Fin p) (ZMod p)) :
    momentEval p k (C c * G) = C (C c) * momentEval p k G := by
  simp only [momentEval, map_mul, aeval_C]
  rfl

lemma phaseFormal_add (G G' : MvPolynomial (Fin p) (ZMod p)) :
    phaseFormal p k (G + G') = phaseFormal p k G + phaseFormal p k G' := by
  simp [phaseFormal, momentEval_add]

lemma phaseFormal_C_mul (c : ZMod p) (G : MvPolynomial (Fin p) (ZMod p)) :
    phaseFormal p k (C c * G) = C c * phaseFormal p k G := by
  simp [phaseFormal, momentEval_C_mul, coeff_C_mul]

variable [Fact p.Prime]

lemma phaseF_add (G G' : MvPolynomial (Fin p) (ZMod p)) :
    phaseF p k (G + G') = phaseF p k G + phaseF p k G' := by
  simp [phaseF, phaseFormal_add, Finset.sum_add_distrib]

lemma phaseF_C_mul (c : ZMod p) (G : MvPolynomial (Fin p) (ZMod p)) :
    phaseF p k (C c * G) = C c * phaseF p k G := by
  simp [phaseF, phaseFormal_C_mul, Finset.mul_sum, evalPhases]

lemma phaseF_zero : phaseF p k 0 = 0 := by
  simpa using phaseF_C_mul p k 0 0

end Linear

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv

section Structure

variable (p k : ℕ)

/-- The product of the entry series along a permutation, without the scalars. -/
noncomputable def sigSeries (σ : Perm (Fin (k + 1))) : Polynomial (CRing p k) :=
  ∏ i, expSeries p (phaseVar p k (σ i, i)) * normSeries p k (σ i, i)

/-- The monomial `y_σ = ∏_i y_(σ i, i)`. -/
noncomputable def ySig (σ : Perm (Fin (k + 1))) : YRing p k := ∏ i, X (σ i, i)

lemma detSeries_eq : detSeries p k = ∑ σ : Perm (Fin (k + 1)),
    Polynomial.C (((Perm.sign σ : ℤ) : YRing p k) * ySig p k σ) * (sigSeries p k σ).map C := by
  rw [detSeries, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, entrySeries, Finset.prod_mul_distrib, ← Polynomial.map_prod, sigSeries, ySig,
    ← map_prod, Polynomial.C_mul, map_intCast]
  ring

lemma detSeries_coeff (n : ℕ) : (detSeries p k).coeff n = ∑ σ : Perm (Fin (k + 1)),
    ((Perm.sign σ : ℤ) : YRing p k) * ySig p k σ * C ((sigSeries p k σ).coeff n) := by
  rw [detSeries_eq, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]

end Structure

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv
open scoped Nat

section Series

variable {p : ℕ} [hp : Fact p.Prime]

lemma expSeries_coeff {R : Type*} [CommRing R] [Algebra (ZMod p) R] (c : R) (n : ℕ) :
    (expSeries p c).coeff n = if n < p then algebraMap (ZMod p) R ((n ! : ZMod p)⁻¹) * c ^ n else 0 := by
  rw [expSeries, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ j.isLt)

lemma map_expSeries {R R' : Type*} [CommRing R] [Algebra (ZMod p) R] [CommRing R'] [Algebra (ZMod p) R']
    (f : R →ₐ[ZMod p] R') (c : R) : (expSeries p c).map (f : R →+* R') = expSeries p (f c) := by
  simp [expSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]

/-- Coefficients below `p` of a product only see the coefficients below `p` of the factors. -/
lemma coeff_mul_of_agree {R : Type*} [CommRing R] {A A' : Polynomial R} (h : ∀ n < p, A.coeff n = A'.coeff n)
    (B : Polynomial R) {n : ℕ} (hn : n < p) : (A * B).coeff n = (A' * B).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega)]

/-- `E(a u) E(b u) ≡ E((a + b) u)` modulo `u^p`. -/
lemma expSeries_mul_coeff {R : Type*} [CommRing R] [Algebra (ZMod p) R] (a b : R) {n : ℕ} (hn : n < p) :
    (expSeries p a * expSeries p b).coeff n = (expSeries p (a + b)).coeff n := by
  rw [Polynomial.coeff_mul, expSeries_coeff, if_pos hn, add_pow]
  have hfact : ∀ m < p, (m ! : ZMod p) ≠ 0 := by
    intro m hm
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [expSeries_coeff, expSeries_coeff, if_pos (by omega), if_pos (by omega)]
  have hc : ((n.choose i : ℕ) : ZMod p) * (n ! : ZMod p)⁻¹ = (i ! : ZMod p)⁻¹ * ((n - i)! : ZMod p)⁻¹ := by
    have h1 := hfact n hn
    have h2 := hfact i (by omega)
    have h3 := hfact (n - i) (by omega)
    have := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
    have e : ((n.choose i : ℕ) : ZMod p) * (i ! : ZMod p) * ((n - i)! : ZMod p) = (n ! : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, this]
    field_simp
    rw [← e]
  calc algebraMap (ZMod p) R (i ! : ZMod p)⁻¹ * a ^ i * (algebraMap (ZMod p) R ((n - i)! : ZMod p)⁻¹ * b ^ (n - i))
      = algebraMap (ZMod p) R ((i ! : ZMod p)⁻¹ * ((n - i)! : ZMod p)⁻¹) * (a ^ i * b ^ (n - i)) := by
        rw [map_mul]; ring
    _ = algebraMap (ZMod p) R (((n.choose i : ℕ) : ZMod p) * (n ! : ZMod p)⁻¹) * (a ^ i * b ^ (n - i)) := by
        rw [hc]
    _ = algebraMap (ZMod p) R (n ! : ZMod p)⁻¹ * (a ^ i * b ^ (n - i) * (n.choose i : R)) := by
        rw [map_mul, map_natCast]; ring

end Series

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv

section PhaseSums

variable {p k : ℕ} [hp : Fact p.Prime]

/-- The substitution `r_u ↦ 0`. -/
noncomputable def killPhase (u : Fin k × Fin k) : CRing p k →ₐ[ZMod p] CRing p k :=
  aeval fun v => if v = Sum.inl u then 0 else X v

/-- The substitution `r_(u₁) ↦ r_(u₁) - r_(u₂)`. -/
noncomputable def shiftPhase (u₁ u₂ : Fin k × Fin k) : CRing p k →ₐ[ZMod p] CRing p k :=
  aeval fun v => if v = Sum.inl u₁ then X (Sum.inl u₁) - X (Sum.inl u₂) else X v

lemma evalPhases_killPhase (r : Fin k × Fin k → ZMod p) (u : Fin k × Fin k) (P : CRing p k) :
    evalPhases p k r (killPhase u P) = evalPhases p k (Function.update r u 0) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rcases v with v | v
  · by_cases hv : v = u
    · subst hv; simp [killPhase, evalPhases]
    · simp [killPhase, evalPhases, hv, Function.update_of_ne hv]
  · simp [killPhase, evalPhases]

lemma evalPhases_shiftPhase (r : Fin k × Fin k → ZMod p) {u₁ u₂ : Fin k × Fin k} (hne : u₁ ≠ u₂)
    (P : CRing p k) :
    evalPhases p k r (shiftPhase u₁ u₂ P) = evalPhases p k (Function.update r u₁ (r u₁ - r u₂)) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rcases v with v | v
  · by_cases hv : v = u₁
    · subst hv; simp [shiftPhase, evalPhases, Function.update_of_ne (Ne.symm hne)]
    · simp [shiftPhase, evalPhases, hv, Function.update_of_ne hv]
  · simp [shiftPhase, evalPhases]

/-- The phase sum is invariant under the substitution `r_(u₁) ↦ r_(u₁) - r_(u₂)`. -/
lemma sum_evalPhases_shift {u₁ u₂ : Fin k × Fin k} (hne : u₁ ≠ u₂) (P : CRing p k) :
    ∑ r : Fin k × Fin k → ZMod p, evalPhases p k r (shiftPhase u₁ u₂ P) =
      ∑ r : Fin k × Fin k → ZMod p, evalPhases p k r P := by
  simp_rw [evalPhases_shiftPhase _ hne]
  let e : (Fin k × Fin k → ZMod p) ≃ (Fin k × Fin k → ZMod p) :=
    { toFun := fun r => Function.update r u₁ (r u₁ - r u₂)
      invFun := fun r => Function.update r u₁ (r u₁ + r u₂)
      left_inv := fun r => by
        ext v; by_cases hv : v = u₁
        · subst hv; simp [Function.update_of_ne (Ne.symm hne)]
        · simp [Function.update_of_ne hv]
      right_inv := fun r => by
        ext v; by_cases hv : v = u₁
        · subst hv; simp [Function.update_of_ne (Ne.symm hne)]
        · simp [Function.update_of_ne hv] }
  exact Equiv.sum_comp e (fun r => evalPhases p k r P)

/-- A polynomial free of the phase `r_u` has phase sum zero. -/
lemma sum_evalPhases_eq_zero_of_kill (u : Fin k × Fin k) (P : CRing p k) (h : killPhase u P = P) :
    ∑ r : Fin k × Fin k → ZMod p, evalPhases p k r P = 0 := by
  have hF : ∀ r, evalPhases p k r P = evalPhases p k (Function.update r u 0) P := by
    intro r; rw [← evalPhases_killPhase, h]
  let e := Equiv.piSplitAt u (fun _ : Fin k × Fin k => ZMod p)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinv : ∀ (c : ZMod p) (rest : {j // j ≠ u} → ZMod p),
      evalPhases p k (e.symm (c, rest)) P = evalPhases p k (e.symm (0, rest)) P := by
    intro c rest
    rw [hF, hF (e.symm (0, rest))]
    have : Function.update (e.symm (c, rest)) u 0 = Function.update (e.symm (0, rest)) u 0 := by
      funext j
      by_cases hj : j = u
      · subst hj; simp
      · simp [e, Equiv.piSplitAt, Function.update_of_ne hj, hj]
    rw [this]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

end PhaseSums

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv

section Representatives

variable {p k : ℕ} [hp : Fact p.Prime]

/-- The index in `Fin k × Fin k` of a position of `𝖴`. -/
def uIdx (e : Fin (k + 1) × Fin (k + 1)) (h : e.1 ≠ 0 ∧ e.2 ≠ 0) : Fin k × Fin k :=
  (e.1.pred h.1, e.2.pred h.2)

lemma phaseVar_of_mem {e : Fin (k + 1) × Fin (k + 1)} (h : e.1 ≠ 0 ∧ e.2 ≠ 0) :
    phaseVar p k e = X (Sum.inl (uIdx e h)) := by
  rw [phaseVar, dif_pos h]; rfl

lemma phaseVar_of_not_mem {e : Fin (k + 1) × Fin (k + 1)} (h : ¬ (e.1 ≠ 0 ∧ e.2 ≠ 0)) :
    phaseVar p k e = 0 := by
  rw [phaseVar, dif_neg h]

lemma uIdx_inj {e e' : Fin (k + 1) × Fin (k + 1)} (h : e.1 ≠ 0 ∧ e.2 ≠ 0) (h' : e'.1 ≠ 0 ∧ e'.2 ≠ 0)
    (he : uIdx e h = uIdx e' h') : e = e' := by
  simp only [uIdx, Prod.mk.injEq] at he
  exact Prod.ext (Fin.pred_inj.mp he.1) (Fin.pred_inj.mp he.2)

/-- An algebra map that fixes the moment variables fixes the normalised seed series. -/
lemma map_normSeries (f : CRing p k →ₐ[ZMod p] CRing p k) (hf : ∀ x, f (X (Sum.inr x)) = X (Sum.inr x))
    (e : Fin (k + 1) × Fin (k + 1)) : (normSeries p k e).map (f : CRing p k →+* CRing p k) = normSeries p k e := by
  simp only [normSeries, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · simp [Polynomial.map_mul, Polynomial.map_pow, hf]

/-- An algebra map that fixes the moment variables and the phases of a set of columns fixes the product of the entry
series over these columns. -/
lemma map_prod_entries (f : CRing p k →ₐ[ZMod p] CRing p k) (hf : ∀ x, f (X (Sum.inr x)) = X (Sum.inr x))
    (σ : Perm (Fin (k + 1))) (S : Finset (Fin (k + 1)))
    (hS : ∀ i ∈ S, f (phaseVar p k (σ i, i)) = phaseVar p k (σ i, i)) :
    (∏ i ∈ S, expSeries p (phaseVar p k (σ i, i)) * normSeries p k (σ i, i)).map (f : CRing p k →+* CRing p k) =
      ∏ i ∈ S, expSeries p (phaseVar p k (σ i, i)) * normSeries p k (σ i, i) := by
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Polynomial.map_mul, map_expSeries, hS i hi, map_normSeries f hf]

lemma killPhase_X_inr (u : Fin k × Fin k) (x : Fin (k + 1) × Fin (k + 1) × Fin p) :
    killPhase (p := p) u (X (Sum.inr x)) = X (Sum.inr x) := by
  simp [killPhase]

lemma shiftPhase_X_inr (u₁ u₂ : Fin k × Fin k) (x : Fin (k + 1) × Fin (k + 1) × Fin p) :
    shiftPhase (p := p) u₁ u₂ (X (Sum.inr x)) = X (Sum.inr x) := by
  simp [shiftPhase]

lemma killPhase_phaseVar (u : Fin k × Fin k) (e : Fin (k + 1) × Fin (k + 1))
    (he : ∀ h : e.1 ≠ 0 ∧ e.2 ≠ 0, uIdx e h ≠ u) : killPhase (p := p) u (phaseVar p k e) = phaseVar p k e := by
  by_cases h : e.1 ≠ 0 ∧ e.2 ≠ 0
  · rw [phaseVar_of_mem h]
    simp [killPhase, he h]
  · rw [phaseVar_of_not_mem h, map_zero]

lemma shiftPhase_phaseVar (u₁ u₂ : Fin k × Fin k) (e : Fin (k + 1) × Fin (k + 1))
    (he : ∀ h : e.1 ≠ 0 ∧ e.2 ≠ 0, uIdx e h ≠ u₁) :
    shiftPhase (p := p) u₁ u₂ (phaseVar p k e) = phaseVar p k e := by
  by_cases h : e.1 ≠ 0 ∧ e.2 ≠ 0
  · rw [phaseVar_of_mem h]
    simp [shiftPhase, he h]
  · rw [phaseVar_of_not_mem h, map_zero]

end Representatives

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv

section Lemma45

variable {p k : ℕ} [hp : Fact p.Prime]

/-- A permutation of `Fin (k + 1)`, `k ≥ 3`, has two columns `i₁ ≠ i₂` with positions `(σ i, i)` in `𝖴`. -/
lemma exists_two_U (hk : 3 ≤ k) (σ : Perm (Fin (k + 1))) :
    ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧ (σ i₁ ≠ 0 ∧ i₁ ≠ 0) ∧ (σ i₂ ≠ 0 ∧ i₂ ≠ 0) := by
  classical
  set S := (univ.erase (0 : Fin (k + 1))).erase (σ⁻¹ 0)
  have hS : ∀ i ∈ S, σ i ≠ 0 ∧ i ≠ 0 := by
    intro i hi
    simp only [S, Finset.mem_erase] at hi
    refine ⟨fun h => hi.1 ?_, hi.2.1⟩
    rw [← h]; exact (σ.symm_apply_apply i).symm
  have hcard : 1 < S.card := by
    show 1 < ((univ.erase (0 : Fin (k + 1))).erase (σ⁻¹ 0)).card
    have h1 := Finset.pred_card_le_card_erase (s := univ.erase (0 : Fin (k + 1))) (a := σ⁻¹ 0)
    have h2 : (univ.erase (0 : Fin (k + 1))).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact ⟨a, b, hab, hS a ha, hS b hb⟩

/-- Setting the scalars of a set `K` of positions to zero kills the monomials that meet `K`. -/
lemma killY_monomial (K : Finset (Fin (k + 1) × Fin (k + 1))) (n : Fin (k + 1) × Fin (k + 1) →₀ ℕ)
    (a : CRing p k) :
    aeval (R := CRing p k) (fun e => if e ∈ K then (0 : YRing p k) else X e) (monomial n a) =
      if ∀ e ∈ K, n e = 0 then monomial n a else 0 := by
  classical
  rw [aeval_monomial]
  split_ifs with hn
  · rw [Finsupp.prod]
    rw [Finset.prod_congr rfl (g := fun e => (X e : YRing p k) ^ n e)]
    · rw [monomial_eq, Finsupp.prod]; rfl
    · intro e he
      rw [if_neg]
      intro heK
      exact (Finsupp.mem_support_iff.mp he) (hn e heK)
  · push Not at hn
    obtain ⟨e, heK, hne⟩ := hn
    rw [Finsupp.prod, Finset.prod_eq_zero (i := e) (Finsupp.mem_support_iff.mpr hne)]
    · simp
    · rw [if_pos heK, zero_pow hne]

/-- Setting the scalars of a set `K` of positions to zero does not change the coefficients at monomials that avoid
`K`. -/
lemma coeff_killY (K : Finset (Fin (k + 1) × Fin (k + 1))) (F : YRing p k)
    (m : Fin (k + 1) × Fin (k + 1) →₀ ℕ) (hm : ∀ e ∈ K, m e = 0) :
    (aeval (R := CRing p k) (fun e => if e ∈ K then (0 : YRing p k) else X e) F).coeff m = F.coeff m := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [killY_monomial]
  rw [Finset.sum_eq_single m]
  · rw [if_pos hm, coeff_monomial, if_pos rfl]
  · intro n _ hn
    split_ifs
    · rw [coeff_monomial, if_neg hn]
    · rfl
  · intro hm'
    rw [Finsupp.notMem_support_iff.mp hm']
    simp

end Lemma45

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial Equiv

section Lemma45Main

variable {p k : ℕ} [hp : Fact p.Prime]

/-- The coefficient of `u^j` of the product of the entry series along `σ`, after `r_(u₁) ↦ r_(u₁) - r_(u₂)`
for two positions of `σ`, does not involve `r_(u₂)` (since `E((a - b)u) E(b u) ≡ E(a u)` modulo `u^p`). -/
lemma kill_shift_sigSeries_coeff (σ : Perm (Fin (k + 1))) {i₁ i₂ : Fin (k + 1)} (hi : i₁ ≠ i₂)
    (h₁ : σ i₁ ≠ 0 ∧ i₁ ≠ 0) (h₂ : σ i₂ ≠ 0 ∧ i₂ ≠ 0) {j : ℕ} (hj : j < p) :
    killPhase (uIdx (σ i₂, i₂) h₂) (shiftPhase (uIdx (σ i₁, i₁) h₁) (uIdx (σ i₂, i₂) h₂)
        ((sigSeries p k σ).coeff j)) =
      shiftPhase (uIdx (σ i₁, i₁) h₁) (uIdx (σ i₂, i₂) h₂) ((sigSeries p k σ).coeff j) := by
  classical
  set u₁ := uIdx (σ i₁, i₁) h₁
  set u₂ := uIdx (σ i₂, i₂) h₂
  have hu : u₁ ≠ u₂ := fun h => hi (congr_arg Prod.snd (uIdx_inj h₁ h₂ h))
  have hidx : ∀ i, ∀ h : (σ i, i).1 ≠ 0 ∧ (σ i, i).2 ≠ 0, uIdx (σ i, i) h = uIdx (σ i₁, i₁) h₁ → i = i₁ :=
    fun i h he => congr_arg Prod.snd (uIdx_inj h h₁ he)
  have hidx₂ : ∀ i, ∀ h : (σ i, i).1 ≠ 0 ∧ (σ i, i).2 ≠ 0, uIdx (σ i, i) h = uIdx (σ i₂, i₂) h₂ → i = i₂ :=
    fun i h he => congr_arg Prod.snd (uIdx_inj h h₂ he)
  set R := (univ.erase i₁).erase i₂
  set Rest := ∏ i ∈ R, expSeries p (phaseVar p k (σ i, i)) * normSeries p k (σ i, i)
  have hsplit : sigSeries p k σ = (expSeries p (phaseVar p k (σ i₁, i₁)) * normSeries p k (σ i₁, i₁)) *
      ((expSeries p (phaseVar p k (σ i₂, i₂)) * normSeries p k (σ i₂, i₂)) * Rest) := by
    rw [sigSeries, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₂⟩)]
  have hRshift : Rest.map (shiftPhase (p := p) u₁ u₂ : CRing p k →+* CRing p k) = Rest :=
    map_prod_entries _ (shiftPhase_X_inr u₁ u₂) σ R fun i hiR =>
      shiftPhase_phaseVar u₁ u₂ _ fun h he => by
        have := hidx i h he
        simp [R, this] at hiR
  have hRkill : Rest.map (killPhase (p := p) u₂ : CRing p k →+* CRing p k) = Rest :=
    map_prod_entries _ (killPhase_X_inr u₂) σ R fun i hiR =>
      killPhase_phaseVar u₂ _ fun h he => by
        have := hidx₂ i h he
        simp [R, this] at hiR
  rw [phaseVar_of_mem (e := (σ i₁, i₁)) h₁, phaseVar_of_mem (e := (σ i₂, i₂)) h₂] at hsplit
  set B₁ := normSeries p k (σ i₁, i₁)
  set B₂ := normSeries p k (σ i₂, i₂)
  have hB₁s : B₁.map (shiftPhase (p := p) u₁ u₂ : CRing p k →+* CRing p k) = B₁ :=
    map_normSeries _ (shiftPhase_X_inr u₁ u₂) _
  have hB₂s : B₂.map (shiftPhase (p := p) u₁ u₂ : CRing p k →+* CRing p k) = B₂ :=
    map_normSeries _ (shiftPhase_X_inr u₁ u₂) _
  have hB₁k : B₁.map (killPhase (p := p) u₂ : CRing p k →+* CRing p k) = B₁ :=
    map_normSeries _ (killPhase_X_inr u₂) _
  have hB₂k : B₂.map (killPhase (p := p) u₂ : CRing p k →+* CRing p k) = B₂ :=
    map_normSeries _ (killPhase_X_inr u₂) _
  have hshift : (shiftPhase (p := p) u₁ u₂) ((sigSeries p k σ).coeff j) =
      (expSeries p (X (Sum.inl u₁) : CRing p k) * (B₁ * B₂ * Rest)).coeff j := by
    rw [show shiftPhase (p := p) u₁ u₂ ((sigSeries p k σ).coeff j) =
      ((sigSeries p k σ).map (shiftPhase (p := p) u₁ u₂ : CRing p k →+* CRing p k)).coeff j from
        (Polynomial.coeff_map _ _).symm, hsplit]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_expSeries,
      map_expSeries, hRshift, hB₁s, hB₂s]
    have e1 : shiftPhase (p := p) u₁ u₂ (X (Sum.inl u₁)) = X (Sum.inl u₁) - X (Sum.inl u₂) := by
      simp [shiftPhase]
    have e2 : shiftPhase (p := p) u₁ u₂ (X (Sum.inl u₂)) = X (Sum.inl u₂) := by
      simp [shiftPhase, Ne.symm hu]
    rw [e1, e2]
    have : expSeries p (X (Sum.inl u₁) - X (Sum.inl u₂) : CRing p k) * B₁ *
        (expSeries p (X (Sum.inl u₂)) * B₂ * Rest) =
        (expSeries p (X (Sum.inl u₁) - X (Sum.inl u₂) : CRing p k) * expSeries p (X (Sum.inl u₂))) *
          (B₁ * B₂ * Rest) := by ring
    rw [this]
    refine coeff_mul_of_agree (fun n hn => ?_) _ hj
    rw [expSeries_mul_coeff _ _ hn, sub_add_cancel]
  rw [hshift]
  rw [show killPhase (p := p) u₂ ((expSeries p (X (Sum.inl u₁) : CRing p k) * (B₁ * B₂ * Rest)).coeff j) =
      ((expSeries p (X (Sum.inl u₁) : CRing p k) * (B₁ * B₂ * Rest)).map
        (killPhase (p := p) u₂ : CRing p k →+* CRing p k)).coeff j from (Polynomial.coeff_map _ _).symm]
  have hk1 : killPhase (p := p) u₂ (X (Sum.inl u₁)) = X (Sum.inl u₁) := by simp [killPhase, hu]
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_expSeries, hk1, hRkill, hB₁k, hB₂k]

/-- The exponent vector of `y_σ`. -/
noncomputable def sExp (σ : Perm (Fin (k + 1))) : Fin (k + 1) × Fin (k + 1) →₀ ℕ := ∑ i, Finsupp.single (σ i, i) 1

lemma sExp_apply (σ : Perm (Fin (k + 1))) (e : Fin (k + 1) × Fin (k + 1)) :
    sExp σ e = if σ e.2 = e.1 then 1 else 0 := by
  classical
  simp only [sExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single e.2]
  · simp [Prod.ext_iff]
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (congr_arg Prod.snd h)
  · simp

/-- The scaled moments of the determinant series as sums of monomials in the scalars. -/
lemma detSeries_coeff_monomial (n : ℕ) : (detSeries p k).coeff n = ∑ σ : Perm (Fin (k + 1)),
    monomial (sExp σ) (((Perm.sign σ : ℤ) : CRing p k) * (sigSeries p k σ).coeff n) := by
  rw [detSeries_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hy : (ySig p k σ : YRing p k) = monomial (sExp σ) 1 := by
    rw [ySig, sExp, monomial_sum_one]; rfl
  rw [hy, ← map_intCast (C : CRing p k →+* YRing p k), C_mul_monomial, mul_comm, C_mul_monomial]
  congr 1
  ring

/-- If a coefficient substitution fixes the values `Z i`, it fixes every coefficient of `G(Z)`. -/
lemma coeff_aeval_fixed (f : CRing p k →ₐ[ZMod p] CRing p k) (Z : Fin p → YRing p k)
    (hZ : ∀ i, MvPolynomial.map (f : CRing p k →+* CRing p k) (Z i) = Z i) (G : MvPolynomial (Fin p) (ZMod p))
    (m : Fin (k + 1) × Fin (k + 1) →₀ ℕ) : f ((aeval Z G).coeff m) = (aeval Z G).coeff m := by
  have hmap : MvPolynomial.map (f : CRing p k →+* CRing p k) (aeval Z G) = aeval Z G := by
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
      congr 1
      exact f.commutes a
    | add G G' h h' => rw [map_add, map_add, h, h']
    | mul_X G i h => rw [map_mul, aeval_X, map_mul, h, hZ i]
  rw [show f ((aeval Z G).coeff m) = (MvPolynomial.map (f : CRing p k →+* CRing p k) (aeval Z G)).coeff m from
    (MvPolynomial.coeff_map _ _ _).symm, hmap]

/-- After setting the scalars on the positions of `σ` to zero, the scaled moments of the determinant series are fixed
by every coefficient substitution that fixes the moment variables and the phases off the positions of `σ`. -/
lemma map_killY_detSeries (σ : Perm (Fin (k + 1))) (f : CRing p k →ₐ[ZMod p] CRing p k)
    (hz : ∀ x, f (X (Sum.inr x)) = X (Sum.inr x))
    (hph : ∀ e : Fin (k + 1) × Fin (k + 1), (∀ i, e ≠ (σ i, i)) → f (phaseVar p k e) = phaseVar p k e) (n : ℕ) :
    MvPolynomial.map (f : CRing p k →+* CRing p k)
        (aeval (R := CRing p k) (fun e => if e ∈ (univ : Finset (Fin (k + 1))).image (fun i => (σ i, i))
          then (0 : YRing p k) else X e) ((detSeries p k).coeff n)) =
      aeval (R := CRing p k) (fun e => if e ∈ (univ : Finset (Fin (k + 1))).image (fun i => (σ i, i))
          then (0 : YRing p k) else X e) ((detSeries p k).coeff n) := by
  classical
  rw [detSeries_coeff_monomial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [killY_monomial]
  split_ifs with hτ
  · rw [MvPolynomial.map_monomial]
    congr 1
    have hdisj : ∀ i, τ i ≠ σ i := by
      intro i heq
      have := hτ (σ i, i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [sExp_apply, ← heq, if_pos rfl] at this
      exact one_ne_zero this
    rw [RingHom.coe_coe, map_mul, map_intCast]
    congr 1
    rw [show f ((sigSeries p k τ).coeff n) =
        ((sigSeries p k τ).map (f : CRing p k →+* CRing p k)).coeff n from (Polynomial.coeff_map _ _).symm]
    rw [sigSeries, map_prod_entries f hz τ univ fun i' _ => hph _ fun i'' h => by
      have h2 := congr_arg Prod.snd h
      simp only at h2
      subst h2
      exact hdisj i' (congr_arg Prod.fst h)]
  · simp

/-- **Lemma 4.5** (one generator): for `d = k + 1 ≥ 4`, `ℱ` vanishes on the multiples of the `p`-th power of a moment
variable. -/
theorem phaseF_X_pow_mul (hk : 3 ≤ k) (j : Fin p) (H : MvPolynomial (Fin p) (ZMod p)) :
    phaseF p k (X j ^ p * H) = 0 := by
  classical
  set Y : Fin p → YRing p k := fun i => (detSeries p k).coeff (i : ℕ) with hY
  set HY := aeval Y H
  set ε : Perm (Fin (k + 1)) → CRing p k := fun σ => ((Perm.sign σ : ℤ) : CRing p k)
  set c : Perm (Fin (k + 1)) → ℕ → CRing p k := fun σ n => (sigSeries p k σ).coeff n
  set sE : Perm (Fin (k + 1)) → Fin (k + 1) × Fin (k + 1) →₀ ℕ := fun σ => ∑ i, Finsupp.single (σ i, i) 1
  have hYi : ∀ i : Fin p, Y i = ∑ σ : Perm (Fin (k + 1)), monomial (sE σ) (ε σ * c σ i) := by
    intro i
    simp only [hY, detSeries_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hy : (ySig p k σ : YRing p k) = monomial (sE σ) 1 := by
      rw [ySig, monomial_sum_one]; rfl
    rw [hy, ← map_intCast (C : CRing p k →+* YRing p k), C_mul_monomial, mul_comm, C_mul_monomial]
    congr 1
    simp only [ε, c]
    ring
  have hsE : ∀ σ e, sE σ e = if σ e.2 = e.1 then 1 else 0 := by
    intro σ e
    simp only [sE, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single e.2]
    · simp [Prod.ext_iff]
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (congr_arg Prod.snd h)
    · simp
  have hfrob : Y j ^ p = ∑ σ : Perm (Fin (k + 1)), monomial (p • sE σ) ((ε σ * c σ j) ^ p) := by
    rw [hYi, sum_pow_char]
    simp_rw [monomial_pow]
  -- the phase formal of one permutation
  have hterm : phaseFormal p k (X j ^ p * H) = ∑ σ : Perm (Fin (k + 1)),
      (ε σ * c σ j) ^ p * HY.coeff (yTopExp p k - p • sE σ) := by
    rw [phaseFormal, momentEval, map_mul, map_pow, aeval_X]
    change (Y j ^ p * HY).coeff _ = _
    rw [hfrob, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coeff_monomial_mul', if_pos]
    intro e
    rw [Finsupp.smul_apply, smul_eq_mul, show (yTopExp p k) e = p from rfl, hsE]
    split_ifs <;> simp
  rw [phaseF, hterm]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i₁, i₂, hi, h₁, h₂⟩ := exists_two_U hk σ
  have hu : uIdx (σ i₁, i₁) h₁ ≠ uIdx (σ i₂, i₂) h₂ := fun h => hi (congr_arg Prod.snd (uIdx_inj h₁ h₂ h))
  have hm : ∀ e ∈ (univ : Finset (Fin (k + 1))).image (fun i => (σ i, i)), (yTopExp p k - p • sE σ) e = 0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    show (yTopExp p k) (σ i, i) - p * sE σ (σ i, i) = 0
    rw [hsE, if_pos rfl, mul_one, show (yTopExp p k) (σ i, i) = p from rfl, tsub_self]
  have hκ : aeval (R := CRing p k) (fun e => if e ∈ (univ : Finset (Fin (k + 1))).image (fun i => (σ i, i))
      then (0 : YRing p k) else X e) HY = aeval (fun i => aeval (R := CRing p k) (fun e => if e ∈
        (univ : Finset (Fin (k + 1))).image (fun i => (σ i, i)) then (0 : YRing p k) else X e) (Y i)) H := by
    rw [← AlgHom.restrictScalars_apply (ZMod p), ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  rw [← coeff_killY _ HY _ hm, hκ, ← sum_evalPhases_shift hu]
  apply sum_evalPhases_eq_zero_of_kill (uIdx (σ i₂, i₂) h₂)
  have hQs := coeff_aeval_fixed (shiftPhase (uIdx (σ i₁, i₁) h₁) (uIdx (σ i₂, i₂) h₂)) _
    (fun i => map_killY_detSeries σ _ (shiftPhase_X_inr _ _) (fun e he =>
      shiftPhase_phaseVar _ _ e fun h h' => he i₁ (uIdx_inj h h₁ h')) i) H (yTopExp p k - p • sE σ)
  have hQk := coeff_aeval_fixed (killPhase (uIdx (σ i₂, i₂) h₂)) _
    (fun i => map_killY_detSeries σ _ (killPhase_X_inr _) (fun e he =>
      killPhase_phaseVar _ e fun h h' => he i₂ (uIdx_inj h h₂ h')) i) H (yTopExp p k - p • sE σ)
  have hc := kill_shift_sigSeries_coeff (p := p) σ hi h₁ h₂ j.isLt
  simp only [map_mul, map_pow, map_intCast, ε, c]
  rw [hQs, hQk, hc]

end Lemma45Main

end AlonTarsiFourP

namespace AlonTarsiFourP

open Finset MvPolynomial

section Lemma45General

variable {p k : ℕ} [hp : Fact p.Prime]

/-- `G ↦ ℱ_G` as an additive map. -/
noncomputable def phaseFHom (p k : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin p) (ZMod p) →+ MvPolynomial (Fin (k + 1) × Fin (k + 1) × Fin p) (ZMod p) where
  toFun := phaseF p k
  map_zero' := phaseF_zero p k
  map_add' := phaseF_add p k

lemma phaseF_monomial_of_not_reduced (hk : 3 ≤ k) {m : Fin p →₀ ℕ} (hm : ¬ IsReducedExp p m) (c : ZMod p) :
    phaseF p k (monomial m c) = 0 := by
  classical
  simp only [IsReducedExp, not_forall, not_lt] at hm
  obtain ⟨j, hj⟩ := hm
  have : monomial m c = X j ^ p * monomial (m - Finsupp.single j p) c := by
    have e : Finsupp.single j p + (m - Finsupp.single j p) = m := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · simp
    rw [X_pow_eq_monomial, monomial_mul, one_mul, e]
  rw [this, phaseF_X_pow_mul hk]

/-- **Lemma 4.5**: `ℱ_G` does not depend on the representative of `G` modulo the `p`-th powers of the moments; in
particular `ℱ_G = ℱ_(trunc G)` for the reduced representative. -/
theorem phaseF_trunc (hk : 3 ≤ k) (G : MvPolynomial (Fin p) (ZMod p)) : phaseF p k (trunc p G) = phaseF p k G := by
  classical
  have hdecomp : G = trunc p G + ∑ m ∈ G.support.filter (fun m => ¬ IsReducedExp p m), monomial m (G.coeff m) := by
    ext n
    rw [MvPolynomial.coeff_add, coeff_trunc, MvPolynomial.coeff_sum]
    simp only [coeff_monomial]
    by_cases hn : IsReducedExp p n
    · rw [if_pos hn, Finset.sum_eq_zero]
      · simp
      · intro m hm
        rw [if_neg]
        rintro rfl
        exact (Finset.mem_filter.mp hm).2 hn
    · rw [if_neg hn, zero_add]
      by_cases hs : n ∈ G.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn; rw [if_neg hmn]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hs, hn⟩) h
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hs)
        · intro m hm
          rw [if_neg]
          rintro rfl
          exact hs (Finset.mem_filter.mp hm).1
  conv_rhs => rw [hdecomp]
  rw [phaseF_add, show phaseF p k (∑ m ∈ G.support.filter (fun m => ¬ IsReducedExp p m), monomial m (G.coeff m)) =
    ∑ m ∈ G.support.filter (fun m => ¬ IsReducedExp p m), phaseF p k (monomial m (G.coeff m)) from
      map_sum (phaseFHom p k) _ _]
  rw [Finset.sum_eq_zero, add_zero]
  · intro m hm
    exact phaseF_monomial_of_not_reduced hk (Finset.mem_filter.mp hm).2 _

end Lemma45General

end AlonTarsiFourP
