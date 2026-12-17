/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.UniversalSequence.Dehomogenisation

/-!
# Proposition 8.1, third step: row and column degrees

Every coefficient of `det(y_e E(r_e u) B̂_e(u))` has degree `1` in each row and each column of the `y_e`, so every
monomial of `𝒫_l(det(...))` has all row and column sums `4p` (`Pprod_detSeries_rowcol`); a monomial with inner
exponents `p` is then `∏_e y_e^p` (`eq_yTop_of_rowcol`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

section WH

variable {σ K M : Type*} [CommRing K] [AddCommMonoid M] {w : σ → M}

lemma coeff_isWH_mul {A B : Polynomial (MvPolynomial σ K)} {a b : M}
    (hA : ∀ j, (A.coeff j).IsWeightedHomogeneous w a) (hB : ∀ j, (B.coeff j).IsWeightedHomogeneous w b) :
    ∀ j, ((A * B).coeff j).IsWeightedHomogeneous w (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun x _ => (hA x.1).mul (hB x.2)

lemma coeff_isWH_prod {ι : Type*} (s : Finset ι) {A : ι → Polynomial (MvPolynomial σ K)} {a : ι → M}
    (hA : ∀ i ∈ s, ∀ j, ((A i).coeff j).IsWeightedHomogeneous w (a i)) :
    ∀ j, ((∏ i ∈ s, A i).coeff j).IsWeightedHomogeneous w (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact isWeightedHomogeneous_one _ _
    · exact isWeightedHomogeneous_zero _ _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_isWH_mul (hA i (Finset.mem_insert_self i s)) (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

lemma coeff_isWH_pow {A : Polynomial (MvPolynomial σ K)} {a : M}
    (hA : ∀ j, (A.coeff j).IsWeightedHomogeneous w a) (n : ℕ) :
    ∀ j, ((A ^ n).coeff j).IsWeightedHomogeneous w (n • a) := by
  have := coeff_isWH_prod (Finset.range n) (A := fun _ => A) (a := fun _ => a) (fun _ _ => hA)
  simpa [Finset.prod_const, Finset.sum_const] using this

lemma coeff_isWH_derivative {A : Polynomial (MvPolynomial σ K)} {a : M}
    (hA : ∀ j, (A.coeff j).IsWeightedHomogeneous w a) :
    ∀ j, ((Polynomial.derivative A).coeff j).IsWeightedHomogeneous w a := by
  intro j
  rw [Polynomial.coeff_derivative]
  have h := (hA (j + 1)).mul (isWeightedHomogeneous_C w ((j : K) + 1))
  rw [add_zero] at h
  simpa using h

lemma coeff_isWH_det {n : ℕ} {Mt : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial σ K))} {wt : Fin n → Fin n → M}
    {m : M} (hM : ∀ i k j, ((Mt i k).coeff j).IsWeightedHomogeneous w (wt i k))
    (hs : ∀ τ : Equiv.Perm (Fin n), ∑ i, wt (τ i) i = m) : ∀ j, (Mt.det.coeff j).IsWeightedHomogeneous w m := by
  intro j
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ => ?_
  have h := coeff_isWH_prod univ (A := fun i => Mt (τ i) i) (a := fun i => wt (τ i) i) (fun i _ => hM _ _) j
  rw [hs τ] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsg | hsg <;> rw [hsg]
  · simpa using h
  · rw [show ((-1 : ℤˣ) • ∏ i, Mt (τ i) i) = -∏ i, Mt (τ i) i by simp, Polynomial.coeff_neg]
    exact h.neg

end WH

/-- The row and column weight of a position. -/
def wRC (e : Fin 4 × Fin 4) : (Fin 4 → ℕ) × (Fin 4 → ℕ) := (Pi.single e.1 1, Pi.single e.2 1)

lemma entrySeries_coeff_isWH (e : Fin 4 × Fin 4) (j : ℕ) :
    ((entrySeries p 3 e).coeff j).IsWeightedHomogeneous wRC (wRC e) := by
  rw [entrySeries, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have := (isWeightedHomogeneous_X (CRing p 3) wRC e).mul (isWeightedHomogeneous_C wRC
    ((expSeries p (phaseVar p 3 e) * normSeries p 3 e).coeff j))
  rwa [add_zero] at this

lemma sum_wRC (τ : Equiv.Perm (Fin 4)) :
    ∑ i, wRC (τ i, i) = ((fun _ => 1 : Fin 4 → ℕ), (fun _ => 1 : Fin 4 → ℕ)) := by
  simp only [wRC, Prod.fst_sum, Prod.snd_sum]
  ext k
  · simp only [Prod.fst_sum, Finset.sum_apply]
    rw [Equiv.sum_comp τ (fun i => (Pi.single i 1 : Fin 4 → ℕ) k)]
    simp [Pi.single_apply]
  · simp only [Prod.snd_sum, Finset.sum_apply]
    simp [Pi.single_apply]

lemma detSeries_coeff_isWH (j : ℕ) :
    ((detSeries p 3).coeff j).IsWeightedHomogeneous wRC ((fun _ => 1 : Fin 4 → ℕ), (fun _ => 1 : Fin 4 → ℕ)) := by
  have := coeff_isWH_det (Mt := Matrix.of fun i k => entrySeries p 3 (i, k)) (wt := fun i k => wRC (i, k))
    (fun i k j => entrySeries_coeff_isWH _ j) sum_wRC j
  simpa [detSeries] using this

lemma Pprod_detSeries_isWH (l : Fin 4 → ℕ) :
    (Pprod p l (detSeries p 3)).IsWeightedHomogeneous wRC
      ((fun _ => 4 * p : Fin 4 → ℕ), (fun _ => 4 * p : Fin 4 → ℕ)) := by
  have hP : ∀ n, (P p n (detSeries p 3)).IsWeightedHomogeneous wRC
      ((fun _ => p : Fin 4 → ℕ), (fun _ => p : Fin 4 → ℕ)) := by
    intro n
    rw [P]
    have h1 := coeff_isWH_pow (detSeries_coeff_isWH (p := p)) (p - 1)
    have h2 := coeff_isWH_derivative (detSeries_coeff_isWH (p := p))
    have h3 := coeff_isWH_mul h1 h2 (n - 1)
    have e : (p - 1) • ((fun _ => 1 : Fin 4 → ℕ), (fun _ => 1 : Fin 4 → ℕ)) +
        ((fun _ => 1 : Fin 4 → ℕ), (fun _ => 1 : Fin 4 → ℕ)) = ((fun _ => p : Fin 4 → ℕ), (fun _ => p : Fin 4 → ℕ)) := by
      have := hp.out.one_lt
      ext k <;> simp <;> omega
    rw [e] at h3
    have h4 := isWeightedHomogeneous_C wRC (-(algebraMap (ZMod p) (CRing p 3) ((n : ZMod p)⁻¹)))
    have := h4.mul h3
    rw [zero_add] at this
    convert this using 1
    rw [MvPolynomial.algebraMap_apply, map_neg]
  rw [Pprod]
  have := IsWeightedHomogeneous.prod (s := univ) (φ := fun i : Fin 4 => P p (((i : ℕ) + 1) * p - l i) (detSeries p 3))
    (n := fun _ => ((fun _ => p : Fin 4 → ℕ), (fun _ => p : Fin 4 → ℕ))) (w := wRC) (fun i _ => hP _)
  convert this using 1
  ext k <;> simp [Finset.sum_const] <;> ring

/-- A monomial with all row and column sums `4p` and inner exponents `p` is `∏_e y_e^p`. -/
lemma eq_yTop_of_rowcol (a : Fin 4 × Fin 4 →₀ ℕ)
    (hw : Finsupp.weight wRC a = ((fun _ => 4 * p : Fin 4 → ℕ), (fun _ => 4 * p : Fin 4 → ℕ)))
    (hin : ∀ u, a (uPos u) = p) : a = yTopExp p 3 := by
  have hwt : Finsupp.weight wRC a = ∑ e, a e • wRC e := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [hwt] at hw
  have hrow : ∀ i, ∑ j, a (i, j) = 4 * p := by
    intro i
    have := congrFun (congrArg Prod.fst hw) i
    simp only [Prod.fst_sum, Finset.sum_apply, wRC, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      at this
    rw [Fintype.sum_prod_type] at this
    simpa [Finset.sum_ite_eq', mul_comm] using this
  have hcol : ∀ j, ∑ i, a (i, j) = 4 * p := by
    intro j
    have := congrFun (congrArg Prod.snd hw) j
    simp only [Prod.snd_sum, Finset.sum_apply, wRC, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      at this
    rw [Fintype.sum_prod_type] at this
    simpa [Finset.sum_ite_eq', mul_comm] using this
  have hin' : ∀ i j : Fin 3, a (i.succ, j.succ) = p := fun i j => hin (i, j)
  have hr0 : ∀ i : Fin 3, a (i.succ, 0) = p := by
    intro i
    have := hrow i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_three, hin', hin', hin'] at this
    omega
  have hc0 : ∀ j : Fin 3, a (0, j.succ) = p := by
    intro j
    have := hcol j.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_three, hin', hin', hin'] at this
    omega
  have h00 : a (0, 0) = p := by
    have := hcol 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_three, hr0, hr0, hr0] at this
    omega
  ext ⟨i, j⟩
  simp only [yTopExp, Finsupp.coe_equivFunOnFinite_symm]
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases h00 (fun j' => hc0 j') j
  · refine Fin.cases (hr0 i') (fun j' => hin' i' j') j

/-- `[y^p r^b] flatY(𝒫_l(det(...))) = [∏_e y_e^p r^b z^0] 𝒫_l(det(...))`. -/
theorem flatY_coeff_Pprod (l : Fin 4 → ℕ) :
    (flatY (Pprod p l (detSeries p 3))).coeff (mStar p) =
      ((Pprod p l (detSeries p 3)).coeff (yTopExp p 3)).coeff (phaseTop p 3) :=
  flatY_coeff _ fun a ha hin => eq_yTop_of_rowcol a (Pprod_detSeries_isWH l (mem_support_iff.mp ha)) hin

end AlonTarsiFourP
