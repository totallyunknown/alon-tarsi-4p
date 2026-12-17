/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ExtractionGroupAlgebra
import AlonTarsiFourP.Residue.Derivation
import AlonTarsiFourP.Basic.TruncatedRing
import AlonTarsiFourP.CyclicForms.Operators

/-!
# Homogeneity and evaluation of the forms (Lemmas 6.2 and 6.3, preparations)

* `momentEval_basisForm_isHomogeneous`: `𝒫_l` evaluated at the moments of `det(y_e E(r_e u) B̂_e(u))` is
  homogeneous of degree `16p` in the `y_e`.
* `aeval_basisForm_of_nilp`: for a series `A` as in Lemma 3.4, evaluating the reduced form `𝒫_l` at the
  coefficients of `A` gives `𝒫_l(A)` (truncation does not matter, and Lemma 3.4 (c) removes the terms of degree
  `≥ p`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Homogeneity of coefficients of polynomial series -/

section Hom

variable {σ K : Type*} [CommRing K]

lemma coeff_isHomogeneous_mul {A B : Polynomial (MvPolynomial σ K)} {a b : ℕ}
    (hA : ∀ j, (A.coeff j).IsHomogeneous a) (hB : ∀ j, (B.coeff j).IsHomogeneous b) :
    ∀ j, ((A * B).coeff j).IsHomogeneous (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ => (hA x.1).mul (hB x.2)

lemma coeff_isHomogeneous_prod {ι : Type*} (s : Finset ι) {A : ι → Polynomial (MvPolynomial σ K)} {a : ι → ℕ}
    (hA : ∀ i ∈ s, ∀ j, ((A i).coeff j).IsHomogeneous (a i)) :
    ∀ j, ((∏ i ∈ s, A i).coeff j).IsHomogeneous (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_isHomogeneous_mul (hA i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

lemma coeff_isHomogeneous_pow {A : Polynomial (MvPolynomial σ K)} {a : ℕ}
    (hA : ∀ j, (A.coeff j).IsHomogeneous a) (n : ℕ) : ∀ j, ((A ^ n).coeff j).IsHomogeneous (n * a) := by
  have := coeff_isHomogeneous_prod (Finset.range n) (A := fun _ => A) (a := fun _ => a) (fun _ _ => hA)
  simpa [Finset.prod_const, Finset.sum_const] using this

lemma coeff_isHomogeneous_det {n : ℕ} {M : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial σ K))} {a : ℕ}
    (hM : ∀ i k j, ((M i k).coeff j).IsHomogeneous a) : ∀ j, (M.det.coeff j).IsHomogeneous (n * a) := by
  intro j
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have h := coeff_isHomogeneous_prod univ (A := fun i => M (τ i) i) (a := fun _ => a) (fun i _ => hM _ _) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
  · simpa using h
  · rw [show ((-1 : ℤˣ) • ∏ i, M (τ i) i) = -∏ i, M (τ i) i by simp, Polynomial.coeff_neg]
    exact h.neg

end Hom

lemma entrySeries_coeff_isHomogeneous (e : Fin 4 × Fin 4) (j : ℕ) :
    ((entrySeries p 3 e).coeff j).IsHomogeneous 1 := by
  rw [entrySeries, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simpa using (isHomogeneous_X (CRing p 3) e).mul (isHomogeneous_C (Fin 4 × Fin 4) _)

lemma detSeries_coeff_isHomogeneous (j : ℕ) : ((detSeries p 3).coeff j).IsHomogeneous 4 := by
  have := coeff_isHomogeneous_det (M := Matrix.of fun i k => entrySeries p 3 (i, k)) (a := 1)
    (fun i k j => entrySeries_coeff_isHomogeneous _ j) j
  simpa [detSeries] using this

lemma momentSeries_coeff_isHomogeneous (j : ℕ) : ((momentSeries p).coeff j).IsHomogeneous 1 := by
  rw [momentSeries, Polynomial.finsetSum_coeff]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

lemma P_momentSeries_isHomogeneous (n : ℕ) : (P p n (momentSeries p)).IsHomogeneous p := by
  rw [P]
  have h1 := coeff_isHomogeneous_pow (momentSeries_coeff_isHomogeneous (p := p)) (p - 1)
  have h2 : ∀ j, ((Polynomial.derivative (momentSeries p)).coeff j).IsHomogeneous 1 := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (momentSeries_coeff_isHomogeneous _).mul (by simpa using isHomogeneous_C (Fin p) ((j : ZMod p) + 1))
  have h3 := coeff_isHomogeneous_mul h1 h2 (n - 1)
  rw [show (p - 1) * 1 + 1 = p by have := hp.out.one_lt; omega] at h3
  have h4 : (-(algebraMap (ZMod p) (MvPolynomial (Fin p) (ZMod p)) ((n : ZMod p)⁻¹))).IsHomogeneous 0 := by
    rw [MvPolynomial.algebraMap_eq, ← map_neg]; exact isHomogeneous_C _ _
  simpa using h4.mul h3

lemma basisForm_isHomogeneous (l : Fin 4 → ℕ) : (basisForm p l).IsHomogeneous (4 * p) := by
  rw [basisForm]
  refine isHomogeneous_trunc ?_
  rw [Pprod]
  have := IsHomogeneous.prod (s := univ) (φ := fun i : Fin 4 => P p (((i : ℕ) + 1) * p - l i) (momentSeries p))
    (n := fun _ => p) (fun i _ => P_momentSeries_isHomogeneous _)
  simpa [Finset.sum_const, mul_comm] using this

/-- `𝒫_l(det(y_e E(r_e u) B̂_e(u)))` is homogeneous of degree `16 p` in the `y_e`. -/
lemma momentEval_basisForm_isHomogeneous (l : Fin 4 → ℕ) :
    (momentEval p 3 (basisForm p l)).IsHomogeneous (16 * p) := by
  rw [momentEval, aeval_def]
  have := (basisForm_isHomogeneous (p := p) l).eval₂ (algebraMap (ZMod p) (YRing p 3))
    (fun i : Fin p => (detSeries p 3).coeff (i : ℕ)) (fun r => by
      rw [MvPolynomial.algebraMap_apply]; exact isHomogeneous_C _ _)
    (fun i => detSeries_coeff_isHomogeneous _)
  rw [show 4 * (4 * p) = 16 * p by ring] at this
  exact this

/-! ### Evaluation of the basis forms at a nilpotent series -/

lemma aeval_trunc_of_nilp {S : Type*} [CommRing S] [Algebra (ZMod p) S] {σ : Type*} (c : σ → S)
    (hc : ∀ i, c i ^ p = 0) (F : MvPolynomial σ (ZMod p)) : aeval c (trunc p F) = aeval c F := by
  have hmem : F - trunc p F ∈ truncIdeal σ (ZMod p) p := by
    rw [mem_truncIdeal_iff, map_sub, trunc_trunc, sub_self]
  have hker : truncIdeal σ (ZMod p) p ≤ RingHom.ker (aeval c : MvPolynomial σ (ZMod p) →ₐ[ZMod p] S) := by
    rw [truncIdeal, Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp [hc i]
  have := hker hmem
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

/-- **Evaluation of a basis form.** For `A` as in Lemma 3.4, the reduced form `𝒫_l` evaluated at the coefficients
of `A` is `𝒫_l(A)`. -/
theorem aeval_basisForm_of_nilp {S : Type} [CommRing S] [Algebra (ZMod p) S] {I : Ideal S} {A : Polynomial S}
    (hA : NilpHyp p I A) (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    aeval (fun i : Fin p => A.coeff (i : ℕ)) (basisForm p l) = Pprod p l A := by
  rw [basisForm, aeval_trunc_of_nilp _ (fun i => hA.1 _ (hA.2 _))]
  have h1 := Pprod_map (p := p) (aeval (fun i : Fin p => A.coeff (i : ℕ))).toRingHom l (momentSeries p)
  rw [show (aeval (fun i : Fin p => A.coeff (i : ℕ))) (Pprod p l (momentSeries p)) =
    (aeval (fun i : Fin p => A.coeff (i : ℕ))).toRingHom (Pprod p l (momentSeries p)) from rfl, ← h1]
  set A' := (momentSeries p).map (aeval (fun i : Fin p => A.coeff (i : ℕ))).toRingHom
  have hA' : ∀ n, A'.coeff n = if n < p then A.coeff n else 0 := by
    intro n
    simp only [A', Polynomial.coeff_map, momentSeries, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h.symm))]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · intro b _
        rw [if_neg (fun (h : n = (b : ℕ)) => hn (h ▸ b.isLt))]
  have hnil : NilpHyp p I A' := ⟨hA.1, fun n => by rw [hA']; split_ifs; exacts [hA.2 n, I.zero_mem]⟩
  exact nilpotentC p hp.out S I A' A hnil hA (fun n hn => by rw [hA', if_pos hn]) 4 l hl

end AlonTarsiFourP
