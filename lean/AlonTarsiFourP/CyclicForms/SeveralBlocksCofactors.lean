/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksOrbits

/-!
# Cofactors of the last row and partial Frobenius (Lemma 3.8)

* `det_fromBlocks_unit`: for a matrix with one last row and column over any commutative ring,
  `det (A B; C D) = det(A) D - C adj(A) B` (cofactor expansion along the last row).
* `pexp`: the substitution `y ↦ y`, `x ↦ x^p` on `MvPolynomial (α ⊕ β)`; it multiplies the `β`-exponents by `p`
  (`coeff_pexp`) and agrees with Frobenius on polynomials in the `β`-variables over `𝔽_p` (`pexp_rename_inr`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section Cofactor

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma det_rename_ne_zero {τ : Type*} {f : m × m → τ} (hf : Function.Injective f) :
    ((Matrix.mvPolynomialX m m ℤ).map (rename f)).det ≠ 0 := by
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  intro h
  exact Matrix.det_mvPolynomialX_ne_zero m ℤ ((injective_iff_map_eq_zero _).1 (rename_injective _ hf) _ h)

/-- **Cofactor expansion along the last row.** -/
theorem det_fromBlocks_unit {R : Type*} [CommRing R] (A : Matrix m m R) (B : Matrix m Unit R)
    (C : Matrix Unit m R) (D : Matrix Unit Unit R) :
    (Matrix.fromBlocks A B C D).det = A.det * D () () - ∑ i, ∑ j, C () i * A.adjugate i j * B j () := by
  classical
  set Zg := Matrix.mvPolynomialX (m ⊕ Unit) (m ⊕ Unit) ℤ with hZg
  have hinj : Function.Injective fun w : m × m => ((Sum.inl w.1, Sum.inl w.2) : (m ⊕ Unit) × (m ⊕ Unit)) := by
    intro a b h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  have h11 : Zg.toBlocks₁₁ = (Matrix.mvPolynomialX m m ℤ).map (rename fun w : m × m =>
      ((Sum.inl w.1, Sum.inl w.2) : (m ⊕ Unit) × (m ⊕ Unit))) := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.toBlocks₁₁, hZg]
  have hA : Zg.toBlocks₁₁.det ≠ 0 := by rw [h11]; exact det_rename_ne_zero hinj
  have hgen := det_adj_schur Zg.toBlocks₁₁ Zg.toBlocks₁₂ Zg.toBlocks₂₁ Zg.toBlocks₂₂ hA (by simp)
  rw [Matrix.fromBlocks_toBlocks, Fintype.card_unit, Nat.sub_self, pow_zero, mul_one] at hgen
  simp only [Matrix.det_unique] at hgen
  set M := Matrix.fromBlocks A B C D with hM
  set f : MvPolynomial ((m ⊕ Unit) × (m ⊕ Unit)) ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) (fun ij => M ij.1 ij.2) with hf
  have hfX : ∀ i j, f (Zg i j) = M i j := fun i j => by simp [hf, hZg]
  have hfM : f.mapMatrix Zg = M := Matrix.ext fun i j => hfX i j
  have hf11 : f.mapMatrix Zg.toBlocks₁₁ = A := Matrix.ext fun i j => by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply, hfX, hM,
      Matrix.fromBlocks_apply₁₁]
  have hdet := congrArg f hgen
  rw [RingHom.map_det, hfM] at hdet
  rw [hdet]
  have hdetA : f Zg.toBlocks₁₁.det = A.det := by rw [RingHom.map_det, hf11]
  have hadj : ∀ i j, f (Zg.toBlocks₁₁.adjugate i j) = A.adjugate i j := fun i j => by
    have := congrFun (congrFun (RingHom.map_adjugate f Zg.toBlocks₁₁) i) j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, hf11]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_sub, map_mul, map_sum,
    hdetA, hadj]
  simp only [Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply, hfX, hM,
    Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, PUnit.default_eq_unit]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]

/-- The cofactor expansion along the last row, for a matrix indexed by `m ⊕ pt`. -/
theorem det_sum_unit {R : Type*} [CommRing R] (M : Matrix (m ⊕ Unit) (m ⊕ Unit) R) :
    M.det = M.toBlocks₁₁.det * M (Sum.inr ()) (Sum.inr ()) -
      ∑ i, ∑ j, M (Sum.inr ()) (Sum.inl i) * M.toBlocks₁₁.adjugate i j * M (Sum.inl j) (Sum.inr ()) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [det_fromBlocks_unit]
  rfl

end Cofactor

section Expand

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (p : ℕ)

/-- The substitution `y ↦ y`, `x ↦ x^p`. -/
noncomputable def pexp : MvPolynomial (α ⊕ β) (ZMod p) →ₐ[ZMod p] MvPolynomial (α ⊕ β) (ZMod p) :=
  aeval (Sum.elim (fun a => X (Sum.inl a)) fun b => X (Sum.inr b) ^ p)

/-- The exponent with the `β`-part multiplied by `p`. -/
noncomputable def scaleR (ν : α ⊕ β →₀ ℕ) : α ⊕ β →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun a => ν (Sum.inl a)) fun b => p * ν (Sum.inr b))

@[simp] lemma scaleR_inl (ν : α ⊕ β →₀ ℕ) (a : α) : scaleR p ν (Sum.inl a) = ν (Sum.inl a) := rfl
@[simp] lemma scaleR_inr (ν : α ⊕ β →₀ ℕ) (b : β) : scaleR p ν (Sum.inr b) = p * ν (Sum.inr b) := rfl

lemma scaleR_add (ν ν' : α ⊕ β →₀ ℕ) : scaleR p (ν + ν') = scaleR p ν + scaleR p ν' := by
  ext v; rcases v with a | b <;> simp [mul_add]

lemma scaleR_zero : scaleR p (0 : α ⊕ β →₀ ℕ) = 0 := by
  ext v; rcases v with a | b <;> simp

lemma scaleR_injective (hp : 0 < p) : Function.Injective (scaleR (α := α) (β := β) p) := by
  intro ν ν' h
  ext v
  have := congrArg (fun f => f v) h
  rcases v with a | b
  · simpa using this
  · simpa [hp.ne'] using this

lemma scaleR_single_inl (a : α) (n : ℕ) :
    scaleR p (Finsupp.single (Sum.inl a : α ⊕ β) n) = Finsupp.single (Sum.inl a) n := by
  refine Finsupp.ext fun w => ?_
  rcases w with a' | b' <;> simp [Finsupp.single_apply]

lemma scaleR_single_inr (b : β) (n : ℕ) :
    scaleR p (Finsupp.single (Sum.inr b : α ⊕ β) n) = Finsupp.single (Sum.inr b) (n * p) := by
  refine Finsupp.ext fun w => ?_
  rcases w with a' | b'
  · simp [Finsupp.single_apply]
  · simp only [scaleR_inr, Finsupp.single_apply, Sum.inr.injEq]
    split_ifs <;> simp [mul_comm]

lemma pexp_monomial (μ : α ⊕ β →₀ ℕ) (c : ZMod p) : pexp p (monomial μ c) = monomial (scaleR p μ) c := by
  induction μ using Finsupp.induction generalizing c with
  | zero => simp [pexp, scaleR_zero]
  | single_add v n μ _ _ ih =>
    rw [show monomial (Finsupp.single v n + μ) c = monomial (Finsupp.single v n) 1 * monomial μ c by
      rw [monomial_mul, one_mul], map_mul, ih, scaleR_add,
      show monomial (scaleR p (Finsupp.single v n) + scaleR p μ) c =
        monomial (scaleR p (Finsupp.single v n)) 1 * monomial (scaleR p μ) c by rw [monomial_mul, one_mul],
      ← X_pow_eq_monomial, map_pow]
    congr 1
    rcases v with a | b
    · rw [pexp, aeval_X, Sum.elim_inl, X_pow_eq_monomial, scaleR_single_inl]
    · rw [pexp, aeval_X, Sum.elim_inr, ← pow_mul, X_pow_eq_monomial, scaleR_single_inr, mul_comm]

lemma coeff_pexp (hp : 0 < p) (F : MvPolynomial (α ⊕ β) (ZMod p)) (ν : α ⊕ β →₀ ℕ) :
    (pexp p F).coeff (scaleR p ν) = F.coeff ν := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp only [pexp_monomial, coeff_monomial, (scaleR_injective p hp).eq_iff]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

lemma pexp_rename_inr [Fact p.Prime] (F : MvPolynomial β (ZMod p)) :
    pexp p (rename Sum.inr F) = rename (Sum.inr : β → α ⊕ β) (F ^ p) := by
  rw [← MvPolynomial.expand_zmod, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun b => ?_
  simp [pexp]

lemma pexp_X_inl (a : α) : pexp p (X (Sum.inl a) : MvPolynomial (α ⊕ β) (ZMod p)) = X (Sum.inl a) := by
  simp [pexp]

end Expand

end AlonTarsiFourP
