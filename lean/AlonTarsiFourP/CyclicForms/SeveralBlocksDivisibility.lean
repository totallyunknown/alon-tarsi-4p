/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.DividedPowers

/-!
# Divisibility weighted by the last block row (first step of Lemma 3.8)

Let `Z = (A C₀; Y₁ Y₂)` be the generic matrix of order `(|κ'| + 1)p`, the last block row `Y = [Y₁ Y₂]` having
`p` rows. For `s ≤ bp` (`dvd_lastRow`): `p^B(s)` divides `E! [Z^N] det(Z)^s` for every exponent `N`, where `E!` is
the product of the factorials of the exponents in the last block row only.

## Proof

`det(Z) det(A)^(p-1) = det(L')` with `L' = det(A) Y₂ - Y₁ adj(A) C₀` (`det_adj_schur`), and `det(L')^s` is the
substitution of linear forms in `Y` into `det(W)^s`, so Claim A (`claimA_gen`) gives the divisibility for
`det(A)^((p-1)s) det(Z)^s`. Since `det A` does not involve `Y` and is nonzero modulo `p`, `divided_cancel` removes it.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (Divided)

section AdjSchur

variable {R : Type*} [CommRing R] [IsDomain R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- `det(A B; C D) det(A)^(|n| - 1) = det(det(A) D - C adj(A) B)` for `det A ≠ 0`. -/
theorem det_adj_schur (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hA : A.det ≠ 0) (hn : 1 ≤ Fintype.card n) :
    (Matrix.fromBlocks A B C D).det * A.det ^ (Fintype.card n - 1) = (A.det • D - C * A.adjugate * B).det := by
  set Q := Matrix.fromBlocks A.adjugate (-(A.adjugate * B)) 0 (A.det • (1 : Matrix n n R)) with hQ
  have hZQ : Matrix.fromBlocks A B C D * Q =
      Matrix.fromBlocks (A.det • (1 : Matrix m m R)) 0 (C * A.adjugate) (A.det • D - C * A.adjugate * B) := by
    rw [hQ, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_adjugate, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc]; abel
  have hdet := congrArg Matrix.det hZQ
  rw [Matrix.det_mul, hQ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_adjugate,
    Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  by_cases hm : Fintype.card m = 0
  · have : IsEmpty m := Fintype.card_eq_zero_iff.1 hm
    have h1 : A.det = 1 := Matrix.det_isEmpty
    rw [h1, one_pow, mul_one]
    simp only [h1, one_pow, mul_one, one_mul] at hdet
    exact hdet
  · apply mul_left_cancel₀ (pow_ne_zero (Fintype.card m) hA)
    have h1 : A.det ^ (Fintype.card m - 1) * A.det ^ Fintype.card n =
        A.det ^ Fintype.card m * A.det ^ (Fintype.card n - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc A.det ^ Fintype.card m * ((Matrix.fromBlocks A B C D).det * A.det ^ (Fintype.card n - 1))
        = (Matrix.fromBlocks A B C D).det * (A.det ^ (Fintype.card m - 1) * A.det ^ Fintype.card n) := by
          rw [h1]; ring
      _ = _ := by rw [← hdet]

end AdjSchur

section LastRow

variable {p : ℕ} [hp : Fact p.Prime] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The index set `(κ' × ℤ/p) ⊕ (pt × ℤ/p)`: the upper block rows and the last block row. -/
abbrev Row38 (κ' : Type*) (p : ℕ) := (κ' × Fin p) ⊕ (Unit × Fin p)

/-- The variables of the last block row. -/
noncomputable def lastS (κ' : Type*) [Fintype κ'] (p : ℕ) : Finset (Row38 κ' p × Row38 κ' p) :=
  univ.filter fun v => v.1.isRight

/-- The generic matrix of order `(|κ'| + 1) p`. -/
noncomputable abbrev Zgen (κ' : Type*) [Fintype κ'] [DecidableEq κ'] (p : ℕ) :
    Matrix (Row38 κ' p) (Row38 κ' p) (MvPolynomial (Row38 κ' p × Row38 κ' p) ℤ) :=
  Matrix.mvPolynomialX (Row38 κ' p) (Row38 κ' p) ℤ

/-- The variables of the upper block rows. -/
def upV (w : (κ' × Fin p) × Row38 κ' p) : Row38 κ' p × Row38 κ' p := (Sum.inl w.1, w.2)

lemma upV_injective : Function.Injective (upV (κ' := κ') (p := p)) := by
  intro a b h; simp only [upV, Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2

lemma toBlocks₁₁_Zgen : (Zgen κ' p).toBlocks₁₁ =
    (Matrix.mvPolynomialX (κ' × Fin p) (κ' × Fin p) ℤ).map (rename fun w => upV (w.1, Sum.inl w.2)) := by
  ext i j; simp [Matrix.toBlocks₁₁, upV]

lemma rename_freeS {f : MvPolynomial ((κ' × Fin p) × (κ' × Fin p)) ℤ} :
    ∀ m ∈ (rename (fun w => upV (κ' := κ') (p := p) (w.1, Sum.inl w.2)) f).support, ∀ v ∈ lastS κ' p, m v = 0 := by
  classical
  intro m hm v hv
  have hinj : Function.Injective fun w : (κ' × Fin p) × (κ' × Fin p) => upV (κ' := κ') (p := p) (w.1, Sum.inl w.2) := by
    intro a b h
    have := upV_injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  rw [support_rename_of_injective hinj] at hm
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hm
  rw [Finsupp.mapDomain_notin_range]
  rintro ⟨w, hw⟩
  rw [lastS, mem_filter] at hv
  rw [← hw] at hv
  simp [upV] at hv

lemma detA_ne_zero : (Zgen κ' p).toBlocks₁₁.det ≠ 0 := by
  have hinj : Function.Injective fun w : (κ' × Fin p) × (κ' × Fin p) => upV (κ' := κ') (p := p) (w.1, Sum.inl w.2) := by
    intro a b h
    have := upV_injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  rw [toBlocks₁₁_Zgen, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  intro h
  exact Matrix.det_mvPolynomialX_ne_zero (κ' × Fin p) ℤ ((injective_iff_map_eq_zero _).1 (rename_injective _ hinj) _ h)

lemma map_detA_ne_zero (N : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) ((Zgen κ' p).toBlocks₁₁.det ^ N) ≠ 0 := by
  have hinj : Function.Injective fun w : (κ' × Fin p) × (κ' × Fin p) => upV (κ' := κ') (p := p) (w.1, Sum.inl w.2) := by
    intro a b h
    have := upV_injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  rw [toBlocks₁₁_Zgen, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, map_pow, map_rename]
  refine pow_ne_zero _ fun h => ?_
  have h2 : MvPolynomial.map (Int.castRingHom (ZMod p)) (Matrix.mvPolynomialX (κ' × Fin p) (κ' × Fin p) ℤ).det =
      (Matrix.mvPolynomialX (κ' × Fin p) (κ' × Fin p) (ZMod p)).det := by
    rw [← RingHom.coe_coe (MvPolynomial.map _), RingHom.map_det]
    congr 1
    ext i j; simp
  rw [h2] at h
  exact Matrix.det_mvPolynomialX_ne_zero (κ' × Fin p) (ZMod p) ((injective_iff_map_eq_zero _).1 (rename_injective _ hinj) _ h)

/-- `L' = det(A) Y₂ - Y₁ adj(A) C₀`. -/
noncomputable def Lprime (κ' : Type*) [Fintype κ'] [DecidableEq κ'] (p : ℕ) :
    Matrix (Unit × Fin p) (Unit × Fin p) (MvPolynomial (Row38 κ' p × Row38 κ' p) ℤ) :=
  (Zgen κ' p).toBlocks₁₁.det • (Zgen κ' p).toBlocks₂₂ -
    (Zgen κ' p).toBlocks₂₁ * (Zgen κ' p).toBlocks₁₁.adjugate * (Zgen κ' p).toBlocks₁₂

/-- The substitution `W_ab ↦ L'_ab`. -/
noncomputable def sigmaL : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial (Row38 κ' p × Row38 κ' p) ℤ :=
  (aeval fun w : Fin p × Fin p => Lprime κ' p ((), w.1) ((), w.2) :
    MvPolynomial (Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial (Row38 κ' p × Row38 κ' p) ℤ).toRingHom

lemma sigmaL_det : sigmaL (κ' := κ') (AlonTarsiConstants.detX p) = (Lprime κ' p).det := by
  rw [AlonTarsiConstants.detX, sigmaL, RingHom.map_det]
  rw [show (Lprime κ' p).det = ((Lprime κ' p).submatrix (Equiv.punitProd (Fin p)).symm
      (Equiv.punitProd (Fin p)).symm).det from (Matrix.det_submatrix_equiv_self _ _).symm]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply]

/-- The coefficients of the linear form `L'_(w.1, w.2)` in the last-row variables. -/
noncomputable def cL (w : Fin p × Fin p) : Row38 κ' p → MvPolynomial (Row38 κ' p × Row38 κ' p) ℤ :=
  Sum.elim (fun x => -((Zgen κ' p).toBlocks₁₁.adjugate * (Zgen κ' p).toBlocks₁₂) x ((), w.2))
    (fun j => if j = ((), w.2) then (Zgen κ' p).toBlocks₁₁.det else 0)

lemma sigmaL_X (w : Fin p × Fin p) :
    sigmaL (κ' := κ') (X w) = ∑ col : Row38 κ' p, X (Sum.inr ((), w.1), col) * cL w col := by
  classical
  have h1 : sigmaL (κ' := κ') (X w) = Lprime κ' p ((), w.1) ((), w.2) := by
    simp only [sigmaL, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  rw [h1, Lprime, Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_sum_type]
  simp only [cL, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, mul_neg,
    sum_neg_distrib]
  simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mvPolynomialX_apply]
  ring

/-- **Divisibility weighted by the last block row.** -/
theorem dvd_lastRow {s : ℕ} (hs : s ≤ (p - 1) * p) (N : Row38 κ' p × Row38 κ' p →₀ ℕ) :
    (p : ℤ) ^ B p p s ∣ (∏ v ∈ lastS κ' p, ((N v)! : ℤ)) * ((Zgen κ' p).det ^ s).coeff N := by
  classical
  have hσ : ∀ w n, Divided (lastS κ' p) (n ! : ℤ) (sigmaL (κ' := κ') (X w) ^ n) := by
    intro w n
    rw [sigmaL_X]
    exact divided_linear_pow _ _ (fun col _ => by simp [lastS]) _ n
  have hid : (Zgen κ' p).det * (Zgen κ' p).toBlocks₁₁.det ^ (p - 1) = (Lprime κ' p).det := by
    have := det_adj_schur (Zgen κ' p).toBlocks₁₁ (Zgen κ' p).toBlocks₁₂ (Zgen κ' p).toBlocks₂₁
      (Zgen κ' p).toBlocks₂₂ detA_ne_zero (by simpa using hp.out.one_lt.le)
    rw [Matrix.fromBlocks_toBlocks, Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_fin] at this
    exact this
  have hdiv : Divided (lastS κ' p) ((p : ℤ) ^ B p p s)
      ((Zgen κ' p).toBlocks₁₁.det ^ ((p - 1) * s) * (Zgen κ' p).det ^ s) := by
    intro N
    have := (claimA_gen hs (sigmaL (κ' := κ')) (lastS κ' p) hσ N).1
    rwa [map_pow, sigmaL_det, ← hid, mul_pow, ← pow_mul, mul_comm ((Zgen κ' p).det ^ s)] at this
  have hP : ∀ m ∈ ((Zgen κ' p).toBlocks₁₁.det ^ ((p - 1) * s)).support, ∀ v ∈ lastS κ' p, m v = 0 := by
    rw [toBlocks₁₁_Zgen, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← map_pow]
    exact rename_freeS
  exact divided_cancel (lastS κ' p) hP (map_detA_ne_zero _) _ hdiv N

end LastRow

end AlonTarsiFourP
