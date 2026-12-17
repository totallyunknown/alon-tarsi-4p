/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksStep

/-!
# Lemma 3.8 for any finite block index set

* `Gt s T`: the weighted coefficient `T! [Z^T] det(Z)^s` for tables indexed by any finite type, invariant under
  relabelling (`Gt_reindex`) and equal to `G_s` on `Fin n` (`G_eq_Gt`).
* `severalBlocks` (**Lemma 3.8**): for the block circulant table `M(m)` with seeds `m_(u,v)`, `u, v ∈ κ`, the number
  `G_s(M(m))` is divisible by `p^B(s)`, and the quotient is `m! [x^m] H_s(det_A x)` modulo `p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Gt

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The exponent of a table. -/
noncomputable def expT (T : Matrix ι ι ℕ) : ι × ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => T x.1 x.2

/-- `G_s` for tables indexed by a finite type. -/
noncomputable def Gt (s : ℕ) (T : Matrix ι ι ℕ) : ℤ :=
  (∏ x : ι × ι, ((T x.1 x.2)! : ℤ)) * ((Matrix.mvPolynomialX ι ι ℤ).det ^ s).coeff (expT T)

lemma rename_det_mvPolynomialX (e : ι ≃ ι') :
    rename (Prod.map e e) (Matrix.mvPolynomialX ι ι ℤ).det = (Matrix.mvPolynomialX ι' ι' ℤ).det := by
  rw [AlgHom.map_det]
  have : (rename (Prod.map e e)).mapMatrix (Matrix.mvPolynomialX ι ι ℤ) =
      (Matrix.mvPolynomialX ι' ι' ℤ).submatrix e e := Matrix.ext fun i j => by simp
  rw [this, Matrix.det_submatrix_equiv_self]

lemma Gt_reindex (s : ℕ) (e : ι ≃ ι') (T : Matrix ι' ι' ℕ) : Gt s (T.submatrix e e) = Gt s T := by
  have hinj : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
  have hexp : Finsupp.mapDomain (Prod.map e e) (expT (T.submatrix e e)) = expT T := by
    ext y
    obtain ⟨x, rfl⟩ := (e.prodCongr e).surjective y
    exact Finsupp.mapDomain_apply_of_injective hinj _ x
  rw [Gt, Gt, ← hexp, ← rename_det_mvPolynomialX e, ← map_pow, coeff_rename_mapDomain _ hinj]
  congr 1
  exact Fintype.prod_equiv (e.prodCongr e) _ _ fun x => rfl

lemma G_eq_Gt {n : ℕ} (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) : G s T = Gt s T := by
  rw [G_eq, Gt, Fintype.prod_prod_type]
  rfl

end Gt

section General

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The block circulant table `M(m)`, `M(m)_((u,i),(v,j)) = m_(u,v)(j - i)`. -/
def blockT (m : κ → κ → Fin p → ℕ) : Matrix (κ × Fin p) (κ × Fin p) ℕ := fun x y => m x.1 y.1 (y.2 - x.2)

/-- The matrix of seed variables over the group algebra. -/
noncomputable def xsG (κ : Type*) [Fintype κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] :
    Matrix κ κ (SA (MvPolynomial ((κ × κ) × Fin p) (ZMod p)) p) :=
  fun u v => seedOf fun e => X ((u, v), e)

/-- The exponent of the seed monomial `x^m`. -/
noncomputable def expoG (m : κ → κ → Fin p → ℕ) : (κ × κ) × Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun y => m y.1.1 y.1.2 y.2

variable {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The relabelling of the variables. -/
def relV (e : κ ≃ K38 κ') : GT p (K38 κ') (I38 κ' p) → (κ × κ) × Fin p
  | Sum.inl (v, k) => ((e.symm (Sum.inr ()), e.symm v), k)
  | Sum.inr ((u, v), k) => ((e.symm (Sum.inl u), e.symm v), k)

lemma relV_bijective (e : κ ≃ K38 κ') : Function.Bijective (relV (p := p) e) := by
  constructor
  · rintro (⟨v, k⟩ | ⟨⟨u, v⟩, k⟩) (⟨v', k'⟩ | ⟨⟨u', v'⟩, k'⟩) h <;> simp_all [relV]
  · rintro ⟨⟨a, b⟩, k⟩
    rcases ha : e a with u | ⟨⟩
    · refine ⟨Sum.inr ((u, e b), k), ?_⟩
      simp [relV, ← ha]
    · refine ⟨Sum.inl (e b, k), ?_⟩
      simp [relV, ← ha]

theorem severalBlocks_of_equiv {s : ℕ} (hs : s ≤ (p - 1) * p) (e : κ ≃ K38 κ') (m : κ → κ → Fin p → ℕ) :
    (p : ℤ) ^ B p p s ∣ Gt s (blockT m) ∧
    ((Gt s (blockT m) / (p : ℤ) ^ B p p s : ℤ) : ZMod p) =
      (∏ u, ∏ v, ∏ k, ((m u v k)! : ZMod p)) *
        (aeval (fun d => (xsG κ p).det.coeff d) (H p s)).coeff (expoG m) := by
  classical
  set m'' : K38 κ' → K38 κ' → Fin p → ℕ := fun u v => m (e.symm u) (e.symm v) with hm''
  obtain ⟨h1, h2⟩ := several38 hs m''
  set E : Row38 κ' p ≃ κ × Fin p := eqR.trans (e.symm.prodCongr (Equiv.refl _)) with hE
  have hT : Gt s ((blockT m).submatrix E E) =
      (∏ x, ((tab38 m'' x)! : ℤ)) * ((Zgen κ' p).det ^ s).coeff (tab38 m'') := rfl
  rw [Gt_reindex] at hT
  rw [hT]
  refine ⟨h1, ?_⟩
  rw [h2]
  have hfac : ∏ u, ∏ v, ∏ k, ((m'' u v k)! : ZMod p) = ∏ u, ∏ v, ∏ k, ((m u v k)! : ZMod p) := by
    refine Fintype.prod_equiv e.symm _ _ fun u => ?_
    exact Fintype.prod_equiv e.symm _ _ fun v => rfl
  rw [hfac]
  congr 1
  set f := relV (p := p) e
  have hinj := (relV_bijective (p := p) e).1
  have hexp : Finsupp.mapDomain f (nu38 m'') = expoG m := by
    ext y
    obtain ⟨x, rfl⟩ := (relV_bijective (p := p) e).2 y
    rw [Finsupp.mapDomain_apply_of_injective hinj]
    rcases x with ⟨v, k⟩ | ⟨⟨u, v⟩, k⟩ <;> rfl
  have hmat : ((xs38 (p := p) (κ' := κ')).map (AddMonoidAlgebra.mapRingHom (Fin p) (rename f).toRingHom)) =
      (xsG κ p).submatrix e.symm e.symm := by
    refine Matrix.ext fun u v => ?_
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rcases u with u | ⟨⟩ <;>
      simp [xsG, seedOf_coeff, f, relV]
  have hfun : ∀ d, rename f ((xs38 (p := p) (κ' := κ')).det.coeff d) = (xsG κ p).det.coeff d := by
    intro d
    have := congrArg (fun x => x.coeff d) (RingHom.map_det (AddMonoidAlgebra.mapRingHom (Fin p)
      (rename f).toRingHom) (xs38 (p := p) (κ' := κ')))
    simp only [AddMonoidAlgebra.coeff_mapRingHom, RingHom.mapMatrix_apply, hmat,
      Matrix.det_submatrix_equiv_self] at this
    exact this
  rw [← hexp, ← coeff_rename_mapDomain f hinj, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [show (fun i => rename f ((xs38 (p := p) (κ' := κ')).det.coeff i)) = fun d => (xsG κ p).det.coeff d from
    funext hfun]

/-- **Lemma 3.8.** For the block circulant table `M(m)` with seeds `m_(u,v)`, `u, v ∈ κ`, `p^B(s)` divides `G_s(M(m))`
and `G_s(M(m))/p^B(s) ≡ m! [x^m] H_s(det_A x) (mod p)`. -/
theorem severalBlocks [Nonempty κ] {s : ℕ} (hs : s ≤ (p - 1) * p) (m : κ → κ → Fin p → ℕ) :
    (p : ℤ) ^ B p p s ∣ Gt s (blockT m) ∧
    ((Gt s (blockT m) / (p : ℤ) ^ B p p s : ℤ) : ZMod p) =
      (∏ u, ∏ v, ∏ k, ((m u v k)! : ZMod p)) *
        (aeval (fun d => (xsG κ p).det.coeff d) (H p s)).coeff (expoG m) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty κ›
  exact severalBlocks_of_equiv hs
    ((Equiv.optionSubtypeNe u₀).symm.trans (Equiv.optionEquivSumPUnit _)) m

end General

end AlonTarsiFourP
