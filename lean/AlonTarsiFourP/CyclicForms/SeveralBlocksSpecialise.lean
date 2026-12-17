/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksDivisibility

/-!
# Specialising the upper block rows to block circulants (Lemma 3.8)

The generic matrix `Z` of order `(|κ'| + 1)p` is specialised by `specV`: the upper block rows become block circulants
with untruncated seed variables `x'_((u,v),e)`, the last block row keeps its variables `Y_(a,(v,j))`. By the Schur
complement for block circulants (`det_schur_block`), the determinant of the specialisation is the determinant of the
`p × p` matrix `Y L''` with `L''` the block column of circulants with seeds `λ = (-adj_A(b) c ; det_A b)`
(`rename_specV_det`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The block index set `κ' ⊕ pt`, the last block being `pt`. -/
abbrev K38 (κ' : Type*) := κ' ⊕ Unit

/-- The seed variables of the upper block rows. -/
abbrev I38 (κ' : Type*) (p : ℕ) := (κ' × K38 κ') × Fin p

/-- The rows and columns, as blocks and positions. -/
def eqR : Row38 κ' p ≃ K38 κ' × Fin p := (Equiv.sumProdDistrib κ' Unit (Fin p)).symm

@[simp] lemma eqR_inl (u : κ') (i : Fin p) : eqR (Sum.inl (u, i)) = (Sum.inl u, i) := rfl
@[simp] lemma eqR_inr (a : Fin p) : eqR (κ' := κ') (Sum.inr ((), a)) = (Sum.inr (), a) := rfl

/-- The specialisation of the variables of the generic matrix. -/
def specV : Row38 κ' p × Row38 κ' p → GV p (K38 κ') (I38 κ' p)
  | (Sum.inl (u, i), c) => Sum.inr ((u, (eqR c).1), (eqR c).2 - i)
  | (Sum.inr (_, a), c) => Sum.inl (a, eqR c)

/-- A seed with prescribed values. -/
noncomputable def seedOf {R : Type*} [CommRing R] (f : Fin p → R) : SA R p := ∑ e, AddMonoidAlgebra.single e (f e)

lemma seedOf_coeff {R : Type*} [CommRing R] (f : Fin p → R) (k : Fin p) : (seedOf f).coeff k = f k := by
  classical
  rw [seedOf, AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [sum_ite_eq']; simp

/-- The seeds of the upper block rows. -/
noncomputable def seedU (u : κ') (v : K38 κ') : SA (MvPolynomial (I38 κ' p) ℤ) p :=
  seedOf fun e => X ((u, v), e)

/-- The seed matrix `b` of the square upper part. -/
noncomputable def b0 : Matrix κ' κ' (SA (MvPolynomial (I38 κ' p) ℤ) p) := fun u u' => seedU u (Sum.inl u')

/-- The seed column `c` of the upper part. -/
noncomputable def c0 : Matrix κ' Unit (SA (MvPolynomial (I38 κ' p) ℤ) p) := fun u _ => seedU u (Sum.inr ())

/-- The seeds `λ = (-adj_A(b) c ; det_A b)` of `L''`. -/
noncomputable def lamS : K38 κ' → SA (MvPolynomial (I38 κ' p) ℤ) p :=
  Sum.elim (fun u => -∑ w, (b0 (p := p) (κ' := κ')).adjugate u w * seedU w (Sum.inr ()))
    fun _ => (b0 (p := p) (κ' := κ')).det

/-- The inclusion of the seed variables. -/
noncomputable def rhoI : SA (MvPolynomial (I38 κ' p) ℤ) p →+* SA (MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ) p :=
  AddMonoidAlgebra.mapRingHom (Fin p) (rename Sum.inr).toRingHom

lemma rhoI_coeff (x : SA (MvPolynomial (I38 κ' p) ℤ) p) (k : Fin p) :
    (rhoI x).coeff k = rename Sum.inr (x.coeff k) := by
  simp [rhoI]

/-- The substitution `W_(a,j) ↦ (Y L'')_(a,j) = ∑_(v,j') Y_(a,(v,j')) λ_v(j - j')`. -/
noncomputable def sigma38 : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ :=
  (aeval fun w : Fin p × Fin p => ∑ x : K38 κ' × Fin p,
    (X (Sum.inl (w.1, x)) : MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ) *
      rename Sum.inr ((lamS (p := p) (κ' := κ') x.1).coeff (w.2 - x.2)) :
    MvPolynomial (Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ).toRingHom

lemma sigma38_X (w : Fin p × Fin p) :
    sigma38 (κ' := κ') (X w) = ∑ x : K38 κ' × Fin p,
      (X (Sum.inl (w.1, x)) : MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ) *
        rename Sum.inr ((lamS (p := p) (κ' := κ') x.1).coeff (w.2 - x.2)) := by
  simp [sigma38]

lemma circR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : SA R p) :
    (circR x).map f = circR (AddMonoidAlgebra.mapRingHom (Fin p) f x) := by
  ext i j; simp [circR_apply]

/-- The circulant determinant of `det_A b` does not vanish. -/
lemma circR_det_ne_zero : (circR (rhoI (b0 (p := p) (κ' := κ')).det)).det ≠ 0 := by
  classical
  set pt : GV p (K38 κ') (I38 κ' p) → ℤ := fun v => match v with
    | Sum.inl _ => 0
    | Sum.inr ((u, v), e) => if v = Sum.inl u ∧ e = 0 then 1 else 0 with hpt
  set ev : MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ →+* ℤ := eval pt
  intro h
  have h1 := congrArg ev h
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, circR_map, RingHom.map_det] at h1
  have hb : ((b0 (p := p) (κ' := κ')).map rhoI).map (AddMonoidAlgebra.mapRingHom (Fin p) ev) = 1 := by
    ext u u' k
    simp only [Matrix.map_apply, b0, seedU, AddMonoidAlgebra.coeff_mapRingHom, rhoI_coeff, seedOf_coeff,
      rename_X, ev, eval_X, hpt, Sum.inl.injEq]
    rw [Matrix.one_apply]
    by_cases hu : u = u'
    · subst hu
      rw [if_pos rfl, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · rw [if_neg hu]
      simp [Ne.symm hu]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hb] at h1
  simp at h1

/-- **The specialised determinant**: `det(spec Z) = det(Y L'')`. -/
theorem rename_specV_det :
    rename (specV (κ' := κ') (p := p)) (Zgen κ' p).det = sigma38 (κ' := κ') (AlonTarsiConstants.detX p) := by
  classical
  set b := (b0 (p := p) (κ' := κ')).map rhoI with hb
  set c := (c0 (p := p) (κ' := κ')).map rhoI with hc
  set Y1 : Matrix (Unit × Fin p) (κ' × Fin p) (MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ) :=
    fun r c => X (Sum.inl (r.2, (Sum.inl c.1, c.2))) with hY1
  set Y2 : Matrix (Unit × Fin p) (Unit × Fin p) (MvPolynomial (GV p (K38 κ') (I38 κ' p)) ℤ) :=
    fun r c => X (Sum.inl (r.2, (Sum.inr (), c.2))) with hY2
  have hZ : (rename (specV (κ' := κ') (p := p))).mapMatrix (Zgen κ' p) =
      Matrix.fromBlocks (blockM b) (blockM c) Y1 Y2 := by
    ext r c'
    rcases r with ⟨u, i⟩ | ⟨⟨⟩, a⟩ <;> rcases c' with ⟨v, j⟩ | ⟨⟨⟩, j⟩ <;>
      simp [Matrix.fromBlocks, blockM_apply, hb, hc, b0, c0, seedU, rhoI_coeff, seedOf_coeff, specV, hY1, hY2]
  have hdb : b.det = rhoI (b0 (p := p) (κ' := κ')).det := by rw [hb, RingHom.map_det]; rfl
  have hd : (circR b.det).det ≠ 0 := by rw [hdb]; exact circR_det_ne_zero
  rw [AlgHom.map_det, hZ, det_schur_block _ _ _ _ hd, AlonTarsiConstants.detX, RingHom.map_det]
  rw [← Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin p)).symm]
  congr 1
  refine Matrix.ext fun a j => ?_
  have hA : ∀ u w, b.adjugate u w = rhoI ((b0 (p := p) (κ' := κ')).adjugate u w) := fun u w => by
    have := congrFun (congrFun (RingHom.map_adjugate rhoI (b0 (p := p) (κ' := κ'))) u) w
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [hb, ← this]
  have hadj : -(b.adjugate * c) = Matrix.of fun u _ => rhoI (lamS (p := p) (Sum.inl u)) := by
    refine Matrix.ext fun u v => ?_
    rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, lamS, Sum.elim_inl, map_neg, map_sum]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [map_mul, hc, Matrix.map_apply, hA]
    rfl
  rw [hadj, hdb, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Equiv.punitProd_symm_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, sigma38_X, Fintype.sum_prod_type,
    Fintype.sum_sum_type, blockM_apply, hY1, hY2, rhoI_coeff, Matrix.of_apply, lamS, Sum.elim_inl, Sum.elim_inr,
    Fintype.univ_punit, sum_singleton]

end AlonTarsiFourP
