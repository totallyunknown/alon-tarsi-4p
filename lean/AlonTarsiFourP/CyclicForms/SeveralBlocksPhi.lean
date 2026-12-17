/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksCofactors

/-!
# The map `Φ` on the specialised form (Lemma 3.8)

`kap38` is the reduction modulo `p` of the substitution `W ↦ Y L''`. It is rotation equivariant, and
`Φ(kap38(𝒢_s)) = H_s(ψ)` with `ψ_d = ∑_(v,e) y_(v,e) λ_v(d-e)^p` (`GPhi_kap38_Gform`). After the partial
Frobenius `pexp` this is `H_s(ψ')`, `ψ'_d = ∑ y_(v,e) λ_v(d-e)`, and `ψ'` is the determinant over the group algebra of
the full seed matrix `xs` by the cofactor expansion along the last block row (`psi'_eq_det`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The reductions `λ_v(k) mod p`. -/
noncomputable def cbar (v : K38 κ') (k : Fin p) : MvPolynomial (I38 κ' p) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) ((lamS (p := p) (κ' := κ') v).coeff k)

/-- The reduction modulo `p` of `W ↦ Y L''`, as an algebra homomorphism. -/
noncomputable def kap38 :
    MvPolynomial (Fin p × Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (GV p (K38 κ') (I38 κ' p)) (ZMod p) :=
  aeval fun w => MvPolynomial.map (Int.castRingHom (ZMod p)) (sigma38 (κ' := κ') (X w))

lemma kap38_eq (F : MvPolynomial (Fin p × Fin p) (ZMod p)) : kap38 (κ' := κ') F = substP sigma38 F := by
  rw [kap38, aeval_def, MvPolynomial.algebraMap_eq]; rfl

lemma kap38_X (w : Fin p × Fin p) :
    kap38 (κ' := κ') (X w) = ∑ x : K38 κ' × Fin p,
      (X (Sum.inl (w.1, x)) : MvPolynomial (GV p (K38 κ') (I38 κ' p)) (ZMod p)) *
        rename Sum.inr (cbar x.1 (w.2 - x.2)) := by
  rw [kap38, aeval_X, sigma38_X, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, map_X, map_rename, cbar]

lemma kap38_rotY (g : Fin p) (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    kap38 (κ' := κ') (rename (rotY g) F) = rename (GrotV g) (kap38 F) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, rename_X, kap38_X, map_sum, map_mul, rename_rename]
  refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight g)) _ _ fun ⟨v, e⟩ => ?_
  have hc : (GrotV g ∘ Sum.inr : I38 κ' p → GV p (K38 κ') (I38 κ' p)) = Sum.inr := funext fun _ => rfl
  simp only [rotY, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.subRight_apply, GrotV, hc,
    sub_add_cancel]
  congr 2; abel

/-- The arguments `ψ_d = ∑_(v,e) y_(v,e) λ_v(d-e)^p`. -/
noncomputable def psi38 (d : Fin p) : MvPolynomial (GT p (K38 κ') (I38 κ' p)) (ZMod p) :=
  ∑ x : K38 κ' × Fin p, X (Sum.inl x) * rename Sum.inr (cbar x.1 (d - x.2) ^ p)

/-- The arguments `ψ'_d = ∑_(v,e) y_(v,e) λ_v(d-e)`. -/
noncomputable def psi38' (d : Fin p) : MvPolynomial (GT p (K38 κ') (I38 κ' p)) (ZMod p) :=
  ∑ x : K38 κ' × Fin p, X (Sum.inl x) * rename Sum.inr (cbar x.1 (d - x.2))

lemma GPhi_kap38_Qd (d : Fin p) : GPhi (kap38 (κ' := κ') (Qd d)) = psi38 d := by
  rw [Qd, map_prod]
  have : ∀ a : Fin p, kap38 (κ' := κ') (X (a, a + d)) = ∑ x : K38 κ' × Fin p,
      (X (Sum.inl (a, (x.1, a + x.2))) : MvPolynomial (GV p (K38 κ') (I38 κ' p)) (ZMod p)) *
        rename Sum.inr (cbar x.1 (d - x.2)) := by
    intro a
    rw [kap38_X]
    refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight a)) _ _ fun ⟨v, e⟩ => ?_
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.subRight_apply, add_sub_cancel]
    congr 2; abel
  simp only [this]
  rw [GPhi_prod_linear, psi38]

/-- **`Φ(kap38(𝒢_s)) = H_s(ψ)`.** -/
theorem GPhi_kap38_Gform (s : ℕ) : GPhi (kap38 (κ' := κ') (Gform p s)) = aeval psi38 (H p s) :=
  GPhi_kappa_Gform kap38 kap38_rotY s psi38 GPhi_kap38_Qd

lemma aeval_psi38 (F : MvPolynomial (Fin p) (ZMod p)) :
    aeval (psi38 (κ' := κ')) F = pexp p (aeval psi38' F) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun d => ?_
  rw [aeval_X, AlgHom.comp_apply, aeval_X, psi38, psi38', map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, pexp_X_inl, pexp_rename_inr]

section SeedMatrix

/-- The full seed matrix in the target variables: the upper seeds `x'` and the last row `y`. -/
noncomputable def xs38 : Matrix (K38 κ') (K38 κ') (SA (MvPolynomial (GT p (K38 κ') (I38 κ' p)) (ZMod p)) p) :=
  fun i v => Sum.elim (fun u => seedOf fun e => X (Sum.inr ((u, v), e))) (fun _ => seedOf fun e => X (Sum.inl (v, e))) i

@[simp] lemma xs38_inl (u : κ') (v : K38 κ') :
    xs38 (p := p) (Sum.inl u) v = seedOf fun e => X (Sum.inr ((u, v), e)) := rfl
@[simp] lemma xs38_inr (t : Unit) (v : K38 κ') :
    xs38 (p := p) (κ' := κ') (Sum.inr t) v = seedOf fun e => X (Sum.inl (v, e)) := rfl

/-- The inclusion `ℤ[x'] → 𝔽_p[y, x']` on the group algebras. -/
noncomputable def rhoP :
    SA (MvPolynomial (I38 κ' p) ℤ) p →+* SA (MvPolynomial (GT p (K38 κ') (I38 κ' p)) (ZMod p)) p :=
  AddMonoidAlgebra.mapRingHom (Fin p)
    ((rename Sum.inr).toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))))

lemma rhoP_coeff (z : SA (MvPolynomial (I38 κ' p) ℤ) p) (k : Fin p) :
    (rhoP z).coeff k = rename Sum.inr (MvPolynomial.map (Int.castRingHom (ZMod p)) (z.coeff k)) := by
  simp [rhoP]

lemma coeff_mul_SA {R : Type*} [CommRing R] (x y : SA R p) (d : Fin p) :
    (x * y).coeff d = ∑ e, x.coeff e * y.coeff (d - e) := by
  have := congrFun (congrFun (map_mul (circR (p := p) (R := R)) x y) 0) d
  rw [Matrix.mul_apply] at this
  simpa [circR_apply] using this

/-- **The cofactor expansion along the last block row**: `det_A xs = ∑_v y_v λ_v`. -/
theorem det_xs38 : (xs38 (p := p) (κ' := κ')).det =
    ∑ v, xs38 (Sum.inr ()) v * rhoP (lamS (p := p) (κ' := κ') v) := by
  classical
  have hx : (xs38 (p := p) (κ' := κ')).toBlocks₁₁ = (b0 (p := p) (κ' := κ')).map rhoP := by
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, xs38_inl, Matrix.map_apply, b0, seedU]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [rhoP_coeff, seedOf_coeff, seedOf_coeff, map_X, rename_X]
  have hc : ∀ j, xs38 (p := p) (κ' := κ') (Sum.inl j) (Sum.inr ()) = rhoP (c0 j ()) := by
    intro j
    simp only [xs38_inl, c0, seedU]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [rhoP_coeff, seedOf_coeff, seedOf_coeff, map_X, rename_X]
  rw [det_sum_unit, hx, Fintype.sum_sum_type, Fintype.univ_unit, sum_singleton]
  simp only [hc]
  have hdet : ((b0 (p := p) (κ' := κ')).map rhoP).det = rhoP (b0 (p := p) (κ' := κ')).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hadj : ∀ i j, ((b0 (p := p) (κ' := κ')).map rhoP).adjugate i j =
      rhoP ((b0 (p := p) (κ' := κ')).adjugate i j) := fun i j => by
    have := congrFun (congrFun (RingHom.map_adjugate rhoP (b0 (p := p) (κ' := κ'))) i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [← this]
  rw [hdet]
  simp only [hadj, lamS, Sum.elim_inl, Sum.elim_inr, map_neg, map_sum, map_mul, c0]
  rw [sub_eq_add_neg, add_comm, mul_comm (rhoP _)]
  refine congrArg (· + _) ?_
  simp only [mul_neg, mul_sum, sum_neg_distrib, mul_assoc]

lemma psi38'_eq_det (d : Fin p) : psi38' (κ' := κ') d = (xs38 (p := p) (κ' := κ')).det.coeff d := by
  rw [det_xs38, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, psi38', Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [coeff_mul_SA]
  refine sum_congr rfl fun e _ => ?_
  rw [rhoP_coeff, cbar]
  congr 1
  rcases v with u | ⟨⟩ <;> simp [seedOf_coeff]

end SeedMatrix

end AlonTarsiFourP
