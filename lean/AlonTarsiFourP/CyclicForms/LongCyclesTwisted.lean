/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Windings

/-!
# Specialising the seed matrix to the twisted cyclic matrix (Cor. 3.9)

For `c ≥ p`, the substitution `specL` keeps the seed variable `x_((i,i'),k)` of `M(m')` iff `st(i,i',k) = j < p`, and
sends it to `y_(i,j)`. It maps the seed matrix `x` to the image `Y` of the twisted cyclic matrix `Z_c(t)` with `t`
the generator of the group algebra (`specL_xsG`), so `det_A Y` has the coefficients `z_d` (`specL_det_coeff`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {c w : ℕ} [NeZero c]

/-- The surviving variables. -/
def SL : Set ((Fin c × Fin c) × Fin p) := {v | stc v.1.1 v.1.2 v.2 < w + 1}

instance : DecidablePred (· ∈ SL (p := p) (c := c) (w := w)) := fun v => by unfold SL; infer_instance

/-- Their images `y_(i, st)`. -/
def fL (v : (Fin c × Fin c) × Fin p) : Fin c × Fin (w + 1) :=
  (v.1.1, ⟨stc v.1.1 v.1.2 v.2 % (w + 1), Nat.mod_lt _ (Nat.succ_pos w)⟩)

/-- The partial specialisation. -/
noncomputable def specL :
    MvPolynomial ((Fin c × Fin c) × Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin c × Fin (w + 1)) (ZMod p) :=
  aeval fun v => if v ∈ SL (p := p) (c := c) (w := w) then X (fL v) else 0

lemma injOn_fL (hw1 : w + 1 = p) (hpc : p ≤ c) :
    Set.InjOn (fL (c := c) (w := w) (p := p)) (SL (p := p) (c := c) (w := w)) := by
  rintro ⟨⟨i₁, i₁'⟩, k₁⟩ h₁ ⟨⟨i₂, i₂'⟩, k₂⟩ h₂ h
  simp only [SL, Set.mem_setOf_eq] at h₁ h₂
  simp only [fL, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h
  have e1 := (stc_eq_iff hpc i₁ i₁' k₁ _ (by omega)).1 rfl
  have e2 := (stc_eq_iff hpc i₁ i₂' k₂ _ (by omega)).1 h.symm
  exact Prod.ext (Prod.ext rfl (Fin.ext (e1.1.trans e2.1.symm))) (Fin.ext (e1.2.trans e2.2.symm))

/-- The evaluation `t ↦` the generator of the group algebra. -/
noncomputable def evH :
    Polynomial (RX c w) →+* SA (MvPolynomial (Fin c × Fin (w + 1)) (ZMod p)) p :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.singleZeroRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))))
    (AddMonoidAlgebra.single 1 1)

lemma wrapN_eq_div (hw : w < c) (i : Fin c) (j : Fin (w + 1)) : wrapN i j = (i.val + j.val) / c := by
  have := i.isLt
  have := j.isLt
  simp only [wrapN]
  split_ifs with h
  · symm; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact (Nat.div_eq_of_lt (by omega)).symm

lemma stc_stp (hw1 : w + 1 = p) (hpc : p ≤ c) (i : Fin c) (j : Fin (w + 1)) (k : Fin p) :
    stc i (i + stp j) k = j.val ↔ k.val = wrapN i j := by
  rw [stc_eq_iff hpc i (i + stp j) k j.val (by omega), Fin.val_add, val_stp (by omega), wrapN_eq_div (by omega)]
  simp

lemma val_nsmul_one_p {e : ℕ} (he : e < p) : (e • (1 : Fin p)).val = e := by
  rw [val_nsmul_one, Nat.mod_eq_of_lt he]

lemma wrapN_lt (i : Fin c) (j : Fin (w + 1)) : wrapN i j < p := by
  have := hp.out.two_le
  simp only [wrapN]; split_ifs <;> omega

/-- **`specL(x) = Y`**: the specialised seed matrix is the image of `Z_c(t)`. -/
theorem specL_xsG (hw1 : w + 1 = p) (hpc : p ≤ c) :
    (xsG (Fin c) p).map (AddMonoidAlgebra.mapRingHom (Fin p) (specL (p := p) (c := c) (w := w)).toRingHom) =
      (Zt c w).map (evH (p := p)) := by
  classical
  refine Matrix.ext fun i i' => ?_
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  simp only [Matrix.map_apply, xsG, AddMonoidAlgebra.coeff_mapRingHom, seedOf_coeff, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, specL, aeval_X, Zt, map_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ j : Fin (w + 1), ((evH (p := p) (c := c) (w := w))
      (if i' = i + stp j then Polynomial.C (X (i, j)) * Polynomial.X ^ wrapN i j else 0)).coeff k =
      if stc i i' k = j.val then X (i, j) else 0 := by
    intro j
    by_cases hc : i' = i + stp j
    · rw [if_pos hc, evH, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
        RingHom.comp_apply, map_X,
        show (AddMonoidAlgebra.singleZeroRingHom (X (i, j)) : SA (MvPolynomial (Fin c × Fin (w + 1)) (ZMod p)) p) =
          AddMonoidAlgebra.single 0 (X (i, j)) from rfl, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, zero_add, one_pow, mul_one, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, hc]
      simp only [stc_stp hw1 hpc, Fin.ext_iff, val_nsmul_one_p (wrapN_lt i j)]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    · rw [if_neg hc, map_zero]
      rw [if_neg]
      · rfl
      intro h
      apply hc
      have := (stc_eq_iff hpc i i' k j.val (by omega)).1 h
      apply Fin.ext
      rw [Fin.val_add, val_stp (by omega), this.1]
  simp only [hterm]
  by_cases hS : stc i i' k < w + 1
  · rw [if_pos (show ((i, i'), k) ∈ SL (p := p) (c := c) (w := w) from hS), Fintype.sum_eq_single ⟨_, hS⟩]
    · rw [if_pos rfl]
      simp only [fL, Nat.mod_eq_of_lt hS]
    · intro x hx
      rw [if_neg]
      intro h
      exact hx (Fin.ext h.symm)
  · rw [if_neg (show ((i, i'), k) ∉ SL (p := p) (c := c) (w := w) from hS)]
    refine (sum_eq_zero fun x _ => ?_).symm
    rw [if_neg]
    intro h
    exact hS (h ▸ x.isLt)

lemma evH_coeff (hw1 : w + 1 = p) (hw : w < c) (P : Polynomial (RX c w)) (hP : P.natDegree ≤ w) (d : Fin p) :
    ((evH (p := p) (c := c) (w := w)) P).coeff d = MvPolynomial.map (Int.castRingHom (ZMod p)) (P.coeff d.val) := by
  classical
  rw [evH, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (show P.natDegree < p by omega),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have : ∀ i ∈ range p, ((AddMonoidAlgebra.singleZeroRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))))
      (P.coeff i) * AddMonoidAlgebra.single (1 : Fin p) (1 : MvPolynomial (Fin c × Fin (w + 1)) (ZMod p)) ^ i).coeff d =
      if i = d.val then MvPolynomial.map (Int.castRingHom (ZMod p)) (P.coeff i) else 0 := by
    intro i hi
    rw [RingHom.comp_apply,
      show (AddMonoidAlgebra.singleZeroRingHom (MvPolynomial.map (Int.castRingHom (ZMod p)) (P.coeff i)) :
        SA (MvPolynomial (Fin c × Fin (w + 1)) (ZMod p)) p) =
          AddMonoidAlgebra.single 0 (MvPolynomial.map (Int.castRingHom (ZMod p)) (P.coeff i)) from rfl,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, zero_add, one_pow, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hi' : i < p := mem_range.1 hi
    congr 1
    apply propext
    rw [Fin.ext_iff, val_nsmul_one_p hi']
  rw [sum_congr rfl this, sum_ite_eq']
  rw [if_pos (mem_range.2 d.isLt)]

/-- **The coefficients of `det_A Y`** are the windings `z_d`. -/
theorem specL_det_coeff (hw1 : w + 1 = p) (hpc : p ≤ c) (d : Fin p) :
    specL (p := p) (c := c) (w := w) ((xsG (Fin c) p).det.coeff d) = zN c w p d.val := by
  have h1 := congrArg Matrix.det (specL_xsG (p := p) (c := c) (w := w) hw1 hpc)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
  have h2 := congrArg (fun x => x.coeff d) h1
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [h2, evH_coeff hw1 (by omega) _ (natDegree_det_Zt_le (by omega)), zN]

end AlonTarsiFourP
