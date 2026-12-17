/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.FrobeniusSecondStep

/-!
# Translation invariance of `a_m(L)` for block circulant `L`

* `aCoef_perm`: if `L_(ρ c, σ j) = L_(c, j)` for permutations `ρ` of the rows and `σ` of the columns, then
  `a_(t ∘ σ⁻¹)(L) = a_t(L)`.
* `transInv_aCoef_Lc`: the coefficients `a_m(L)` of the block column `L = (C(ℓ_j))_j` are invariant under translation
  of `m`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

lemma aCoef_perm {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {k : ℕ} (L : I → Fin k → R)
    (ρ : Equiv.Perm I) (σ : Equiv.Perm (Fin k)) (hL : ∀ c j, L (ρ c) (σ j) = L c j) (t : Fin k → ℕ) :
    aCoef L (fun j => t (σ.symm j)) = aCoef L t := by
  classical
  set P : MvPolynomial (Fin k) R := ∏ c, ∑ j, C (L c j) * X j
  have hP : rename σ P = P := by
    simp only [P, map_prod, map_sum, map_mul, rename_C, rename_X]
    set Q : I → MvPolynomial (Fin k) R := fun c => ∑ j, C (L c j) * X j
    have hc : ∀ c, ∑ j, C (L c j) * X (σ j) = Q (ρ c) := by
      intro c
      rw [Finset.sum_congr rfl fun j _ => by rw [← hL c j]]
      exact Equiv.sum_comp σ (fun j => C (L (ρ c) j) * X j)
    rw [Finset.prod_congr rfl fun c _ => hc c]
    exact Equiv.prod_comp ρ Q
  have h := coeff_rename_mapDomain σ σ.injective P (Finsupp.equivFunOnFinite.symm t)
  rw [hP] at h
  have hmd : (Finsupp.equivFunOnFinite.symm t).mapDomain σ = Finsupp.equivFunOnFinite.symm fun j => t (σ.symm j) := by
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  rw [aCoef, aCoef, ← hmd]
  exact h

variable {d' p : ℕ} [hp : Fact p.Prime]

/-- The rotation of the column positions inside the column blocks by `a`. -/
def rotIdx (a : Fin p) : Equiv.Perm (Idx (UB d' p) p) :=
  Equiv.sumCongr (Equiv.prodCongrRight fun _ => Equiv.addRight a) (Equiv.addRight a)

lemma colBlock_rotIdx (a : Fin p) (c : Idx (UB d' p) p) : colBlock (rotIdx a c) = colBlock c := by
  rcases c with ⟨j, s⟩ | s <;> rfl

lemma colPos_rotIdx (a : Fin p) (c : Idx (UB d' p) p) : colPos (rotIdx a c) = colPos c + a := by
  rcases c with ⟨j, s⟩ | s <;> rfl

lemma Lc_rot (a : Fin p) (c : Idx (UB d' p) p) (j : Fin p) : Lc d' p (rotIdx a c) (j + a) = Lc d' p c j := by
  simp only [Lc, colBlock_rotIdx, colPos_rotIdx]
  set M := ellA d' p (colBlock c)
  rw [circ_apply_eq M.2, circ_apply_eq M.2 (colPos c)]
  congr 1; abel

theorem transInv_aCoef_Lc : TransInv (aCoef (Lc d' p)) := by
  intro m τ
  set a : Fin p := (ZMod.finEquiv p).symm (-τ)
  have h := aCoef_perm (Lc d' p) (rotIdx a) (Equiv.addRight a) (fun c j => Lc_rot a c j) m
  rw [← h]
  congr 1
  funext c
  congr 1
  rw [shiftFin_eq_add]
  simp only [Equiv.coe_addRight, Equiv.symm_apply_eq, Equiv.addRight_symm, a]
  rw [map_neg]
  abel

end AlonTarsiFourP
