/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.RankOne

/-!
# Invariance of `F` under permutations of rows and columns

Permuting the upper rows of `(X ; Y)` and the columns of `X` and `Y` together changes `det(X ; Y)` by a sign and fixes
`Y^J`; for even `N` the polynomial `F = [Y^J] det(X ; Y)^N` is therefore invariant (`rename_Flow`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}

/-- The row permutation of `U ⊕ [k]` acting on the upper rows. -/
def rowPermIdx (πr : Equiv.Perm U) : Equiv.Perm (Idx U k) := Equiv.sumCongr πr (Equiv.refl _)

/-- The substitution that permutes the upper rows by `πr` and all columns by `τ`. -/
noncomputable def ThetaB (πr : Equiv.Perm U) (τ : Equiv.Perm (Idx U k)) : Slow U k →+* Slow U k :=
  (rename (Prod.map id τ) : Slow U k →ₐ[Rup U k] Slow U k).toRingHom.comp
    (MvPolynomial.map (rename (Prod.map πr τ) : Rup U k →ₐ[ℤ] Rup U k).toRingHom)

lemma Theta_Zmat (πr : Equiv.Perm U) (τ : Equiv.Perm (Idx U k)) :
    (ThetaB πr τ).mapMatrix (Zmat U k) = (Zmat U k).submatrix (rowPermIdx πr) τ := by
  ext r c
  rcases r with u | r
  · simp [ThetaB, Zmat, rowPermIdx]
  · simp [ThetaB, Zmat, rowPermIdx]

lemma Theta_det_pow (πr : Equiv.Perm U) (τ : Equiv.Perm (Idx U k)) {N : ℕ} (hN : Even N) :
    ThetaB πr τ ((Zmat U k).det ^ N) = (Zmat U k).det ^ N := by
  rw [map_pow, RingHom.map_det, Theta_Zmat]
  have : (Zmat U k).submatrix (rowPermIdx πr) τ = ((Zmat U k).submatrix (rowPermIdx πr) id).submatrix id τ := rfl
  rw [this, det_permute', det_permute, ← mul_assoc, mul_pow, mul_pow]
  obtain ⟨m, rfl⟩ := hN
  have h1 : ∀ s : ℤˣ, (((s : ℤ) : Slow U k)) ^ (m + m) = 1 := by
    intro s
    rcases Int.units_eq_one_or s with h | h <;> rw [h]
    · simp
    · rw [← two_mul, pow_mul]; norm_num
  rw [h1, h1, one_mul, one_mul]

lemma oneExp_mapDomain {σ : Type*} [Fintype σ] (e : σ ≃ σ) :
    (oneExp σ).mapDomain e = oneExp σ := by
  classical
  ext v
  rw [show v = e (e.symm v) by simp, Finsupp.mapDomain_apply_of_injective e.injective]
  simp [oneExp]

/-- **Invariance of `F`.** For even `|U| + k`, renaming the upper variables by a row permutation and a column
permutation fixes `F`. -/
theorem rename_Flow (πr : Equiv.Perm U) (τ : Equiv.Perm (Idx U k)) (hN : Even (Fintype.card U + k)) :
    rename (Prod.map πr τ) (Flow U k) = Flow U k := by
  classical
  have hinj : Function.Injective (Prod.map (id : Fin k → Fin k) τ) := Function.Injective.prodMap
    (fun a b h => h) τ.injective
  have key : ∀ P : Slow U k, ((ThetaB πr τ) P).coeff (oneExp (Fin k × Idx U k)) =
      rename (Prod.map πr τ) (P.coeff (oneExp (Fin k × Idx U k))) := by
    intro P
    simp only [ThetaB, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    conv_lhs => rw [← oneExp_mapDomain ((Equiv.refl (Fin k)).prodCongr τ)]
    rw [show ((Equiv.refl (Fin k)).prodCongr τ : Fin k × Idx U k → Fin k × Idx U k) = Prod.map id τ from rfl,
      coeff_rename_mapDomain _ hinj, coeff_map]
    rfl
  have h := key ((Zmat U k).det ^ (Fintype.card U + k))
  rw [Theta_det_pow πr τ hN] at h
  rw [Flow, ← h]

end AlonTarsiFourP
