/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The determinant of a rank-one perturbation

`det(A + c u v^T) = det A + c ∑_r u_r det(A with row r replaced by v)` (`det_add_smul_vecMulVec`): by
multilinearity in the rows, every term with two rows proportional to `v` vanishes.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem det_add_smul_vecMulVec (A : Matrix n n R) (c : R) (u v : n → R) :
    (A + c • vecMulVec u v).det = A.det + c * ∑ r, u r * (A.updateRow r v).det := by
  classical
  have hrows : (A + c • vecMulVec u v) = Matrix.of fun r => A r + (c * u r) • v := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [hrows]
  set f := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  have hexp := f.toMultilinearMap.map_add_univ (fun r => A r) (fun r => (c * u r) • v)
  change f (fun r => A r + (c * u r) • v) = _
  rw [show (fun r => A r + (c * u r) • v) = (fun r => A r) + (fun r => (c * u r) • v) from rfl]
  change f.toMultilinearMap _ = _
  rw [hexp]
  -- each term
  have hterm : ∀ s : Finset n, f.toMultilinearMap (s.piecewise (fun r => A r) (fun r => (c * u r) • v)) =
      (∏ r ∈ univ \ s, (c * u r)) * f (sᶜ.piecewise (fun _ => v) (fun r => A r)) := by
    intro s
    have h1 : s.piecewise (fun r => A r) (fun r => (c * u r) • v) =
        sᶜ.piecewise (fun r => (c * u r) • (sᶜ.piecewise (fun _ => v) (fun r => A r)) r)
          (sᶜ.piecewise (fun _ => v) (fun r => A r)) := by
      funext r
      by_cases hr : r ∈ s
      · simp [Finset.piecewise, hr]
      · simp [Finset.piecewise, hr]
    rw [h1, f.toMultilinearMap.map_piecewise_smul, smul_eq_mul, Finset.compl_eq_univ_sdiff]
    rfl
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (Function.Involutive.toPerm (compl : Finset n → Finset n) compl_involutive)
    (fun t => (∏ r ∈ t, (c * u r)) * f (t.piecewise (fun _ => v) (fun r => A r))) _ (fun t => by
      simp only [Function.Involutive.coe_toPerm, ← Finset.compl_eq_univ_sdiff, compl_compl]
      congr 2
      funext r
      simp only [Finset.piecewise, Finset.mem_compl, not_not])]
  set g : Finset n → R := fun t => (∏ r ∈ t, (c * u r)) * f (t.piecewise (fun _ => v) (fun r => A r))
  have hz : ∀ t : Finset n, 2 ≤ t.card → g t = 0 := by
    intro t ht
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
    simp only [g]
    rw [f.map_eq_zero_of_eq _ (show t.piecewise (fun _ => v) (fun r => A r) r1 =
      t.piecewise (fun _ => v) (fun r => A r) r2 by simp [Finset.piecewise, hr1, hr2]) hne, mul_zero]
  have hset : (univ : Finset (Finset n)).filter (fun t => t.card ≤ 1) = insert ∅ (univ.image fun r => {r}) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h
      rcases Nat.lt_or_ge t.card 1 with h0 | h1
      · left; exact Finset.card_eq_zero.mp (by omega)
      · right
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
        exact ⟨r, hr.symm⟩
    · rintro (rfl | ⟨r, rfl⟩) <;> simp
  rw [← Finset.sum_filter_of_ne (p := fun t : Finset n => t.card ≤ 1) (fun t _ ht => by
    by_contra h; exact ht (hz t (by omega))), hset, Finset.sum_insert (by simp),
    Finset.sum_image (fun r _ r' _ h => Finset.singleton_injective h)]
  simp only [g, Finset.prod_empty, one_mul, Finset.piecewise_empty, Finset.prod_singleton, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.piecewise_singleton, mul_assoc]
  rfl

end AlonTarsiFourP
