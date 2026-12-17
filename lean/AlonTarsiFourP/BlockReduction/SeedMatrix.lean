/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.StepOneRow

/-!
# The `d × d` matrix of seeds

The rows of a `d × d` matrix `M` of seeds are arranged as follows: row `1` is the further row of Step 1, row `0` is the
first upper row block, and the rows `2, …, d-1` are the other upper row blocks (`xrowInv`). For seed variables
`SeedQ` on all `d^2` positions, `σZ` is the seed of `det M` over the ring of circulants.

* `evS S`: the evaluation of row `1` at the binary row `S` (a subset of the `n` columns) and of the other rows at the
  upper seed variables.
* `evS_sigmaZ`: `evS S (σZ) = -σ_S` (Laplace expansion along row `1`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {d' p : ℕ} [hp : Fact p.Prime]

variable (d' p) in
/-- The seed variables on all `d^2` positions. -/
abbrev SeedQ := MvPolynomial ((Fin (d' + 1) × Fin (d' + 1)) × Fin p) (ZMod p)

/-- The entrywise image of a circulant under a ring homomorphism. -/
def circMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : CircA p A →+* CircA p B where
  toFun M := ⟨M.1.map f, fun r c => by simp [M.2 r c]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' M N := Subtype.ext (by simp [Matrix.map_mul])
  map_zero' := Subtype.ext (by simp)
  map_add' M N := Subtype.ext (by simp [Matrix.map_add])

@[simp] lemma circMap_apply {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (M : CircA p A) (r c : Fin p) :
    (circMap f M).1 r c = f (M.1 r c) := rfl

variable (d' p) in
/-- The matrix of seeds of variables. -/
noncomputable def Zq : Matrix (Fin (d' + 1)) (Fin (d' + 1)) (CircA p (SeedQ d' p)) :=
  fun r j => circOf fun t => X ((r, j), t)

variable (d' p) in
/-- The seed of `det M`. -/
noncomputable def sigmaZ (t : Fin p) : SeedQ d' p := (Zq d' p).det.1 0 t

/-- The upper row block of a row `r ≠ 1`. -/
def xrowInv (hd : 1 ≤ d') (r : Fin (d' + 1)) : Fin d' := ⟨if (r : ℕ) = 0 then 0 else (r : ℕ) - 1, by
  have := r.isLt; split_ifs <;> omega⟩

lemma succAbove_one_xrowInv (hd : 1 ≤ d') {r : Fin (d' + 1)} (hr : r ≠ 1) :
    (1 : Fin (d' + 1)).succAbove (xrowInv hd r) = r := by
  have h1 : ((1 : Fin (d' + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hr' : (r : ℕ) ≠ 1 := fun h => hr (Fin.ext (by rw [h, h1]))
  ext
  rw [Fin.succAbove]
  split_ifs with h
  · simp only [Fin.lt_def, Fin.coe_castSucc, xrowInv, h1] at h ⊢
    split_ifs at h ⊢ <;> omega
  · simp only [Fin.lt_def, Fin.coe_castSucc, xrowInv, h1, Fin.val_succ] at h ⊢
    split_ifs at h ⊢ <;> omega

lemma xrowInv_succAbove_one (hd : 1 ≤ d') (i : Fin d') : xrowInv hd ((1 : Fin (d' + 1)).succAbove i) = i := by
  have h1 : ((1 : Fin (d' + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  ext
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · have hs : (1 : Fin (d' + 1)).succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.coe_castSucc, h1, h]; omega)
    simp only [xrowInv, hs, Fin.coe_castSucc, h, if_true]
  · have hs : (1 : Fin (d' + 1)).succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.coe_castSucc, h1]; omega)
    rw [hs]
    show (if ((i.succ : Fin (d' + 1)) : ℕ) = 0 then 0 else ((i.succ : Fin (d' + 1)) : ℕ) - 1) = (i : ℕ)
    simp [Fin.val_succ]

lemma succAbove_one_ne (hd : 1 ≤ d') (i : Fin d') : (1 : Fin (d' + 1)).succAbove i ≠ 1 :=
  Fin.succAbove_ne _ _

/-- The column index of the position `t` in the column block `j`. -/
def idxOf (j : Fin (d' + 1)) (t : Fin p) : Idx (UB d' p) p :=
  if h : j = 0 then Sum.inr t else Sum.inl (j.pred h, t)

lemma idxOf_colBlock (c : Idx (UB d' p) p) : idxOf (colBlock c) (colPos c) = c := by
  rcases c with ⟨j, s⟩ | s
  · simp [idxOf, colBlock, colPos, Fin.succ_ne_zero]
  · simp [idxOf, colBlock, colPos]

lemma colBlock_idxOf (j : Fin (d' + 1)) (t : Fin p) : colBlock (idxOf j t) = j := by
  unfold idxOf; split_ifs with h
  · simp [colBlock, h]
  · simp [colBlock]

lemma colPos_idxOf (j : Fin (d' + 1)) (t : Fin p) : colPos (idxOf j t) = t := by
  unfold idxOf; split_ifs <;> simp [colPos]

/-- The evaluation of row `1` at the binary row `S` and of the other rows at the upper seed variables. -/
noncomputable def evS (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) : SeedQ d' p →ₐ[ZMod p] SeedP d' p :=
  aeval fun v => if v.1.1 = 1 then (if idxOf v.1.2 v.2 ∈ S then 1 else 0) else X ((xrowInv hd v.1.1, v.1.2), v.2)

lemma evS_X_row1 (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (j : Fin (d' + 1)) (t : Fin p) :
    evS hd S (X ((1, j), t)) = if idxOf j t ∈ S then 1 else 0 := by
  simp [evS]

lemma evS_X_ne (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) {r : Fin (d' + 1)} (hr : r ≠ 1) (j : Fin (d' + 1))
    (t : Fin p) : evS hd S (X ((r, j), t)) = X ((xrowInv hd r, j), t) := by
  simp [evS, hr]

theorem evS_sigmaZ (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (t : Fin p) :
    evS hd S (sigmaZ d' p t) = -sigmaS S t := by
  classical
  set f : SeedQ d' p →+* SeedP d' p := (evS hd S : SeedQ d' p →ₐ[ZMod p] SeedP d' p).toRingHom
  set g : SeedR d' p →+* SeedP d' p := red
  set Mz := (Zq d' p).map (circMap f)
  have h1 : evS hd S (sigmaZ d' p t) = (Mz.det).1 0 t := by
    rw [sigmaZ, show (evS hd S) ((Zq d' p).det.1 0 t) = (circMap f (Zq d' p).det).1 0 t from rfl, RingHom.map_det]
    rfl
  have hsub : ∀ j : Fin (d' + 1), Mz.submatrix (1 : Fin (d' + 1)).succAbove j.succAbove =
      ((xA d' p).map (circMap g)).submatrix id j.succAbove := by
    intro j
    refine Matrix.ext fun i c => Subtype.ext ?_
    ext r s
    simp only [Mz, Matrix.submatrix_apply, Matrix.map_apply, Zq, xA, circMap_apply, circOf_apply, id]
    simp only [f, g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evS_X_ne hd S (succAbove_one_ne hd i),
      xrowInv_succAbove_one, red, map_X]
  have hell : ∀ j : Fin (d' + 1), (-1) ^ ((1 : ℕ) + j) * (((xA d' p).map (circMap g)).submatrix id j.succAbove).det =
      -circMap g (ellA d' p j) := by
    intro j
    have e : (((xA d' p).map (circMap g)).submatrix id j.succAbove).det =
        circMap g ((xA d' p).submatrix id j.succAbove).det := by
      rw [Matrix.submatrix_map]; exact (RingHom.map_det _ _).symm
    rw [e, ellA, map_mul, map_pow, map_neg, map_one, pow_add, pow_one]
    ring
  have hdet : Mz.det = -∑ j, Mz 1 j * circMap g (ellA d' p j) := by
    rw [det_succ_row Mz 1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv : ((1 : Fin (d' + 1)) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [hv, hsub j, mul_comm ((-1) ^ _) (Mz 1 j), mul_assoc, hell j]
    ring
  rw [h1, hdet]
  simp only [NegMemClass.coe_neg, Matrix.neg_apply, AddSubmonoidClass.coe_finset_sum, Matrix.sum_apply,
    Subring.coe_mul, Matrix.mul_apply]
  congr 1
  rw [sigmaS]
  have hsum := sum_idx (d' := d') (p := p) (M := SeedP d' p)
    (fun j s => (if idxOf j s ∈ S then 1 else 0) * red (Lc d' p (idxOf j s) t))
  simp only [idxOf_colBlock] at hsum
  have hS : ∑ c ∈ S, red (Lc d' p c t) = ∑ c, (if c ∈ S then 1 else 0) * red (Lc d' p c t) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hS, hsum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Mz, Zq, Matrix.map_apply, circMap_apply, circOf_apply, sub_zero, f, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, evS_X_row1, g, Lc, colBlock_idxOf, colPos_idxOf]

end AlonTarsiFourP
