/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.TreeSum
import AlonTarsiFourP.Basic.CirculantRing

/-!
# `F` at block circulants (the first step of Lemma 4.4)

* `block_identity`: for an upper matrix `X = [B | C_0]` and `L` with `X L = 0`,
  `[Y^J] det(X ; Y)^N · det(L_2)^N = det(B)^N U(a(L))`, from `(X ; Y) (I L_1 ; 0 L_2) = (B 0 ; Y_1 Y L)`.
* At the block circulant `X = C(x)` of seeds of variables, the block column `L = (C(ℓ_j))_j` of the signed maximal
  minors `ℓ_j = (-1)^j det(x without column j)` over the ring of circulants satisfies `X L = 0`, and
  `det C(ℓ_0) = det(B)` by Silvester's theorem (`Matrix.det_det`). Hence (`kappa_Flow`)
  `F(C(x)) = U(a(L))` as an identity of integer polynomials in the seed variables, without localisation.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

section Block

variable {S : Type*} [CommRing S] [IsDomain S] {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}

/-- The matrix `(X ; Y)` for an upper matrix `X` over `S` and lower variables. -/
noncomputable def ZX (Xu : Matrix U (Idx U k) S) : Matrix (Idx U k) (Idx U k) (MvPolynomial (Fin k × Idx U k) S) :=
  fun r c => Sum.elim (fun u => C (Xu u c)) (fun i => X (i, c)) r

theorem block_identity (Xu : Matrix U (Idx U k) S) (L : Idx U k → Fin k → S)
    (hXL : ∀ u t, ∑ c, Xu u c * L c t = 0) :
    (((ZX Xu).det ^ (Fintype.card U + k)).coeff (oneExp (Fin k × Idx U k))) *
        (Matrix.of fun i j : Fin k => L (Sum.inr i) j).det ^ (Fintype.card U + k) =
      (Matrix.of fun u u' : U => Xu u (Sum.inl u')).det ^ (Fintype.card U + k) *
        Uval (Fintype.card U + k) k (aCoef L) := by
  classical
  set N := Fintype.card U + k
  set B : Matrix U U S := Matrix.of fun u u' => Xu u (Sum.inl u')
  set L2 : Matrix (Fin k) (Fin k) S := Matrix.of fun i j => L (Sum.inr i) j
  set L1 : Matrix U (Fin k) S := Matrix.of fun u j => L (Sum.inl u) j
  set C0 : Matrix U (Fin k) S := Matrix.of fun u j => Xu u (Sum.inr j)
  set Y1 : Matrix (Fin k) U (MvPolynomial (Fin k × Idx U k) S) := Matrix.of fun i u => X (i, Sum.inl u)
  set Y2 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Idx U k) S) := Matrix.of fun i j => X (i, Sum.inr j)
  have hZ : ZX Xu = fromBlocks (B.map C) (C0.map C) Y1 Y2 := by
    ext r c; rcases r with u | i <;> rcases c with u' | j <;> rfl
  set P : Matrix (Idx U k) (Idx U k) (MvPolynomial (Fin k × Idx U k) S) := fromBlocks 1 (L1.map C) 0 (L2.map C)
  have hprod : ZX Xu * P = fromBlocks (B.map C) 0 Y1 (YL L) := by
    rw [hZ, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · refine Matrix.ext fun u j => ?_
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.zero_apply, ← map_mul, ← map_sum]
      have := hXL u j
      rw [Fintype.sum_sum_type] at this
      simp only [B, C0, L1, L2, Matrix.of_apply]
      rw [← map_add, this, map_zero]
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [YL, Matrix.of_apply, Matrix.map_apply, Fintype.sum_sum_type, Y1, Y2, L1, L2]
      congr 1 <;> refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hdet : (ZX Xu).det * C L2.det = C B.det * (YL L).det := by
    have h1 := congrArg Matrix.det hprod
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul] at h1
    have e1 : (L2.map C).det = (C L2.det : MvPolynomial (Fin k × Idx U k) S) := (RingHom.map_det C L2).symm
    have e2 : (B.map C).det = (C B.det : MvPolynomial (Fin k × Idx U k) S) := (RingHom.map_det C B).symm
    rw [e1, e2] at h1
    exact h1
  have hpow := congrArg (fun P => (P ^ N).coeff (oneExp (Fin k × Idx U k))) hdet
  simp only [mul_pow, ← map_pow] at hpow
  rw [mul_comm _ (C _), coeff_C_mul, coeff_C_mul] at hpow
  have hN : Fintype.card (Idx U k) = N := by simp [N, Idx]
  have h41 := lemma41a L
  rw [hN] at h41
  rw [mul_comm, hpow, h41]

end Block

section Circ

variable {d' p : ℕ} [hp : Fact p.Prime]

variable (d' p) in
/-- The ring of the seed variables `x_(b, t)`. -/
abbrev SeedR := MvPolynomial (Blk d' × Fin p) ℤ

/-- The substitution of the block circulant `C(x)`: `X_v ↦ x_(blk v, c - r)`. -/
noncomputable def kappa : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] SeedR d' p := aeval fun v => X (blk v, dPos v)

variable (d' p) in
/-- The seeds of variables as circulant matrices. -/
noncomputable def xA : Matrix (Fin d') (Fin (d' + 1)) (CircA p (SeedR d' p)) :=
  fun i j => circOf fun t => X ((i, j), t)

variable (d' p) in
/-- The signed maximal minors `ℓ_j = (-1)^j det(x without column j)`. -/
noncomputable def ellA (j : Fin (d' + 1)) : CircA p (SeedR d' p) :=
  (-1) ^ (j : ℕ) * ((xA d' p).submatrix id j.succAbove).det

lemma xA_ell (i : Fin d') : ∑ j, xA d' p i j * ellA d' p j = 0 := by
  classical
  set A : Matrix (Fin (d' + 1)) (Fin (d' + 1)) (CircA p (SeedR d' p)) := Matrix.of (Matrix.vecCons (xA d' p i) (xA d' p))
  have h0 : A.det = 0 := det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by
    funext j; rfl)
  rw [det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hA0 : A 0 j = xA d' p i j := rfl
  rw [hA0]
  simp only [ellA, A]
  have : (Matrix.of (Matrix.vecCons (xA d' p i) (xA d' p))).submatrix Fin.succ j.succAbove =
      (xA d' p).submatrix id j.succAbove := by
    refine Matrix.ext fun a b => ?_
    rfl
  rw [this]; ring

variable (d' p) in
/-- The block column `L = (C(ℓ_j))_j`. -/
noncomputable def Lc : Idx (UB d' p) p → Fin p → SeedR d' p := fun c t => (ellA d' p (colBlock c)).1 (colPos c) t

variable (d' p) in
/-- The block circulant upper matrix. -/
noncomputable def Xc : Matrix (UB d' p) (Idx (UB d' p) p) (SeedR d' p) := fun u c => kappa (X (u, c))

lemma Xc_apply (u : UB d' p) (c : Idx (UB d' p) p) : Xc d' p u c = (xA d' p u.1 (colBlock c)).1 u.2 (colPos c) := by
  simp [Xc, kappa, xA, blk, dPos]

lemma sum_idx {M : Type*} [AddCommMonoid M] (f : Fin (d' + 1) → Fin p → M) :
    ∑ c : Idx (UB d' p) p, f (colBlock c) (colPos c) = ∑ j, ∑ s, f j s := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ, add_comm, Fintype.sum_prod_type]
  rfl

lemma Xc_Lc (u : UB d' p) (t : Fin p) : ∑ c, Xc d' p u c * Lc d' p c t = 0 := by
  simp only [Xc_apply, Lc]
  rw [sum_idx (fun j s => (xA d' p u.1 j).1 u.2 s * (ellA d' p j).1 s t)]
  have h := congrArg (fun M : CircA p (SeedR d' p) => M.1 u.2 t) (xA_ell (d' := d') (p := p) u.1)
  simp only [ZeroMemClass.coe_zero, Matrix.zero_apply] at h
  rw [← h]
  rw [AddSubmonoidClass.coe_finset_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Subring.coe_mul, Matrix.mul_apply]

lemma det_B_eq : (Matrix.of fun u u' : UB d' p => Xc d' p u (Sum.inl u')).det =
    (Matrix.of fun i j : Fin p => Lc d' p (Sum.inr i) j).det := by
  have hs := Matrix.det_det ((xA d' p).submatrix id Fin.succ) (circSub p (SeedR d' p)).subtype
  have hL : (Matrix.of fun i j : Fin p => Lc d' p (Sum.inr i) j) =
      ((circSub p (SeedR d' p)).subtype ((xA d' p).submatrix id Fin.succ).det) := by
    ext i j
    simp [Lc, ellA, colBlock, colPos, Fin.succAbove_zero]
  have hB : (Matrix.of fun u u' : UB d' p => Xc d' p u (Sum.inl u')) =
      (((xA d' p).submatrix id Fin.succ).map (circSub p (SeedR d' p)).subtype).comp _ _ _ _ _ := by
    ext u u'
    simp [Xc_apply, colBlock, colPos]
  rw [hL, hB, hs]

lemma det_B_ne_zero : (Matrix.of fun u u' : UB d' p => Xc d' p u (Sum.inl u')).det ≠ 0 := by
  classical
  intro h
  set pt : Blk d' × Fin p → ℤ := fun e => if e.1.2 = e.1.1.succ ∧ e.2 = 0 then 1 else 0
  have hmap : (Matrix.of fun u u' : UB d' p => Xc d' p u (Sum.inl u')).map (eval pt) = 1 := by
    ext u u'
    simp only [Matrix.map_apply, Matrix.of_apply, Xc_apply, xA, circOf_apply, eval_X, pt, colBlock, colPos,
      Sum.elim_inl, Matrix.one_apply, Fin.succ_inj, sub_eq_zero]
    by_cases h1 : u'.1 = u.1 <;> by_cases h2 : u'.2 = u.2 <;>
      simp [h1, h2, Prod.ext_iff, @eq_comm _ u.1, @eq_comm _ u.2]
  have := congrArg (eval pt) h
  rw [RingHom.map_det] at this
  change ((Matrix.of fun u u' : UB d' p => Xc d' p u (Sum.inl u')).map (eval pt)).det = _ at this
  rw [hmap, det_one, map_zero] at this
  exact one_ne_zero this

/-- **`F` at block circulants.** `F(C(x)) = U(a(L))` with `L = (C(ℓ_j))_j`, as integer polynomials in the seeds. -/
theorem kappa_Flow : kappa (Flow (UB d' p) p) =
    Uval (Fintype.card (UB d' p) + p) p (aCoef (Lc d' p)) := by
  classical
  have hZ : (Zmat (UB d' p) p).map (MvPolynomial.map (kappa : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] _).toRingHom) =
      ZX (Xc d' p) := by
    ext r c
    rcases r with u | i
    · simp [Zmat, ZX, Xc]
    · simp [Zmat, ZX]
  have h1 : kappa (Flow (UB d' p) p) =
      ((ZX (Xc d' p)).det ^ (Fintype.card (UB d' p) + p)).coeff (oneExp (Fin p × Idx (UB d' p) p)) := by
    rw [Flow, ← hZ]
    have e : ((Zmat (UB d' p) p).map (MvPolynomial.map (kappa : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] _).toRingHom)).det =
        MvPolynomial.map (kappa : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] _).toRingHom (Zmat (UB d' p) p).det :=
      (RingHom.map_det _ _).symm
    rw [e, ← map_pow, coeff_map]
    rfl
  have h2 := block_identity (Xc d' p) (Lc d' p) Xc_Lc
  rw [← det_B_eq] at h2
  rw [h1]
  exact mul_right_cancel₀ (pow_ne_zero _ det_B_ne_zero) (h2.trans (mul_comm _ _))

end Circ

end AlonTarsiFourP
