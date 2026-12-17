/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.Divisibility

/-!
# The reduction to block circulants modulo `p`

Write `S = ∑_X (-1)^|X| Φ(X)` over the binary matrices and `T` for the same sum over the binary matrices fixed by the
diagonal rotation `δ = (1, …, 1) ∈ Γ`, the block circulants.

* `eval_Phi_comp`: `Φ` is invariant under every block-preserving permutation of rows and columns.
* `rankOne_of_fixed_gen`: a nonzero `g ∈ Γ` with a zero coordinate cannot fix a binary matrix with `Φ ≠ 0`.
* `sum_fixed_eq`: multiplying the indices inside the blocks by units maps the matrices fixed by `δ` to those fixed by
  any `g` with all coordinates nonzero (`scaleV`).
* `S_eq` (the first reduction of Section 4.2): `S = p^(2d-1) A + (p-1)^(2d-2) T` for an integer `A`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [NeZero p] [hp : Fact p.Prime]

/-- The hypotheses of Section 4 for `d = d' + 1`. -/
structure SecHyp (d' p : ℕ) : Prop where
  hd2 : 2 ≤ d' + 1
  hde : Even (d' + 1)
  hdp : d' + 2 < p

/-- **Invariance of `Φ`** under block-preserving permutations of the rows and columns. -/
lemma eval_Phi_comp (H : SecHyp d' p) (πr : Equiv.Perm (UB d' p)) (τ : Equiv.Perm (Idx (UB d' p) p))
    (hblk : ∀ v : Vup d' p, blk (Prod.map πr τ v) = blk v) (x : Vup d' p → ℤ) :
    eval (x ∘ Prod.map πr τ) (PhiU d' p) = eval x (PhiU d' p) := by
  rw [PhiU, eval_projB_comp _ _ hblk]
  congr 2
  have hN : Even (Fintype.card (UB d' p) + p) := by
    have : Fintype.card (UB d' p) + p = (d' + 1) * p := by simp [UB]; ring
    rw [this]; exact H.hde.mul_right p
  have hF := rename_Flow (U := UB d' p) (k := p) πr τ hN
  have h0 : (C ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) : MvPolynomial (Vup d' p) ℤ) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine mul_left_cancel₀ h0 ?_
  have h1 := Flow_eq_C_mul H.hd2 H.hde H.hdp
  rw [← h1]
  conv_rhs => rw [← hF, h1]
  rw [map_mul, rename_C]

lemma binPt_map_comp (e : Equiv.Perm (Vup d' p)) (s : Finset (Vup d' p)) :
    (binPt (s.map e.toEmbedding) : Vup d' p → ℤ) ∘ e = binPt s := by
  funext v; simp [binPt]

/-! ### Rank-one blocks from stabilisers -/

lemma mem_of_fixed {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (v : Vup d' p) :
    shiftV g v ∈ s ↔ v ∈ s := by
  conv_lhs => rw [← hfix]
  rw [vadd_def, Finset.mem_map_equiv]
  simp

lemma rankOne_row {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (i : Fin d') (j : Fin (d' + 1))
    (hi : g.1 i ≠ 0) (hj : g.2 j = 0) : RankOneBlock (binPt s : Vup d' p → ℤ) (i, j) := by
  classical
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set o : Fin p := ⟨0, hp0⟩
  refine ⟨fun _ => 1, fun c => binPt s (blkPos (i, j) (o, c)), fun v hv => ?_⟩
  rw [one_mul]
  conv_lhs => rw [blkPos_eq_of_blk hv]
  simp only [binPt]
  have key := const_of_shift (P := fun a => blkPos (i, j) (a, colPos v.2) ∈ s) hi (fun a => by
    have := mem_of_fixed hfix (blkPos (i, j) (a, colPos v.2))
    rwa [shiftV_blkPos, show g.2 (i, j).2 = 0 from hj, shiftFin_zero] at this) (v.1.2) o
  rw [if_congr key rfl rfl]

lemma rankOne_col {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (i : Fin d') (j : Fin (d' + 1))
    (hi : g.1 i = 0) (hj : g.2 j ≠ 0) : RankOneBlock (binPt s : Vup d' p → ℤ) (i, j) := by
  classical
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set o : Fin p := ⟨0, hp0⟩
  refine ⟨fun a => binPt s (blkPos (i, j) (a, o)), fun _ => 1, fun v hv => ?_⟩
  rw [mul_one]
  conv_lhs => rw [blkPos_eq_of_blk hv]
  simp only [binPt]
  have key := const_of_shift (P := fun c => blkPos (i, j) (v.1.2, c) ∈ s) hj (fun c => by
    have := mem_of_fixed hfix (blkPos (i, j) (v.1.2, c))
    rwa [shiftV_blkPos, show g.1 (i, j).1 = 0 from hi, shiftFin_zero] at this) (colPos v.2) o
  rw [if_congr key rfl rfl]

lemma rankOne_of_fixed_gen {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (hd : 1 ≤ d')
    (hg : g ≠ 0) (hz : (∃ i, g.1 i = 0) ∨ ∃ j, g.2 j = 0) :
    ∃ b0, RankOneBlock (binPt s : Vup d' p → ℤ) b0 := by
  rcases hz with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
  · by_cases hcol : ∃ j, g.2 j ≠ 0
    · obtain ⟨j, hj⟩ := hcol; exact ⟨_, rankOne_col hfix i0 j hi0 hj⟩
    · push Not at hcol
      have hrow : ∃ i, g.1 i ≠ 0 := by
        by_contra hr; push Not at hr; exact hg (Prod.ext (funext hr) (funext hcol))
      obtain ⟨i, hi⟩ := hrow; exact ⟨_, rankOne_row hfix i 0 hi (hcol 0)⟩
  · by_cases hrow : ∃ i, g.1 i ≠ 0
    · obtain ⟨i, hi⟩ := hrow; exact ⟨_, rankOne_row hfix i j0 hi hj0⟩
    · push Not at hrow
      have hcol : ∃ j, g.2 j ≠ 0 := by
        by_contra hc; push Not at hc; exact hg (Prod.ext (funext hrow) (funext hc))
      obtain ⟨j, hj⟩ := hcol; exact ⟨_, rankOne_col hfix ⟨0, hd⟩ j (hrow _) hj⟩

/-- All coordinates nonzero. -/
def AllNZ (g : GamR d' p) : Prop := (∀ i, g.1 i ≠ 0) ∧ ∀ j, g.2 j ≠ 0

lemma allNZ_of_fixed (H : SecHyp d' p) {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (hg : g ≠ 0)
    (hs : eval (binPt s) (PhiU d' p) ≠ 0) : AllNZ g := by
  by_contra h
  simp only [AllNZ, not_and_or, not_forall, not_not] at h
  obtain ⟨b0, hb0⟩ := rankOne_of_fixed_gen hfix (by have := H.hd2; omega) hg h
  exact hs (eval_Phi_eq_zero H.hd2 H.hde H.hdp hb0)

/-! ### Scaling inside the blocks -/

/-- Multiplication by a unit on `Fin p`. -/
def mulFin (u : ZMod p) (hu : u ≠ 0) : Equiv.Perm (Fin p) where
  toFun a := (ZMod.finEquiv p).symm (u * ZMod.finEquiv p a)
  invFun a := (ZMod.finEquiv p).symm (u⁻¹ * ZMod.finEquiv p a)
  left_inv a := by simp [← mul_assoc, inv_mul_cancel₀ hu]
  right_inv a := by simp [← mul_assoc, mul_inv_cancel₀ hu]

lemma mulFin_apply (u : ZMod p) (hu : u ≠ 0) (a : Fin p) :
    ZMod.finEquiv p (mulFin u hu a) = u * ZMod.finEquiv p a := by
  simp [mulFin]

lemma mulFin_shiftFin (u : ZMod p) (hu : u ≠ 0) (a : Fin p) :
    mulFin u hu (shiftFin 1 a) = shiftFin u (mulFin u hu a) := by
  apply (ZMod.finEquiv p).injective
  rw [mulFin_apply, shiftFin_apply, shiftFin_apply, mulFin_apply]; ring

/-- The diagonal rotation `δ = (1, …, 1)`. -/
def diagG : GamR d' p := (fun _ => 1, fun _ => 1)

/-- The row part of the scaling by `g`. -/
def scaleRow (g : GamR d' p) (hg : AllNZ g) : Equiv.Perm (UB d' p) :=
  Equiv.prodCongrRight fun i => mulFin (g.1 i) (hg.1 i)

/-- The column part of the scaling by `g`. -/
def scaleCol (g : GamR d' p) (hg : AllNZ g) : Equiv.Perm (Idx (UB d' p) p) :=
  Equiv.sumCongr (Equiv.prodCongrRight fun j => mulFin (g.2 j.succ) (hg.2 _)) (mulFin (g.2 0) (hg.2 0))

/-- The scaling of the indices inside the blocks by the coordinates of `g`. -/
def scaleV (g : GamR d' p) (hg : AllNZ g) : Equiv.Perm (Vup d' p) :=
  Equiv.prodCongr (scaleRow g hg) (scaleCol g hg)

lemma blk_scaleV (g : GamR d' p) (hg : AllNZ g) (v : Vup d' p) :
    blk (Prod.map (scaleRow g hg) (scaleCol g hg) v) = blk v := by
  obtain ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ := v <;> simp [scaleRow, scaleCol, blk, colBlock]

lemma scaleV_shiftV (g : GamR d' p) (hg : AllNZ g) (v : Vup d' p) :
    scaleV g hg (shiftV diagG v) = shiftV g (scaleV g hg v) := by
  obtain ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ := v <;>
    simp [scaleV, scaleRow, scaleCol, shiftV, diagG, mulFin_shiftFin]

lemma fixed_scale_iff (g : GamR d' p) (hg : AllNZ g) (s : Finset (Vup d' p)) :
    g +ᵥ s.map (scaleV g hg).toEmbedding = s.map (scaleV g hg).toEmbedding ↔ (diagG : GamR d' p) +ᵥ s = s := by
  rw [vadd_def, vadd_def, Finset.map_map]
  have heq : (scaleV g hg).toEmbedding.trans (shiftV g).toEmbedding =
      (shiftV diagG).toEmbedding.trans (scaleV g hg).toEmbedding := by
    refine Function.Embedding.ext fun v => ?_
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact (scaleV_shiftV g hg v).symm
  rw [heq, ← Finset.map_map]
  exact (Finset.map_injective _).eq_iff

/-- The summand `(-1)^|X| Φ(X)` (the number of variables is even). -/
noncomputable def fB (d' p : ℕ) [NeZero p] [Fact p.Prime] (s : Finset (Vup d' p)) : ℤ :=
  (-1 : ℤ) ^ (Fintype.card (Vup d' p) - s.card) * eval (binPt s) (PhiU d' p)

lemma fB_scale (H : SecHyp d' p) (g : GamR d' p) (hg : AllNZ g) (s : Finset (Vup d' p)) :
    fB d' p (s.map (scaleV g hg).toEmbedding) = fB d' p s := by
  rw [fB, fB, Finset.card_map]
  congr 1
  have h := eval_Phi_comp H (scaleRow g hg) (scaleCol g hg) (blk_scaleV g hg)
    (binPt (s.map (scaleV g hg).toEmbedding))
  rw [← h]
  exact congrArg (fun x => eval x (PhiU d' p)) (binPt_map_comp (scaleV g hg) s)

lemma fB_vadd (H : SecHyp d' p) (g : GamR d' p) (s : Finset (Vup d' p)) : fB d' p (g +ᵥ s) = fB d' p s := by
  rw [fB, fB, eval_Phi_vadd g s H.hd2 H.hde H.hdp, vadd_def, Finset.card_map]

lemma sum_fixed_eq (H : SecHyp d' p) (g : GamR d' p) (hg : AllNZ g) :
    ∑ s : Finset (Vup d' p), (if g +ᵥ s = s then fB d' p s else 0) =
      ∑ s : Finset (Vup d' p), (if (diagG : GamR d' p) +ᵥ s = s then fB d' p s else 0) := by
  refine (Fintype.sum_equiv (Equiv.finsetCongr (scaleV g hg)) _ _ fun s => ?_).symm
  simp only [Equiv.finsetCongr_apply]
  rw [fB_scale H]
  exact if_congr (fixed_scale_iff g hg s).symm rfl rfl

/-! ### The normalised generators of the lines -/

variable (d' p) in
/-- The elements with all coordinates nonzero and column coordinate `0` equal to `1`, one generator for each line of
`Γ` with all coordinates nonzero. -/
noncomputable def Gn : Finset (GamR d' p) :=
  Fintype.piFinset (fun _ : Fin d' => univ.erase (0 : ZMod p)) ×ˢ
    Fintype.piFinset (fun j : Fin (d' + 1) => if j = 0 then {(1 : ZMod p)} else univ.erase 0)

lemma mem_Gn {g : GamR d' p} : g ∈ Gn d' p ↔ g.2 0 = 1 ∧ AllNZ g := by
  simp only [Gn, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true, AllNZ]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := h2 0
    rw [if_pos rfl, Finset.mem_singleton] at h0
    refine ⟨h0, h1, fun j => ?_⟩
    have := h2 j
    split_ifs at this with hj
    · rw [Finset.mem_singleton] at this; rw [this]; exact one_ne_zero
    · rw [Finset.mem_erase] at this; exact this.1
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · subst hj; exact Finset.mem_singleton.mpr h0
    · exact Finset.mem_erase.mpr ⟨h2 j, Finset.mem_univ _⟩

lemma card_Gn : (Gn d' p).card = (p - 1) ^ (2 * d') := by
  have he : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Gn, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp only [Fin.succ_ne_zero, if_false, he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_true,
    Finset.card_singleton, mul_one]
  ring

lemma ne_zero_of_mem_Gn {g : GamR d' p} (hg : g ∈ Gn d' p) : g ≠ 0 := by
  intro h
  have := (mem_Gn.mp hg).1
  rw [h] at this
  exact zero_ne_one this

lemma nsmul_fixed {g : GamR d' p} {s : Finset (Vup d' p)} (h : g +ᵥ s = s) (n : ℕ) : (n • g) +ᵥ s = s := by
  induction n with
  | zero => rw [zero_smul, zero_vadd]
  | succ n ih => rw [succ_nsmul, add_vadd, h, ih]

lemma smul_fixed {g : GamR d' p} {s : Finset (Vup d' p)} (h : g +ᵥ s = s) (c : ZMod p) : (c • g) +ᵥ s = s := by
  have : c • g = c.val • g := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [this]; exact nsmul_fixed h _

/-- A nontrivial stabiliser. -/
def NT (s : Finset (Vup d' p)) : Prop := ∃ g : GamR d' p, g ≠ 0 ∧ g +ᵥ s = s

open Classical in
lemma card_filter_Gn (H : SecHyp d' p) {s : Finset (Vup d' p)} (hs : eval (binPt s) (PhiU d' p) ≠ 0) :
    ((Gn d' p).filter fun g => g +ᵥ s = s).card = if NT s then 1 else 0 := by
  classical
  split_ifs with hNT
  · obtain ⟨h, hh0, hh⟩ := hNT
    have hnz := allNZ_of_fixed H hh hh0 hs
    set g := (h.2 0)⁻¹ • h
    have hgG : g ∈ Gn d' p := by
      refine mem_Gn.mpr ⟨?_, ?_, ?_⟩
      · simp [g, inv_mul_cancel₀ (hnz.2 0)]
      · intro i; simp [g, hnz.1 i, hnz.2 0]
      · intro j; simp [g, hnz.2 j, hnz.2 0]
    rw [Finset.card_eq_one]
    refine ⟨g, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hgG, smul_fixed hh _⟩, ?_⟩⟩
    intro g' hg'
    rw [Finset.mem_filter] at hg'
    by_contra hne
    have hfix : (g' - g) +ᵥ s = s := by
      rw [sub_eq_add_neg, add_vadd]
      have : (-g) +ᵥ s = s := by
        conv_lhs => rw [← smul_fixed hh ((h.2 0)⁻¹)]
        rw [neg_vadd_vadd]
      rw [this, hg'.2]
    have hnz' := allNZ_of_fixed H hfix (sub_ne_zero.mpr hne) hs
    apply hnz'.2 0
    simp only [Prod.snd_sub, Pi.sub_apply, (mem_Gn.mp hg'.1).1, (mem_Gn.mp hgG).1, sub_self]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg hfix
    exact hNT ⟨g, ne_zero_of_mem_Gn hg, hfix⟩

lemma NT_vadd (g : GamR d' p) (s : Finset (Vup d' p)) : NT (g +ᵥ s) ↔ NT s := by
  have key : ∀ h : GamR d' p, h +ᵥ (g +ᵥ s) = g +ᵥ s ↔ h +ᵥ s = s := by
    intro h
    have hc : h +ᵥ (g +ᵥ s) = g +ᵥ (h +ᵥ s) := by
      rw [← add_vadd, ← add_vadd, add_comm h g]
    rw [hc]
    exact vadd_left_cancel_iff g
  simp only [NT, key]

/-- **The reduction to block circulants.** `S = p^(2d-1) A + (p-1)^(2d-2) T`. -/
theorem S_eq (H : SecHyp d' p) : ∃ A : ℤ, ∑ s : Finset (Vup d' p), fB d' p s =
    (p : ℤ) ^ (2 * d' + 1) * A + ((p : ℤ) - 1) ^ (2 * d') *
      ∑ s : Finset (Vup d' p), (if (diagG : GamR d' p) +ᵥ s = s then fB d' p s else 0) := by
  classical
  have hsplit : ∑ s : Finset (Vup d' p), fB d' p s = ∑ s : Finset (Vup d' p), (if NT s then fB d' p s else 0) +
      ∑ s : Finset (Vup d' p), (if NT s then 0 else fB d' p s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have h1 : ∑ s : Finset (Vup d' p), (if NT s then fB d' p s else 0) =
      ((p : ℤ) - 1) ^ (2 * d') *
        ∑ s : Finset (Vup d' p), (if (diagG : GamR d' p) +ᵥ s = s then fB d' p s else 0) := by
    have hpt : ∀ s : Finset (Vup d' p), (if NT s then fB d' p s else 0) =
        ∑ g ∈ Gn d' p, (if g +ᵥ s = s then fB d' p s else 0) := by
      intro s
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      by_cases hs : eval (binPt s) (PhiU d' p) = 0
      · have : fB d' p s = 0 := by rw [fB, hs, mul_zero]
        rw [this, mul_zero]; split_ifs <;> rfl
      · rw [card_filter_Gn H hs]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl fun s _ => hpt s, Finset.sum_comm,
      Finset.sum_congr rfl fun g hg => sum_fixed_eq H g (mem_Gn.mp hg).2, Finset.sum_const, card_Gn,
      nsmul_eq_mul]
    have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (hp.out.one_lt.le), Nat.cast_one]
    rw [Nat.cast_pow, this]
  have h2 : (p : ℤ) ^ (2 * d' + 1) ∣ ∑ s : Finset (Vup d' p), (if NT s then 0 else fB d' p s) := by
    refine dvd_sum_of_orbit (G := GamR d' p) _ (fun g s => ?_) _ (fun s hs => ?_)
    · simp only [NT_vadd, fB_vadd H]
    · have hNT : ¬ NT s := fun h => hs (by simp only [h, if_true])
      letI : Fintype (AddAction.orbit (GamR d' p) s) := Fintype.ofFinite _
      letI : Fintype (AddAction.stabilizer (GamR d' p) s) := Fintype.ofFinite _
      rw [card_orbitF]
      have hos := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (GamR d' p) s
      have hst : Fintype.card (AddAction.stabilizer (GamR d' p) s) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨0, fun y => Subtype.ext ?_⟩
        by_contra hy
        exact hNT ⟨y.1, hy, AddAction.mem_stabilizer_iff.mp y.2⟩
      have hcard : Fintype.card (GamR d' p) = p ^ (2 * d' + 1) := by
        simp only [GamR, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
        congr 1; ring
      rw [hst, mul_one, hcard] at hos
      rw [hos]; push_cast; exact dvd_refl _
  obtain ⟨A, hA⟩ := h2
  exact ⟨A, by rw [hsplit, h1, hA]; ring⟩

end AlonTarsiFourP
