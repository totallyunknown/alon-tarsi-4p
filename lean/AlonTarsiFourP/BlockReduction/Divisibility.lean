/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.BinarySum
import AlonTarsiFourP.Basic.OrbitSums
import AlonTarsiFourP.Basic.BinaryExtraction
import AlonTarsiFourP.BlockReduction.DoubleStar

/-!
# Proposition 4.3: `p^(e_d)` divides `D_(dp)`

The group `Γ = (ZMod p)^(d-1) × (ZMod p)^d` acts on the upper variables by rotating the rows inside each row block and
the columns inside each column block (`shiftV`), hence on binary matrices, given as finsets of upper variables.

* `eval_Phi_vadd`: `Φ` is constant on orbits.
* `rankOne_of_fixed`: if `g ≠ 0` fixes a binary matrix and `g` has the column coordinate `0` equal to zero, some block
  has rank at most one, so `Φ` vanishes there (Lemma 4.2).
* **Proposition 4.3** (`prop43`): for `d = d' + 1 ≥ 2` even and `p > d + 1`, `p^(e_d) ∣ D_(dp)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [NeZero p]

/-- Translation by `r` on `Fin p`. -/
def shiftFin (r : ZMod p) : Equiv.Perm (Fin p) :=
  (ZMod.finEquiv p).toEquiv.trans ((Equiv.addRight r).trans (ZMod.finEquiv p).toEquiv.symm)

lemma shiftFin_apply (r : ZMod p) (a : Fin p) :
    ZMod.finEquiv p (shiftFin r a) = ZMod.finEquiv p a + r := by
  simp [shiftFin]

lemma shiftFin_zero : shiftFin (0 : ZMod p) = 1 := by
  ext a; simp [shiftFin]

lemma shiftFin_add (r t : ZMod p) : shiftFin (r + t) = shiftFin r * shiftFin t := by
  refine Equiv.ext fun a => (ZMod.finEquiv p).injective ?_
  rw [Equiv.Perm.mul_apply, shiftFin_apply, shiftFin_apply, shiftFin_apply, add_comm r t, add_assoc]

variable (d' p) in
/-- The rotation group `Γ`. -/
abbrev GamR := (Fin d' → ZMod p) × (Fin (d' + 1) → ZMod p)

/-- The action of `Γ` on the upper variables. -/
def shiftV (g : GamR d' p) : Equiv.Perm (Vup d' p) :=
  Equiv.prodCongr (Equiv.prodCongrRight fun i => shiftFin (g.1 i))
    (Equiv.sumCongr (Equiv.prodCongrRight fun j => shiftFin (g.2 j.succ)) (shiftFin (g.2 0)))

lemma shiftV_zero : shiftV (0 : GamR d' p) = 1 := by
  ext ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ <;> simp [shiftV, shiftFin_zero]

lemma shiftV_add (g h : GamR d' p) : shiftV (g + h) = shiftV g * shiftV h := by
  ext ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ <;> simp [shiftV, shiftFin_add]

lemma blk_shiftV (g : GamR d' p) (v : Vup d' p) : blk (shiftV g v) = blk v := by
  obtain ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ := v <;> simp [shiftV, blk, colBlock]

instance : AddAction (GamR d' p) (Finset (Vup d' p)) where
  vadd g s := s.map (shiftV g).toEmbedding
  zero_vadd s := by
    change s.map (shiftV 0).toEmbedding = s
    rw [shiftV_zero]; exact Finset.map_refl
  add_vadd g h s := by
    change s.map (shiftV (g + h)).toEmbedding = (s.map (shiftV h).toEmbedding).map (shiftV g).toEmbedding
    rw [Finset.map_map, shiftV_add]; rfl

lemma vadd_def (g : GamR d' p) (s : Finset (Vup d' p)) : g +ᵥ s = s.map (shiftV g).toEmbedding := rfl

lemma binPt_vadd_comp (g : GamR d' p) (s : Finset (Vup d' p)) :
    (binPt (g +ᵥ s) : Vup d' p → ℤ) ∘ shiftV g = binPt s := by
  funext v
  simp [binPt, vadd_def]

/-! ### Invariance -/

lemma phiB_rename (x : Vup d' p → ℤ) (e : Vup d' p → Vup d' p) (he : ∀ v, blk (e v) = blk v)
    (P : MvPolynomial (Vup d' p) ℤ) : phiB x (rename e P) = phiB (x ∘ e) P := by
  rw [phiB, phiB, aeval_rename]
  congr 2
  funext v
  simp [he]

lemma eval_projB_comp (x : Vup d' p → ℤ) (e : Vup d' p → Vup d' p) (he : ∀ v, blk (e v) = blk v)
    (P : MvPolynomial (Vup d' p) ℤ) : eval (x ∘ e) (projB P) = eval x (projB (rename e P)) := by
  rw [← coeff_phiB, ← coeff_phiB, phiB_rename x e he]

variable [hp : Fact p.Prime]

lemma rename_divPoly (g : GamR d' p) (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) :
    rename (shiftV g) (divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1))) =
      divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) := by
  have hN : Even (Fintype.card (UB d' p) + p) := by
    have : Fintype.card (UB d' p) + p = (d' + 1) * p := by simp [UB]; ring
    rw [this]; exact hde.mul_right p
  have hF := rename_Flow (U := UB d' p) (k := p) (Equiv.prodCongrRight fun i => shiftFin (g.1 i))
    (Equiv.sumCongr (Equiv.prodCongrRight fun j => shiftFin (g.2 j.succ)) (shiftFin (g.2 0))) hN
  have he : (⇑(shiftV g) : Vup d' p → Vup d' p) = Prod.map (Equiv.prodCongrRight fun i => shiftFin (g.1 i))
      (Equiv.sumCongr (Equiv.prodCongrRight fun j => shiftFin (g.2 j.succ)) (shiftFin (g.2 0))) := by
    funext v; rfl
  have h0 : (C ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) : MvPolynomial (Vup d' p) ℤ) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine mul_left_cancel₀ h0 ?_
  have h1 := Flow_eq_C_mul hd2 hde hdp
  rw [← h1]
  conv_rhs => rw [← hF, he.symm, h1]
  rw [map_mul, rename_C]

lemma eval_Phi_vadd (g : GamR d' p) (s : Finset (Vup d' p)) (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1))
    (hdp : d' + 2 < p) : eval (binPt (g +ᵥ s)) (PhiU d' p) = eval (binPt s) (PhiU d' p) := by
  rw [← binPt_vadd_comp g s, PhiU, eval_projB_comp _ _ (blk_shiftV g), rename_divPoly g hd2 hde hdp]

/-! ### Fixed binary matrices -/

lemma blkPos_eq_of_blk {v : Vup d' p} {b : Blk d'} (hv : blk v = b) : v = blkPos b (v.1.2, colPos v.2) := by
  obtain ⟨⟨i, r⟩, c⟩ := v
  have hi : i = b.1 := congrArg Prod.fst hv
  have hc : colBlock c = b.2 := congrArg Prod.snd hv
  subst hi
  simp only [blkPos]
  rcases c with ⟨j, s⟩ | s
  · have hb : (b.2 : ℕ) ≠ 0 := by rw [← hc]; simp [colBlock]
    rw [dif_neg hb]
    have hj : (⟨(b.2 : ℕ) - 1, by omega⟩ : Fin d') = j := by
      ext; simp only [← hc, colBlock, Sum.elim_inl, Fin.val_succ]; omega
    rw [hj]; rfl
  · have hb : (b.2 : ℕ) = 0 := by rw [← hc]; simp [colBlock]
    rw [dif_pos hb]; rfl

lemma shiftV_blkPos (g : GamR d' p) (b : Blk d') (rs : Fin p × Fin p) :
    shiftV g (blkPos b rs) = blkPos b (shiftFin (g.1 b.1) rs.1, shiftFin (g.2 b.2) rs.2) := by
  simp only [blkPos]
  split_ifs with h
  · have hb : b.2 = 0 := Fin.ext h
    simp [shiftV, hb]
  · have hj : (⟨(b.2 : ℕ) - 1, by omega⟩ : Fin d').succ = b.2 := by ext; simp; omega
    simp only [shiftV, Equiv.prodCongr_apply, Prod.map, Equiv.prodCongrRight_apply, Equiv.sumCongr_apply,
      Sum.map_inl, hj]

lemma shiftFin_pow (r : ZMod p) (n : ℕ) : shiftFin r ^ n = shiftFin ((n : ZMod p) * r) := by
  induction n with
  | zero => simp [shiftFin_zero]
  | succ n ih => rw [pow_succ, ih, ← shiftFin_add]; push_cast; ring_nf

lemma shiftFin_reach {r : ZMod p} (hr : r ≠ 0) (a a' : Fin p) : ∃ n : ℕ, (shiftFin r ^ n) a = a' := by
  refine ⟨((ZMod.finEquiv p a' - ZMod.finEquiv p a) / r).val, ?_⟩
  rw [shiftFin_pow]
  apply (ZMod.finEquiv p).injective
  rw [shiftFin_apply, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hr]
  ring

/-- Invariance of a predicate under all translations by a nonzero `r`. -/
lemma const_of_shift {P : Fin p → Prop} {r : ZMod p} (hr : r ≠ 0) (h : ∀ a, P (shiftFin r a) ↔ P a)
    (a a' : Fin p) : P a ↔ P a' := by
  obtain ⟨n, rfl⟩ := shiftFin_reach hr a a'
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih

lemma rankOne_of_fixed {g : GamR d' p} {s : Finset (Vup d' p)} (hfix : g +ᵥ s = s) (hd : 1 ≤ d')
    (hg : g ≠ 0) (h0 : g.2 0 = 0) : ∃ b0, RankOneBlock (binPt s : Vup d' p → ℤ) b0 := by
  classical
  have hmem : ∀ v, shiftV g v ∈ s ↔ v ∈ s := by
    intro v
    conv_lhs => rw [← hfix]
    rw [vadd_def, Finset.mem_map_equiv]
    simp
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set o : Fin p := ⟨0, hp0⟩
  by_cases hrow : ∃ i, g.1 i ≠ 0
  · -- the block `(i, 0)`: rotation of the rows alone
    obtain ⟨i, hi⟩ := hrow
    refine ⟨(i, 0), fun _ => 1, fun c => binPt s (blkPos (i, 0) (o, c)), fun v hv => ?_⟩
    rw [one_mul]
    conv_lhs => rw [blkPos_eq_of_blk hv]
    simp only [binPt]
    have key := const_of_shift (P := fun a => blkPos (i, 0) (a, colPos v.2) ∈ s) hi (fun a => by
      have := hmem (blkPos (i, 0) (a, colPos v.2))
      rwa [shiftV_blkPos, show g.2 (i, (0 : Fin (d' + 1))).2 = 0 from h0, shiftFin_zero] at this)
      (v.1.2) o
    rw [if_congr key rfl rfl]
  · push Not at hrow
    have hcol : ∃ j, g.2 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hg (Prod.ext (funext hrow) (funext hc))
    obtain ⟨j, hj⟩ := hcol
    set i : Fin d' := ⟨0, hd⟩
    refine ⟨(i, j), fun a => binPt s (blkPos (i, j) (a, o)), fun _ => 1, fun v hv => ?_⟩
    rw [mul_one]
    conv_lhs => rw [blkPos_eq_of_blk hv]
    simp only [binPt]
    have key := const_of_shift (P := fun c => blkPos (i, j) (v.1.2, c) ∈ s) hj (fun c => by
      have := hmem (blkPos (i, j) (v.1.2, c))
      rwa [shiftV_blkPos, show g.1 (i, j).1 = 0 from hrow i, shiftFin_zero] at this)
      (colPos v.2) o
    rw [if_congr key rfl rfl]

/-! ### Proposition 4.3 -/

lemma eval_Phi_eq_zero (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) {x : Vup d' p → ℤ}
    {b0 : Blk d'} (h : RankOneBlock x b0) : eval x (PhiU d' p) = 0 := by
  have h42 := lemma42 (by omega) h
  rw [projB_Flow hd2 hde hdp, eval_mul, eval_C] at h42
  exact (mul_eq_zero.mp h42).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- **Proposition 4.3.** For `d = d' + 1 ≥ 2` even and a prime `p > d + 1`, `p^(e_d)` divides `D_(dp)`. -/
theorem prop43 (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) :
    (p : ℤ) ^ eExp (d' + 1) ∣ D ((d' + 1) * p) := by
  classical
  have hdeg : (PhiU d' p).totalDegree ≤ Fintype.card (Vup d' p) := totalDegree_projB_le _
  rw [D_eq_Phi hd2 hde hdp, coeff_one_eq_sum_binary _ hdeg]
  have hdvd : (p : ℤ) ^ (2 * d') ∣ ∑ s : Finset (Vup d' p),
      (-1 : ℤ) ^ (Fintype.card (Vup d' p) - s.card) * eval (binPt s) (PhiU d' p) := by
    refine dvd_sum_of_orbit (G := GamR d' p)
      (fun s => (-1 : ℤ) ^ (Fintype.card (Vup d' p) - s.card) * eval (binPt s) (PhiU d' p)) ?_ _ ?_
    · intro g s
      rw [eval_Phi_vadd g s hd2 hde hdp, vadd_def, Finset.card_map]
    · intro s hs
      have hne : eval (binPt s) (PhiU d' p) ≠ 0 := fun h => hs (by rw [h, mul_zero])
      letI : Fintype (AddAction.orbit (GamR d' p) s) := Fintype.ofFinite _
      rw [card_orbitF]
      have hS : ∀ g ∈ AddAction.stabilizer (GamR d' p) s, g ≠ 0 → g.2 0 ≠ 0 := by
        intro g hg hg0 h0
        obtain ⟨b0, hb0⟩ := rankOne_of_fixed (AddAction.mem_stabilizer_iff.mp hg) (by omega) hg0 h0
        exact hne (eval_Phi_eq_zero hd2 hde hdp hb0)
      have := pow_dvd_card_orbit (a := d') (c := d' + 1) s 0 hS
      rw [show d' + (d' + 1) - 1 = 2 * d' by omega] at this
      exact_mod_cast this
  have he : eExp (d' + 1) = ((d' + 2).choose 2 + 1) + 2 * d' := by
    unfold eExp
    rw [show d' + 1 + 1 = d' + 2 from rfl]
    omega
  rw [he, pow_add]
  exact mul_dvd_mul_left _ hdvd

end AlonTarsiFourP
