/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.LineReduction
import AlonTarsiFourP.BlockReduction.BinaryRepresentatives

/-!
# Block circulants and the tree normalisation (equation (4.1))

* `circS x`: the binary block circulant matrix with binary seeds `x_b`, `b ∈ Blk`: the entry `v` is `1` iff
  `c - r ∈ x_(blk v)`, where `r`, `c` are the positions of `v` in its block.
* `fixed_iff`: the binary matrices fixed by the diagonal rotation are exactly the block circulants, and `circS` is
  injective, so `T = ∑_x (-1)^|C(x)| Φ(C(x))`.
* `vadd_circS`: `Γ` acts on the seeds by translating `x_ij` by `s_j - r_i`.
* `T_eq`: normalising the seeds on the tree `𝖳'` (row block `0` of the column blocks `1, …, d-1` and column block `0`)
  to representatives in `𝓑`, `T = p^(2d-2) ∑_(x : tree seeds in 𝓑) (-1)^|C(x)| Φ(C(x))`.
* `D_tree`: `D_(dp)/p^(e_d) ≡ ∑_(x : tree seeds in 𝓑) (-1)^|C(x)| Φ(C(x))` modulo `p` (equation (4.1)).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open Fin.NatCast

variable {d' p : ℕ} [hp : Fact p.Prime]

lemma shiftFin_eq_add (r : ZMod p) (a : Fin p) : shiftFin r a = a + (ZMod.finEquiv p).symm r := by
  apply (ZMod.finEquiv p).injective
  rw [shiftFin_apply, map_add, RingEquiv.apply_symm_apply]

/-- The position difference `c - r` of an upper variable in its block. -/
def dPos (v : Vup d' p) : Fin p := colPos v.2 - v.1.2

/-- The binary block circulant with seeds `x`. -/
def circS (x : Blk d' → Finset (Fin p)) : Finset (Vup d' p) := univ.filter fun v => dPos v ∈ x (blk v)

/-- The translation of the seeds by `g`: `x_ij` by `s_j - r_i`. -/
noncomputable def trSeed (g : GamR d' p) (x : Blk d' → Finset (Fin p)) : Blk d' → Finset (Fin p) :=
  fun b => translate (x b) ((ZMod.finEquiv p).symm (g.2 b.2) - (ZMod.finEquiv p).symm (g.1 b.1))

lemma dPos_shiftV (g : GamR d' p) (v : Vup d' p) : dPos (shiftV g v) =
    dPos v + ((ZMod.finEquiv p).symm (g.2 (blk v).2) - (ZMod.finEquiv p).symm (g.1 (blk v).1)) := by
  obtain ⟨⟨i, a⟩, ⟨j, c⟩ | c⟩ := v <;>
    · simp only [dPos, shiftV, Equiv.prodCongr_apply, Prod.map, Equiv.prodCongrRight_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, colPos, Sum.elim_inl, Sum.elim_inr, id, shiftFin_eq_add, blk, colBlock]
      abel

lemma vadd_circS (g : GamR d' p) (x : Blk d' → Finset (Fin p)) : g +ᵥ circS x = circS (trSeed g x) := by
  ext w
  obtain ⟨v, rfl⟩ := (shiftV g).surjective w
  rw [vadd_def, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [circS, Finset.mem_filter, Finset.mem_univ, true_and, trSeed, mem_translate, dPos_shiftV,
    blk_shiftV, add_sub_cancel_right]

lemma trSeed_diag (x : Blk d' → Finset (Fin p)) : trSeed (diagG : GamR d' p) x = x := by
  funext b
  simp [trSeed, diagG, translate_zero]

lemma trSeed_add (g h : GamR d' p) (x : Blk d' → Finset (Fin p)) :
    trSeed (g + h) x = trSeed g (trSeed h x) := by
  funext b
  simp only [trSeed, translate_translate, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
  congr 1; abel

lemma trSeed_zero (x : Blk d' → Finset (Fin p)) : trSeed (0 : GamR d' p) x = x := by
  funext b; simp [trSeed, translate_zero]

lemma mem_circS_blkPos (x : Blk d' → Finset (Fin p)) (b : Blk d') (t : Fin p) :
    blkPos b (0, t) ∈ circS x ↔ t ∈ x b := by
  simp only [circS, Finset.mem_filter, Finset.mem_univ, true_and, blk_blkPos]
  have : dPos (blkPos b (0, t)) = t := by
    simp only [dPos, blkPos]
    split_ifs <;> simp [colPos]
  rw [this]

lemma circS_injective : Function.Injective (circS : (Blk d' → Finset (Fin p)) → Finset (Vup d' p)) := by
  intro x y h
  funext b
  ext t
  rw [← mem_circS_blkPos x b t, ← mem_circS_blkPos y b t, h]

lemma shiftV_diag_pow_blkPos (b : Blk d') (a c : Fin p) (n : ℕ) :
    (shiftV (diagG : GamR d' p) ^ n) (blkPos b (a, c)) = blkPos b (a + (n : Fin p), c + (n : Fin p)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, shiftV_blkPos]
    simp only [diagG, shiftFin_eq_add, map_one]
    rw [Nat.cast_succ, add_assoc, add_assoc]

lemma fixed_iff (s : Finset (Vup d' p)) :
    (diagG : GamR d' p) +ᵥ s = s ↔ ∃ x, s = circS x := by
  constructor
  · intro hfix
    refine ⟨fun b => univ.filter fun t => blkPos b (0, t) ∈ s, ?_⟩
    ext v
    have hiter : ∀ n : ℕ, ∀ w, (shiftV (diagG : GamR d' p) ^ n) w ∈ s ↔ w ∈ s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro w; rw [pow_succ', Equiv.Perm.mul_apply, mem_of_fixed hfix, ih]
    simp only [circS, Finset.mem_filter, Finset.mem_univ, true_and]
    have hv := blkPos_eq_of_blk (rfl : blk v = blk v)
    have key := hiter (v.1.2 : ℕ) (blkPos (blk v) (0, dPos v))
    rw [shiftV_diag_pow_blkPos, Fin.cast_val_eq_self, zero_add, dPos, sub_add_cancel, ← hv] at key
    rw [dPos]
    exact key.symm.symm
  · rintro ⟨x, rfl⟩
    rw [vadd_circS, trSeed_diag]

/-- `T` as a sum over the seeds. -/
lemma T_eq_seeds :
    ∑ s : Finset (Vup d' p), (if (diagG : GamR d' p) +ᵥ s = s then fB d' p s else 0) =
      ∑ x : Blk d' → Finset (Fin p), fB d' p (circS x) := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_image (fun x _ y _ h => circS_injective h)]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fixed_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-! ### Constant seeds -/

omit hp in
lemma rankOne_of_const {x : Blk d' → Finset (Fin p)} {b : Blk d'} (hb : ¬ IsNonconst p (x b)) :
    RankOneBlock (binPt (circS x) : Vup d' p → ℤ) b := by
  classical
  simp only [IsNonconst, not_and_or, Finset.not_nonempty_iff_eq_empty, not_not] at hb
  rcases hb with h | h
  · refine ⟨fun _ => 0, fun _ => 0, fun v hv => ?_⟩
    simp [binPt, circS, hv, h]
  · refine ⟨fun _ => 1, fun _ => 1, fun v hv => ?_⟩
    simp [binPt, circS, hv, h]

lemma nonconst_of_fB (H : SecHyp d' p) {x : Blk d' → Finset (Fin p)} (hx : fB d' p (circS x) ≠ 0) (b : Blk d') :
    IsNonconst p (x b) := by
  by_contra h
  apply hx
  rw [fB, eval_Phi_eq_zero H.hd2 H.hde H.hdp (rankOne_of_const h), mul_zero]

/-! ### The tree normalisation -/

/-- The positions of the tree `𝖳'`: column block `0` and the first row block. -/
def treeE (hd : 1 ≤ d') (e : Blk d') : Prop := e.2 = 0 ∨ e.1 = ⟨0, hd⟩

/-- The tree seeds lie in `𝓑`. -/
def InB (𝓑 : Finset (Finset (Fin p))) (hd : 1 ≤ d') (x : Blk d' → Finset (Fin p)) : Prop :=
  ∀ e, treeE hd e → x e ∈ 𝓑

lemma uniq_c {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) {a : Finset (Fin p)} (ha : IsNonconst p a) :
    ∃! c : Fin p, translate a c ∈ 𝓑 := by
  obtain ⟨b, ⟨hb, c, rfl⟩, -⟩ := h𝓑.2 a ha
  refine ⟨c, hb, fun c' hc' => ?_⟩
  have h := reps_translate_inj h𝓑 hb hc' (c := c' - c) (c' := 0)
    (by rw [translate_translate, translate_zero, add_sub_cancel])
  exact sub_eq_zero.mp h.2

instance (𝓑 : Finset (Finset (Fin p))) (hd : 1 ≤ d') : DecidablePred (InB 𝓑 hd) := fun x => by
  unfold InB treeE; infer_instance

/-- The solutions `g` of the tree conditions `s_j - r_i = γ_e`. -/
def solG (hd : 1 ≤ d') (γ : Blk d' → ZMod p) (l : ZMod p) : GamR d' p :=
  (fun i => γ (⟨0, hd⟩, 0) + l - γ (i, 0), fun j => γ (⟨0, hd⟩, j) + l)

lemma count_g {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (hd : 1 ≤ d') {x : Blk d' → Finset (Fin p)}
    (hx : ∀ b, IsNonconst p (x b)) :
    (univ.filter fun g : GamR d' p => InB 𝓑 hd (trSeed g x)).card = p := by
  classical
  choose c hc huniq using fun b => uniq_c h𝓑 (hx b)
  set γ : Blk d' → ZMod p := fun b => ZMod.finEquiv p (c b)
  have hiff : ∀ g : GamR d' p, InB 𝓑 hd (trSeed g x) ↔ ∀ e, treeE hd e → g.2 e.2 - g.1 e.1 = γ e := by
    intro g
    simp only [InB, trSeed]
    refine forall_congr' fun e => imp_congr_right fun _ => ?_
    constructor
    · intro h
      have := huniq e _ h
      simp only [γ]
      rw [← this, map_sub, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    · intro h
      have : (ZMod.finEquiv p).symm (g.2 e.2) - (ZMod.finEquiv p).symm (g.1 e.1) = c e := by
        apply (ZMod.finEquiv p).injective
        rw [map_sub, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]; exact h
      rw [this]; exact hc e
  have himg : univ.filter (fun g : GamR d' p => InB 𝓑 hd (trSeed g x)) = univ.image (solG hd γ) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hiff]
    constructor
    · intro h
      refine ⟨g.1 ⟨0, hd⟩, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
      · have h1 := h (i, 0) (Or.inl rfl)
        have h2 := h (⟨0, hd⟩, 0) (Or.inl rfl)
        simp only [solG]
        simp only at h1 h2
        rw [← h2, ← h1]; ring
      · have h2 := h (⟨0, hd⟩, j) (Or.inr rfl)
        simp only [solG]
        simp only at h2
        rw [← h2]; ring
    · rintro ⟨l, rfl⟩ ⟨e1, e2⟩ he
      simp only [solG]
      rcases he with he | he
      · simp only at he; subst he; ring
      · simp only at he; subst he; ring
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro l l' h
  have := congrArg (fun g : GamR d' p => g.1 ⟨0, hd⟩) h
  simpa [solG] using this

/-- The translation of the seeds as an equivalence. -/
noncomputable def trSeedEquiv (g : GamR d' p) : (Blk d' → Finset (Fin p)) ≃ (Blk d' → Finset (Fin p)) where
  toFun := trSeed g
  invFun := trSeed (-g)
  left_inv x := by rw [← trSeed_add, neg_add_cancel, trSeed_zero]
  right_inv x := by rw [← trSeed_add, add_neg_cancel, trSeed_zero]

lemma fB_trSeed (H : SecHyp d' p) (g : GamR d' p) (x : Blk d' → Finset (Fin p)) :
    fB d' p (circS (trSeed g x)) = fB d' p (circS x) := by
  rw [← vadd_circS, fB_vadd H]

/-- **The tree normalisation.** `T = p^(2d-2) ∑_(x : tree seeds in 𝓑) (-1)^|C(x)| Φ(C(x))`. -/
theorem T_eq (H : SecHyp d' p) {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (hd : 1 ≤ d') :
    ∑ x : Blk d' → Finset (Fin p), fB d' p (circS x) =
      (p : ℤ) ^ (2 * d') * ∑ x : Blk d' → Finset (Fin p), (if InB 𝓑 hd x then fB d' p (circS x) else 0) := by
  classical
  set L := ∑ x : Blk d' → Finset (Fin p), (if InB 𝓑 hd x then fB d' p (circS x) else 0)
  have key : ∀ g : GamR d' p, L = ∑ x : Blk d' → Finset (Fin p),
      (if InB 𝓑 hd (trSeed g x) then fB d' p (circS x) else 0) := by
    intro g
    refine (Fintype.sum_equiv (trSeedEquiv g) _ _ fun x => ?_).symm
    simp only [trSeedEquiv, Equiv.coe_fn_mk, fB_trSeed H]
  have hsum : (Fintype.card (GamR d' p) : ℤ) * L = (p : ℤ) * ∑ x : Blk d' → Finset (Fin p), fB d' p (circS x) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, Finset.sum_congr rfl fun g _ => key g,
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    by_cases hx : fB d' p (circS x) = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [count_g h𝓑 hd (nonconst_of_fB H hx), mul_comm]
  have hcard : Fintype.card (GamR d' p) = p ^ (2 * d' + 1) := by
    simp only [GamR, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
    congr 1; ring
  rw [hcard, Nat.cast_pow, pow_succ, mul_assoc, mul_comm ((p : ℤ) ^ (2 * d')), mul_assoc] at hsum
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have := mul_left_cancel₀ hp0 hsum
  rw [← this, mul_comm]

/-- **Equation (4.1).** `D_(dp)/p^(e_d) ≡ ∑_(x : tree seeds in 𝓑) (-1)^|C(x)| Φ(C(x))` modulo `p`. -/
theorem D_tree (H : SecHyp d' p) {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (hd : 1 ≤ d') :
    ((D ((d' + 1) * p) / (p : ℤ) ^ eExp (d' + 1) : ℤ) : ZMod p) =
      ((∑ x : Blk d' → Finset (Fin p), (if InB 𝓑 hd x then fB d' p (circS x) else 0) : ℤ) : ZMod p) := by
  classical
  set L := ∑ x : Blk d' → Finset (Fin p), (if InB 𝓑 hd x then fB d' p (circS x) else 0)
  have hdeg : (PhiU d' p).totalDegree ≤ Fintype.card (Vup d' p) := totalDegree_projB_le _
  have hD := D_eq_Phi H.hd2 H.hde H.hdp
  rw [coeff_one_eq_sum_binary _ hdeg] at hD
  obtain ⟨A, hA⟩ := S_eq H
  have hS : ∑ s : Finset (Vup d' p), (-1 : ℤ) ^ (Fintype.card (Vup d' p) - s.card) * eval (binPt s) (PhiU d' p) =
      ∑ s : Finset (Vup d' p), fB d' p s := rfl
  rw [hS, hA, T_eq_seeds, T_eq H h𝓑 hd] at hD
  have he : eExp (d' + 1) = ((d' + 2).choose 2 + 1) + 2 * d' := by
    unfold eExp
    rw [show d' + 1 + 1 = d' + 2 from rfl]
    omega
  have hD' : D ((d' + 1) * p) = (p : ℤ) ^ eExp (d' + 1) * ((p : ℤ) * A + ((p : ℤ) - 1) ^ (2 * d') * L) := by
    rw [hD, he, pow_add, pow_succ]; ring
  have hp0 : (p : ℤ) ^ eExp (d' + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [hD', Int.mul_ediv_cancel_left _ hp0]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add, zero_sub, (even_two_mul d').neg_one_pow, one_mul]

end AlonTarsiFourP
