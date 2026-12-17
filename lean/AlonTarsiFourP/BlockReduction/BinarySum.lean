/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.Invariance

/-!
# Towards Proposition 4.3: `Φ = Π F / p^(q+1)` and its binary sum

* `PhiU d' p`: the polynomial `Φ = Π(F)/p^(q+1)` with integer coefficients (Lemma 4.1 (c)).
* `D_eq_Phi`: `D_(dp) = p^(q+1) [X^J] Φ`, and `[X^J] Φ = ∑_X (-1)^(r - |X|) Φ(X)` over the binary matrices (`Phi_coeff_eq_binary`).
* `Phi_eval_eq_zero`: Lemma 4.2 for `Φ`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ}

lemma projB_C_mul (c : ℤ) (F : MvPolynomial (Vup d' p) ℤ) : projB (C c * F) = C c * projB F := by
  ext m
  rw [coeff_projB, coeff_C_mul, coeff_C_mul, coeff_projB]
  split_ifs <;> simp

lemma sum_bdeg (m : Vup d' p →₀ ℕ) : ∑ b, bdeg m b = ∑ v, m v := by
  classical
  simp only [bdeg]
  exact Finset.sum_fiberwise univ blk (fun v => m v)

/-- The positions of the block `(i, j)`. -/
def blkPos (b : Blk d') (rs : Fin p × Fin p) : Vup d' p :=
  ((b.1, rs.1), if h : (b.2 : ℕ) = 0 then Sum.inr rs.2 else Sum.inl (⟨(b.2 : ℕ) - 1, by omega⟩, rs.2))

lemma blk_blkPos (b : Blk d') (rs : Fin p × Fin p) : blk (blkPos b rs) = b := by
  simp only [blkPos, blk]
  split_ifs with h
  · ext <;> simp [colBlock, Fin.ext_iff, h]
  · ext
    · rfl
    · simp only [colBlock, Sum.elim_inl, Fin.val_succ]; omega

lemma card_block (b : Blk d') : (univ.filter fun v : Vup d' p => blk v = b).card = p ^ 2 := by
  classical
  have : univ.filter (fun v : Vup d' p => blk v = b) = univ.image (blkPos b) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      obtain ⟨⟨i, r⟩, c⟩ := v
      refine ⟨(r, colPos c), ?_⟩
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
    · rintro ⟨rs, -, rfl⟩
      exact blk_blkPos b rs
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  intro rs rs' h
  simp only [blkPos, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  split_ifs at h2 with hb
  · exact Prod.ext (by simpa using h1) (Sum.inr_injective h2)
  · exact Prod.ext (by simpa using h1) (by simpa using h2)

lemma bdeg_oneExp (b : Blk d') : bdeg (oneExp (Vup d' p)) b = p ^ 2 := by
  simp only [bdeg, oneExp, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_block b

/-! ### `Φ` -/

/-- `F/p^e`, coefficientwise. -/
noncomputable def divPolyB {σ : Type*} (F : MvPolynomial σ ℤ) (c : ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ F.support, monomial m (F.coeff m / c)

lemma divPoly_spec {σ : Type*} {F : MvPolynomial σ ℤ} {c : ℤ} (h : C c ∣ F) : F = C c * divPolyB F c := by
  classical
  obtain ⟨G, rfl⟩ := h
  ext m
  simp only [coeff_C_mul]
  rw [divPolyB, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rw [coeff_C_mul, Int.mul_ediv_cancel' (dvd_mul_right _ _)]
  · have h0 := notMem_support_iff.mp hm
    rw [coeff_C_mul] at h0
    rw [h0, mul_zero]

variable (d' p) in
/-- `Φ = Π(F)/p^(q+1)`, `q = binom(d+1, 2)`, `d = d' + 1`. -/
noncomputable def PhiU : MvPolynomial (Vup d' p) ℤ :=
  projB (divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1)))

variable [hp : Fact p.Prime]

lemma Flow_eq_C_mul (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) :
    Flow (UB d' p) p = C ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) *
      divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) := by
  refine divPoly_spec ?_
  have h := lemma41c (U := UB d' p) (d := d' + 1)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel]) hd2 hde (by omega)
  rwa [← map_pow] at h

lemma projB_Flow (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) :
    projB (Flow (UB d' p) p) = C ((p : ℤ) ^ ((d' + 2).choose 2 + 1)) * PhiU d' p := by
  conv_lhs => rw [Flow_eq_C_mul hd2 hde hdp]
  rw [projB_C_mul, PhiU]

/-- `D_(dp) = p^(q+1) [X^J] Φ`. -/
theorem D_eq_Phi (hd2 : 2 ≤ d' + 1) (hde : Even (d' + 1)) (hdp : d' + 2 < p) :
    D ((d' + 1) * p) = (p : ℤ) ^ ((d' + 2).choose 2 + 1) * (PhiU d' p).coeff (oneExp (Vup d' p)) := by
  have hcard : Fintype.card (Fin ((d' + 1) * p)) = Fintype.card (Idx (UB d' p) p) := by
    simp [Idx, UB]; ring
  obtain e := Fintype.equivOfCardEq hcard
  rw [D_eq_coeff_Flow e (by simp [UB]; ring)]
  have h := congrArg (fun P => P.coeff (oneExp (Vup d' p))) (projB_Flow hd2 hde hdp)
  rw [coeff_projB, if_pos (fun b => bdeg_oneExp b), coeff_C_mul] at h
  exact h

omit hp in
lemma totalDegree_projB_le (F : MvPolynomial (Vup d' p) ℤ) :
    (projB F).totalDegree ≤ Fintype.card (Vup d' p) := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hm' : ∀ b, bdeg m b = p ^ 2 := by
    by_contra h
    rw [MvPolynomial.mem_support_iff, coeff_projB, if_neg h] at hm
    exact hm rfl
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← sum_bdeg, Finset.sum_congr rfl fun b _ => hm' b,
    Finset.sum_const, smul_eq_mul, Finset.card_univ]
  simp only [Vup, UB, Blk, Idx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  apply le_of_eq; ring

end AlonTarsiFourP
