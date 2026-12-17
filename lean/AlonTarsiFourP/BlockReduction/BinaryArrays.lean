/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.RowProjection

/-!
# `D_(dp)/p^(e_d)` as a sum over binary `d × d` arrays

* `card_circS`: `|C(x)| = p ∑_b |x_b|`.
* `Gm_isHomogeneous`: `G_𝓜` is homogeneous of degree `n`.
* `arrEquiv`: binary rows `S` of row `1` and upper seeds `x` are the binary `d × d` arrays.
* `D_array`: `D_(dp)/p^(e_d) ≡ ∑_A (-1)^|A| (projP (G_𝓜(σZ)))(A)` modulo `p`, the sum over the binary arrays whose
  seeds on the tree positions of the upper rows lie in `𝓑`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [hp : Fact p.Prime]

lemma dPos_blkPos (b : Blk d') (r c : Fin p) : dPos (blkPos b (r, c)) = c - r := by
  simp only [dPos, blkPos]
  split_ifs <;> simp [colPos]

lemma card_circS (x : Blk d' → Finset (Fin p)) : (circS x).card = p * ∑ b, (x b).card := by
  classical
  rw [circS, Finset.card_eq_sum_card_fiberwise (f := blk) (t := univ) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have himg : (univ.filter fun v : Vup d' p => dPos v ∈ x (blk v)).filter (fun v => blk v = b) =
      (univ.filter fun rs : Fin p × Fin p => rs.2 - rs.1 ∈ x b).image (blkPos b) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(v.1.2, colPos v.2), ?_, (blkPos_eq_of_blk h2).symm⟩
      rw [← h2]; simpa [dPos] using h1
    · rintro ⟨rs, hrs, rfl⟩
      rw [blk_blkPos, dPos_blkPos]
      exact ⟨hrs, rfl⟩
  have hinj : Function.Injective (blkPos b : Fin p × Fin p → Vup d' p) := by
    intro rs rs' h
    have h1 : (blkPos b rs).1.2 = (blkPos b rs').1.2 := by rw [h]
    have h2 : colPos (blkPos b rs).2 = colPos (blkPos b rs').2 := by rw [h]
    have e1 : ∀ rs : Fin p × Fin p, (blkPos b rs).1.2 = rs.1 := fun rs => rfl
    have e2 : ∀ rs : Fin p × Fin p, colPos (blkPos b rs).2 = rs.2 := by
      intro rs; simp only [blkPos]; split_ifs <;> rfl
    rw [e1, e1] at h1; rw [e2, e2] at h2
    exact Prod.ext h1 h2
  rw [himg, Finset.card_image_of_injective _ hinj]
  have himg2 : (univ.filter fun rs : Fin p × Fin p => rs.2 - rs.1 ∈ x b) =
      (univ ×ˢ x b).image (fun rt : Fin p × Fin p => (rt.1, rt.2 + rt.1)) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · intro h; exact ⟨(r, c - r), h, by simp⟩
    · rintro ⟨⟨r', t⟩, ht, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using ht
  rw [himg2, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  intro a a' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by have := h.2; rw [h.1] at this; exact add_right_cancel this)

lemma Gm_isHomogeneous (H : SecHyp d' p) (𝓜 : Finset (Prof p ((d' + 1) * p))) :
    (Gm 𝓜).IsHomogeneous ((d' + 1) * p) := by
  have hmon : ∀ m : Fin p → ℕ, ∑ t, m t = (d' + 1) * p →
      (divMonomial m : MvPolynomial (Fin p) (ZMod p)).IsHomogeneous ((d' + 1) * p) := by
    intro m hm
    refine isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum]; simpa using hm
  have hCm : ∀ (a : ZMod p) {P : MvPolynomial (Fin p) (ZMod p)} {n : ℕ}, P.IsHomogeneous n →
      (C a * P).IsHomogeneous n := by
    intro a P n hP
    simpa using (isHomogeneous_C (Fin p) a).mul hP
  refine IsHomogeneous.sub (hCm _ (hmon _ (by simp [mul_comm]))) ?_
  refine IsHomogeneous.sum _ _ _ fun m _ => ?_
  by_cases h0 : (hZ d' p m : ZMod p) = 0
  · rw [h0, map_zero, zero_mul]; exact isHomogeneous_zero _ _ _
  · exact hCm _ (hmon _ (hZ_ne_zero_imp H h0).2)

/-- The binary arrays from a binary row `S` and upper seeds `x`. -/
def arrEquiv (hd : 1 ≤ d') :
    Finset (Idx (UB d' p) p) × (Blk d' → Finset (Fin p)) ≃ (Fin (d' + 1) × Fin (d' + 1) → Finset (Fin p)) where
  toFun Sx := arrQ hd Sx.1 Sx.2
  invFun A := (univ.filter fun c => colPos c ∈ A (1, colBlock c), fun b => A ((1 : Fin (d' + 1)).succAbove b.1, b.2))
  left_inv Sx := by
    obtain ⟨S, x⟩ := Sx
    ext1
    · ext c; simp [arrQ, idxOf_colBlock]
    · funext b
      simp [arrQ, succAbove_one_ne hd, xrowInv_succAbove_one]
  right_inv A := by
    funext e
    by_cases he : e.1 = 1
    · obtain ⟨r, j⟩ := e
      simp only at he; subst he
      ext t; simp [arrQ, colBlock_idxOf, colPos_idxOf]
    · obtain ⟨r, j⟩ := e
      simp only at he
      simp [arrQ, he, succAbove_one_xrowInv hd he]

lemma card_arrQ (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (x : Blk d' → Finset (Fin p)) :
    ∑ e, (arrQ hd S x e).card = S.card + ∑ b, (x b).card := by
  classical
  rw [Fintype.sum_prod_type, Fin.sum_univ_succAbove _ (1 : Fin (d' + 1))]
  congr 1
  · simp only [arrQ, if_true]
    have h1 := sum_idx (d' := d') (p := p) (M := ℕ) (fun j t => if idxOf j t ∈ S then 1 else 0)
    simp only [idxOf_colBlock] at h1
    calc ∑ j, (univ.filter fun t => idxOf j t ∈ S).card
        = ∑ j, ∑ t, (if idxOf j t ∈ S then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
      _ = ∑ c, (if c ∈ S then 1 else 0) := h1.symm
      _ = S.card := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [arrQ, succAbove_one_ne hd, xrowInv_succAbove_one]

/-- The upper part of an array. -/
def arrX (A : Fin (d' + 1) × Fin (d' + 1) → Finset (Fin p)) (b : Blk d') : Finset (Fin p) :=
  A ((1 : Fin (d' + 1)).succAbove b.1, b.2)

lemma arrX_arrQ (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (x : Blk d' → Finset (Fin p)) :
    arrX (arrQ hd S x) = x := by
  funext b; simp [arrX, arrQ, succAbove_one_ne hd, xrowInv_succAbove_one]

lemma projSeed_C_mul (n : ℕ) (a : ZMod p) (Q : SeedP d' p) : projSeed n (C a * Q) = C a * projSeed n Q := by
  ext m; rw [coeff_C_mul, coeff_projSeed, coeff_projSeed, coeff_C_mul]; split_ifs <;> simp

lemma odd_p (H : SecHyp d' p) : Odd p := by
  rcases hp.out.eq_two_or_odd' with h | h
  · have := H.hdp; omega
  · exact h

lemma sign_circ (H : SecHyp d' p) (x : Blk d' → Finset (Fin p)) :
    (((-1 : ℤ) ^ (Fintype.card (Vup d' p) - (circS x).card) : ℤ) : ZMod p) = (-1) ^ (∑ b, (x b).card) := by
  have hE : Even (Fintype.card (Vup d' p)) := by
    have : Fintype.card (Vup d' p) = (d' * p) * ((d' + 1) * p) := by
      simp only [Vup, UB, Idx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring
    rw [this]; exact (H.hde.mul_right p).mul_left _
  have hle : (circS x).card ≤ Fintype.card (Vup d' p) := Finset.card_le_univ _
  rw [card_circS] at hle ⊢
  push_cast
  obtain ⟨E, hE'⟩ := hE
  have h1 : (-1 : ZMod p) ^ (Fintype.card (Vup d' p) - p * ∑ b, (x b).card) =
      (-1) ^ (p * ∑ b, (x b).card) := by
    have h2 : (-1 : ZMod p) ^ (Fintype.card (Vup d' p) - p * ∑ b, (x b).card) *
        (-1) ^ (p * ∑ b, (x b).card) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, hE', ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h3 : (-1 : ZMod p) ^ (p * ∑ b, (x b).card) * (-1) ^ (p * ∑ b, (x b).card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ZMod p) ^ (Fintype.card (Vup d' p) - p * ∑ b, (x b).card)
        = (-1 : ZMod p) ^ (Fintype.card (Vup d' p) - p * ∑ b, (x b).card) *
            ((-1) ^ (p * ∑ b, (x b).card) * (-1) ^ (p * ∑ b, (x b).card)) := by rw [h3, mul_one]
      _ = (-1) ^ (p * ∑ b, (x b).card) := by rw [← mul_assoc, h2, one_mul]
  rw [h1, pow_mul, (odd_p H).neg_one_pow]

/-- **`D_(dp)/p^(e_d)` as a sum over binary arrays.** -/
theorem D_array (H : SecHyp d' p) {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (hd : 1 ≤ d')
    {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜) :
    ((D ((d' + 1) * p) / (p : ℤ) ^ eExp (d' + 1) : ℤ) : ZMod p) =
      ∑ A : Fin (d' + 1) × Fin (d' + 1) → Finset (Fin p), (if InB 𝓑 hd (arrX A) then
        (-1 : ZMod p) ^ (∑ e, (A e).card) * eval (seedPtB A) (projP (fun _ => True) (psiOf (Gm 𝓜))) else 0) := by
  classical
  have hN : Fintype.card (Idx (UB d' p) p) = (d' + 1) * p := card_Idx
  have hNe : Even (Fintype.card (Idx (UB d' p) p)) := by rw [hN]; exact H.hde.mul_right p
  set Ψ := psiOf (d' := d') (Gm 𝓜)
  have hGm := Gm_isHomogeneous H 𝓜
  rw [D_tree H h𝓑 hd, Int.cast_sum]
  -- the summand for fixed upper seeds
  have hx : ∀ x : Blk d' → Finset (Fin p), (((if InB 𝓑 hd x then fB d' p (circS x) else 0 : ℤ)) : ZMod p) =
      ∑ S : Finset (Idx (UB d' p) p), (if InB 𝓑 hd x then (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        (-1) ^ (∑ b, (x b).card) * eval (seedPtB (arrQ hd S x)) (projP (fun _ => True) Ψ) else 0) := by
    intro x
    by_cases hB : InB 𝓑 hd x
    · simp only [hB, if_true]
      rw [fB, Int.cast_mul, sign_circ H, phi_circ H h𝓜, Rbar_eq H, projSeed_sum, map_sum, Finset.mul_sum]
      have hrow := insert_row1 hd x Ψ (fun m hm => (psiOf_row hGm m hm).le)
      have hterm : ∀ S : Finset (Idx (UB d' p) p),
          eval (seedPt x) (projSeed p ((-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * aeval (sigmaS S) (Gm 𝓜))) =
            (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * eval (seedPtB (arrQ hd S x))
              (projP (fun e => thetaX hd e ≠ none) Ψ) := by
        intro S
        have hC : (-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) = C ((-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card)) := by simp
        have hev := evS_psiOf hd S hGm
        rw [hN.symm, hNe.neg_one_pow, one_mul] at hev
        rw [hC, projSeed_C_mul, map_mul, eval_C, ← hev, eval_projSeed_evS]
      simp only [hterm]
      rw [← Finset.mul_sum, hrow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    · simp [hB]
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
  rw [← Fintype.sum_prod_type' (fun S x => if InB 𝓑 hd x then (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
      (-1) ^ (∑ b, (x b).card) * eval (seedPtB (arrQ hd S x)) (projP (fun _ => True) Ψ) else 0)]
  refine Fintype.sum_equiv (arrEquiv hd) _ _ fun q => ?_
  obtain ⟨S, x⟩ := q
  simp only [arrEquiv, Equiv.coe_fn_mk, arrX_arrQ, card_arrQ]
  split_ifs
  · congr 1
    have hle : S.card ≤ Fintype.card (Idx (UB d' p) p) := Finset.card_le_univ S
    rw [pow_add]
    congr 1
    obtain ⟨E, hE⟩ := hNe
    have h2 : (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * (-1) ^ S.card = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, hE, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h3 : (-1 : ZMod p) ^ S.card * (-1) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) = (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * ((-1) ^ S.card * (-1) ^ S.card) := by
          rw [h3, mul_one]
      _ = (-1) ^ S.card := by rw [← mul_assoc, h2, one_mul]
  · rfl

end AlonTarsiFourP
