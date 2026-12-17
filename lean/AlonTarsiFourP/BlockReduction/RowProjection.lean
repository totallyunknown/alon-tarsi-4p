/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.RowDegree

/-!
# Projection on row `1` under the binary sum

If every monomial of `P` has degree at most `n` in the `n` variables of row `1`, then under the binary sum over row `1`
only the monomials using every variable of row `1` exactly once survive; these have degree `p` in every seed of row
`1`, so the projection onto degree `p` may be extended to row `1` (`insert_row1`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [hp : Fact p.Prime]

lemma eval_binPt_monomial {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Finset σ) (m : σ →₀ ℕ) :
    eval (binPt S : σ → ZMod p) (monomial m 1) = if ∀ c, m c ≠ 0 → c ∈ S then 1 else 0 := by
  classical
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), one_mul]
  split_ifs with h
  · refine Finset.prod_eq_one fun c _ => ?_
    by_cases hc : m c = 0
    · rw [hc, pow_zero]
    · simp [binPt, h c hc]
  · push Not at h
    obtain ⟨c, hc, hcS⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [binPt, hcS, zero_pow hc])

/-- The row `1` part of a monomial, indexed by the columns. -/
noncomputable def row1 (m : (Fin (d' + 1) × Fin (d' + 1)) × Fin p →₀ ℕ) : Idx (UB d' p) p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun c => m ((1, colBlock c), colPos c)

lemma sum_binary_row1 (hd : 1 ≤ d') (x : Blk d' → Finset (Fin p)) (m : (Fin (d' + 1) × Fin (d' + 1)) × Fin p →₀ ℕ)
    (c : ZMod p) :
    ∑ S : Finset (Idx (UB d' p) p), (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        eval (seedPtB (arrQ hd S x)) (monomial m c) =
      c * (if ∀ v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p, v.1.1 ≠ 1 → m v ≠ 0 →
          v.2 ∈ x (xrowInv hd v.1.1, v.1.2) then 1 else 0) * ∏ c', (if row1 m c' = 0 then 0 else 1) := by
  classical
  have hsplit : ∀ S : Finset (Idx (UB d' p) p), eval (seedPtB (arrQ hd S x)) (monomial m c) =
      c * (if ∀ v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p, v.1.1 ≠ 1 → m v ≠ 0 →
          v.2 ∈ x (xrowInv hd v.1.1, v.1.2) then 1 else 0) * eval (binPt S) (monomial (row1 m) 1) := by
    intro S
    rw [eval_seedPtB_monomial, eval_binPt_monomial]
    have hiff : (∀ v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p, m v ≠ 0 → v.2 ∈ arrQ hd S x v.1) ↔
        (∀ v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p, v.1.1 ≠ 1 → m v ≠ 0 →
          v.2 ∈ x (xrowInv hd v.1.1, v.1.2)) ∧ ∀ c', row1 m c' ≠ 0 → c' ∈ S := by
      constructor
      · intro h
        refine ⟨fun v hv hm => by have := h v hm; simpa [arrQ, hv] using this, fun c' hc' => ?_⟩
        have := h ((1, colBlock c'), colPos c') hc'
        simpa [arrQ, idxOf_colBlock] using this
      · rintro ⟨h1, h2⟩ v hm
        by_cases hv : v.1.1 = 1
        · simp only [arrQ, hv, if_true, Finset.mem_filter, Finset.mem_univ, true_and]
          apply h2
          simp only [row1, Finsupp.coe_equivFunOnFinite_symm, colBlock_idxOf, colPos_idxOf]
          obtain ⟨⟨r, j⟩, t⟩ := v
          simp only at hv
          subst hv
          exact hm
        · simp only [arrQ, hv, if_false]
          exact h1 v hv hm
    by_cases h1 : ∀ v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p, v.1.1 ≠ 1 → m v ≠ 0 →
        v.2 ∈ x (xrowInv hd v.1.1, v.1.2)
    · by_cases h2 : ∀ c', row1 m c' ≠ 0 → c' ∈ S
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 (hiff.mp h).2), if_neg h2]; ring
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1]; ring
  simp_rw [hsplit]
  rw [← sum_binary_monomial (R := ZMod p) (row1 m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma row1_full {m : (Fin (d' + 1) × Fin (d' + 1)) × Fin p →₀ ℕ}
    (hle : ∑ j, ∑ t, m ((1, j), t) ≤ (d' + 1) * p) (hfull : ∀ c', row1 m c' ≠ 0) (j : Fin (d' + 1)) :
    posDeg m (1, j) = p := by
  classical
  have hsum : ∑ c', row1 m c' = ∑ j, ∑ t, m ((1, j), t) := by
    have := sum_idx (d' := d') (p := p) (M := ℕ) (fun j t => m ((1, j), t))
    rw [← this]; rfl
  have hone : ∀ c', row1 m c' = 1 := by
    have h1 : ∑ c' : Idx (UB d' p) p, (row1 m c' - 1) = 0 := by
      have h2 : ∑ c' : Idx (UB d' p) p, (row1 m c' - 1) + Fintype.card (Idx (UB d' p) p) = ∑ c', row1 m c' := by
        rw [Finset.card_univ.symm, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c' _ => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hfull c'))
      have := card_Idx (d' := d') (p := p)
      omega
    intro c'
    have := (Finset.sum_eq_zero_iff.mp h1) c' (Finset.mem_univ _)
    have := hfull c'
    omega
  rw [posDeg_eq]
  have : ∀ t, m ((1, j), t) = 1 := by
    intro t
    have := hone (idxOf j t)
    simpa [row1, colBlock_idxOf, colPos_idxOf] using this
  simp [this]

theorem insert_row1 (hd : 1 ≤ d') (x : Blk d' → Finset (Fin p)) (P : SeedQ d' p)
    (hP : ∀ m ∈ P.support, ∑ j, ∑ t, m ((1, j), t) ≤ (d' + 1) * p) :
    ∑ S : Finset (Idx (UB d' p) p), (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        eval (seedPtB (arrQ hd S x)) (projP (fun e => thetaX hd e ≠ none) P) =
      ∑ S : Finset (Idx (UB d' p) p), (-1 : ZMod p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        eval (seedPtB (arrQ hd S x)) (projP (fun _ => True) P) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [projP_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [projP_monomial, projP_monomial]
  by_cases hT : ∀ e, True → posDeg m e = p
  · rw [if_pos hT, if_pos (fun e _ => hT e trivial)]
  · rw [if_neg hT]
    split_ifs with hW
    · rw [sum_binary_row1]
      have : ∏ c', (if row1 m c' = 0 then (0 : ZMod p) else 1) = 0 := by
        by_contra hne
        apply hT
        have hfull : ∀ c', row1 m c' ≠ 0 := by
          intro c' hc'
          apply hne
          exact Finset.prod_eq_zero (Finset.mem_univ c') (by simp [hc'])
        intro e _
        by_cases he : e.1 = 1
        · obtain ⟨r, j⟩ := e
          simp only at he
          subst he
          exact row1_full (hP m hm) hfull j
        · exact hW e (by simp [thetaX, he])
      rw [this, mul_zero]
      simp
    · simp

end AlonTarsiFourP
