/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.LongCyclesTwisted

/-!
# Corollary 3.9 (long cycles)

`longCycles`: for `n = p^r`, `r ≥ 1`, and a profile `m` with border `s` and all entries less than `p`, the cyclic
`n × n` table `C_n(m)` with the entries `m_j` at the positions `(i, i + j)` satisfies
`G_s(C_n(m))/p^B(s) ≡ h_s(m) (mod p)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

lemma mapDomain_apply_of_injOn {σ τ : Type*} [Fintype σ] [DecidableEq τ] {S : Set σ} {f : σ → τ}
    (hf : Set.InjOn f S) {μ : σ →₀ ℕ} (hμ : ∀ v, μ v ≠ 0 → v ∈ S) {v : σ} (hv : v ∈ S) :
    Finsupp.mapDomain f μ (f v) = μ v := by
  classical
  rw [mapDomain_apply_sum, sum_eq_single v]
  · intro u hu huv
    rw [mem_filter] at hu
    by_contra h0
    exact huv (hf (hμ u h0) hv hu.2)
  · intro hv'; simp at hv'

lemma coeff_H_toExp {s : ℕ} {m : Fin p → ℕ} (hm : m ∈ profiles p s) :
    (H p s).coeff (toExp m) = hcoef p s m * (∏ j, ((m j)! : ZMod p))⁻¹ := by
  classical
  rw [H, MvPolynomial.coeff_sum, sum_eq_single m]
  · rw [divMonomial, coeff_C_mul, coeff_monomial, if_pos rfl]
  · intro μ _ hμ
    rw [divMonomial, coeff_C_mul, coeff_monomial, if_neg, mul_zero]
    intro h
    exact hμ (funext fun j => by have := congrArg (fun f => f j) h; simpa using this)
  · intro h; exact absurd hm h

variable {c : ℕ} [NeZero c]

lemma prod_mBlk_factorial (m : Fin p → ℕ) :
    ∏ u : Fin c, ∏ v : Fin c, ∏ k : Fin p, ((mBlk m u v k)! : ZMod p) = (∏ j, ((m j)! : ZMod p)) ^ c := by
  have h1 : ∀ u : Fin c, ∏ v : Fin c, ∏ k : Fin p, ((mBlk m u v k)! : ZMod p) = ∏ j, ((m j)! : ZMod p) := by
    intro u
    rw [← Fintype.prod_prod_type' (fun v k => ((mBlk m u v k)! : ZMod p))]
    rw [show (∏ x : Fin c × Fin p, ((mBlk m u x.1 x.2)! : ZMod p)) =
      ∏ y : Fin (p * c), ((mN m (y - phiE (u, 0)).val)! : ZMod p) from Fintype.prod_equiv phiE _ _ (fun x => rfl)]
    refine Eq.trans (Fintype.prod_equiv (Equiv.subRight (phiE (u, 0))) _ (fun y => ((mN m y.val)! : ZMod p))
      (fun y => rfl)) ?_
    rw [Fin.prod_univ_eq_prod_range (fun k => ((mN m k)! : ZMod p)) (p * c)]
    rw [← prod_subset (range_subset_range.2 (Nat.le_mul_of_pos_right p (NeZero.pos c)))]
    · rw [← Fin.prod_univ_eq_prod_range (fun k => ((mN m k)! : ZMod p)) p]
      refine prod_congr rfl fun j _ => ?_
      simp [mN, j.isLt]
    · intro k _ hk
      rw [mem_range, not_lt] at hk
      simp [mN, show ¬ k < p by omega]
  simp only [h1, prod_const, card_univ, Fintype.card_fin]

/-- **Corollary 3.9.** -/
theorem longCycles (hp2 : p ≠ 2) {r : ℕ} (hr : 1 ≤ r) {s : ℕ} (hs : s ≤ (p - 1) * p) (m : Fin p → ℕ)
    (hm : ∀ j, m j < p) (hsum : ∑ j, m j = s) :
    ((G s (cycT (p ^ r) m) / (p : ℤ) ^ B p p s : ℤ) : ZMod p) = hcoef p s m := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases Nat.eq_zero_or_pos r' with h0 | hr'
  · subst h0
    rw [zero_add, pow_one, cycT_p]
    rfl
  set c := p ^ r' with hc
  haveI : NeZero c := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hpc : p ≤ c := Nat.le_self_pow (by omega) p
  have hodd : Odd c := (hp.out.odd_of_ne_two hp2).pow
  set w := p - 1 with hw
  have hw1 : w + 1 = p := Nat.sub_add_cancel hp.out.one_le
  rw [show p ^ (r' + 1) = p * c from pow_succ' p r', G_eq_Gt, ← Gt_reindex s phiE, cycT_submatrix]
  obtain ⟨-, hsev⟩ := severalBlocks (κ := Fin c) hs (mBlk m)
  rw [hsev, prod_mBlk_factorial]
  -- the coefficient
  set mW : Fin (w + 1) → ℕ := fun j => m ⟨j.val, by omega⟩ with hmW
  have hsupp : ∀ v, expoG (mBlk (c := c) m) v ≠ 0 → v ∈ SL (p := p) (c := c) (w := w) := by
    intro v hv
    simp only [expoG, Finsupp.coe_equivFunOnFinite_symm, mBlk, mN] at hv
    show stc v.1.1 v.1.2 v.2 < w + 1
    by_contra h
    exact hv (dif_neg (by omega))
  have hmap : Finsupp.mapDomain (fL (c := c) (w := w) (p := p)) (expoG (mBlk m)) = unpsiN (toExp mW) := by
    ext ⟨i, j⟩
    set v₀ : (Fin c × Fin c) × Fin p := ((i, i + stp j), ⟨wrapN i j, wrapN_lt i j⟩) with hv₀
    have hst : stc v₀.1.1 v₀.1.2 v₀.2 = j.val := (stc_stp hw1 hpc i j _).2 rfl
    have hv₀S : v₀ ∈ SL (p := p) (c := c) (w := w) := by
      show stc v₀.1.1 v₀.1.2 v₀.2 < w + 1
      rw [hst]; exact j.isLt
    have hf : fL v₀ = (i, j) := by
      refine Prod.ext rfl (Fin.ext ?_)
      show stc v₀.1.1 v₀.1.2 v₀.2 % (w + 1) = j.val
      rw [hst, Nat.mod_eq_of_lt j.isLt]
    rw [← hf, mapDomain_apply_of_injOn (injOn_fL hw1 hpc) hsupp hv₀S, hf]
    simp only [expoG, Finsupp.coe_equivFunOnFinite_symm, mBlk, unpsiN_apply, toExp_apply, hmW]
    rw [hst, mN, dif_pos (by omega)]
  have hcoef1 : (aeval (fun d => (xsG (Fin c) p).det.coeff d) (H p s)).coeff (expoG (mBlk m)) =
      (aeval (fun d : Fin p => zN c w p d.val) (H p s)).coeff (unpsiN (toExp mW)) := by
    have hspec : ∀ F, (aeval (fun v => if v ∈ SL (p := p) (c := c) (w := w) then
        (X (fL v) : MvPolynomial (Fin c × Fin (w + 1)) (ZMod p)) else 0)) F = specL (p := p) (c := c) (w := w) F :=
      fun F => rfl
    rw [← coeff_aeval_partial (SL (p := p) (c := c) (w := w)) fL (injOn_fL hw1 hpc) _ _ hsupp, hspec, hmap,
      ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [specL_det_coeff hw1 hpc]
  rw [hcoef1, ← coeff_PhiN, PhiN_aeval_zN hc (by omega) hodd]
  -- the restriction to `Fin (w + 1)` is a relabelling
  let e : Fin p → Fin (w + 1) := fun d => ⟨d.val, by omega⟩
  have he_inj : Function.Injective e := fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)
  have hren : (aeval (fun d : Fin p => if h : d.val < w + 1 then (X ⟨d.val, h⟩ : MvPolynomial (Fin (w + 1)) (ZMod p))
      else 0) (H p s)) = rename e (H p s) := by
    rw [show (fun d : Fin p => if h : d.val < w + 1 then (X ⟨d.val, h⟩ : MvPolynomial (Fin (w + 1)) (ZMod p))
      else 0) = fun d => X (e d) from funext fun d => dif_pos (by omega)]
    have : (aeval fun d => (X (e d) : MvPolynomial (Fin (w + 1)) (ZMod p))) = rename e :=
      MvPolynomial.algHom_ext fun d => by rw [aeval_X, rename_X]
    rw [this]
  have hexp : Finsupp.mapDomain e (toExp m) = toExp mW := by
    ext j
    have : j = e ⟨j.val, by omega⟩ := Fin.ext rfl
    rw [this, Finsupp.mapDomain_apply_of_injective he_inj]
    rfl
  have hprof : m ∈ profiles p s := by
    rw [profiles, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun j => mem_range.2 (hm j), hsum⟩
  rw [hren, ← hexp, coeff_rename_mapDomain _ he_inj, coeff_H_toExp hprof]
  have ha : (∏ j, ((m j)! : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => factorial_ne_zero_zmod (hm j)
  rw [hc, ZMod.pow_card_pow, mul_comm (hcoef p s m), ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

end AlonTarsiFourP
