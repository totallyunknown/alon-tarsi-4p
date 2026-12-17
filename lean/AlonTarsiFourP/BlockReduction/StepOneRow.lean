/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.FrobeniusRoot
import AlonTarsiFourP.BlockReduction.RowIdentity

/-!
# A row of binary seeds for `a_m(L)` (Step 1 of Theorem 4.6)

With the row identity and the binary formula over the `n` variables of a further row,
`a_m(L) = ∑_(S ⊆ [n]) (-1)^(n - |S|) (x^m/m!)(σ_S)` modulo `p` for profiles `m` with entries less than `p`, where
`σ_S = (∑_(c ∈ S) L_(c t))_t` (`red_aCoef`). Hence `Rbar = ∑_S (-1)^(n-|S|) G_𝓜(σ_S)` (`Rbar_eq`) with
`G_𝓜 = η x^(d𝟏)/(d𝟏)! - ∑_(m ∈ 𝓜) h(m) x^m/m!`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {d' p : ℕ} [hp : Fact p.Prime]

/-- `σ_S = (∑_(c ∈ S) L_(c t))_t` over `𝔽_p`. -/
noncomputable def sigmaS (S : Finset (Idx (UB d' p) p)) (t : Fin p) : SeedP d' p := ∑ c ∈ S, red (Lc d' p c t)

lemma red_aCoef_eq (m : Fin p → ℕ) : red (aCoef (Lc d' p) m) = aCoef (fun c t => red (Lc d' p c t)) m := by
  rw [aCoef, aCoef, red, ← coeff_map]
  congr 1
  simp only [map_prod, map_sum, map_mul, map_C, map_X]

lemma red_aCoef {m : Fin p → ℕ} (hm : ∀ t, m t < p) (hs : ∑ t, m t = Fintype.card (Idx (UB d' p) p)) :
    red (aCoef (Lc d' p) m) = ∑ S : Finset (Idx (UB d' p) p),
      (-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * aeval (sigmaS S) (divMonomial m) := by
  classical
  set L : Idx (UB d' p) p → Fin p → SeedP d' p := fun c t => red (Lc d' p c t)
  set P : MvPolynomial (Idx (UB d' p) p) (SeedP d' p) := ∏ t, (∑ c, C (L c t) * X c) ^ m t
  have hrow := row_identity L m
  have hdeg : P.totalDegree ≤ Fintype.card (Idx (UB d' p) p) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← hs]
    refine Finset.sum_le_sum fun t _ => ?_
    refine (totalDegree_pow _ _).trans ?_
    have : (∑ c, C (L c t) * X c : MvPolynomial (Idx (UB d' p) p) (SeedP d' p)).totalDegree ≤ 1 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp [totalDegree_C, totalDegree_X]
    calc m t • (∑ c, C (L c t) * X c : MvPolynomial (Idx (UB d' p) p) (SeedP d' p)).totalDegree ≤ m t • 1 :=
          Nat.mul_le_mul_left _ this
      _ = m t := by simp
  rw [coeff_one_eq_sum_binary P hdeg] at hrow
  have hfac : ((∏ t, (m t)! : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by have := hm t; omega)
  have heval : ∀ S : Finset (Idx (UB d' p) p), eval (binPt S) P = ∏ t, sigmaS S t ^ m t := by
    intro S
    simp only [P, map_prod, map_pow, map_sum, map_mul, eval_C, eval_X, binPt, sigmaS, L]
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp
  have hdiv : ∀ S : Finset (Idx (UB d' p) p), aeval (sigmaS S) (divMonomial m) =
      C (((∏ t, (m t)! : ℕ) : ZMod p)⁻¹) * ∏ t, sigmaS S t ^ m t := by
    intro S
    rw [divMonomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [toExp_apply, Nat.cast_prod]
    rfl
  rw [red_aCoef_eq]
  simp_rw [hdiv, heval] at *
  rw [show aCoef L m = C (((∏ t, (m t)! : ℕ) : ZMod p)⁻¹) * (((∏ t, (m t)! : ℕ) : SeedP d' p) * aCoef L m) by
    rw [← mul_assoc, ← map_natCast (C : ZMod p →+* SeedP d' p), ← map_mul, inv_mul_cancel₀ hfac, map_one,
      one_mul], ← hrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- `G_𝓜 = η x^(d𝟏)/(d𝟏)! - ∑_(m ∈ 𝓜) h(m) x^m/m!`. -/
noncomputable def Gm (𝓜 : Finset (Prof p ((d' + 1) * p))) : MvPolynomial (Fin p) (ZMod p) :=
  C ((etaZ d' p : ZMod p)) * divMonomial (fun _ => d' + 1) -
    ∑ m ∈ 𝓜, C ((hZ d' p m : ZMod p)) * divMonomial (fun c => (m c : ℕ))

lemma card_Idx : Fintype.card (Idx (UB d' p) p) = (d' + 1) * p := by simp [Idx, UB]; ring

lemma hZ_ne_zero_imp (H : SecHyp d' p) {m : Prof p ((d' + 1) * p)} (hm : (hZ d' p m : ZMod p) ≠ 0) :
    (∀ t, (m t : ℕ) < p) ∧ ∑ t, (m t : ℕ) = (d' + 1) * p := by
  have hdq := pow_q_dvd_G (p := p) (d := d' + 1) (by have := H.hdp; omega) (by have := H.hdp; omega)
    (circ fun c => (m c : ℕ))
  have hG : G ((d' + 1) * p) (circ fun c => (m c : ℕ)) = (p : ℤ) ^ (d' + 2).choose 2 * hZ d' p m :=
    (Int.mul_ediv_cancel' hdq).symm
  have hreg : IsRegular ((d' + 1) * p) (circ fun c => (m c : ℕ)) := by
    by_contra h
    apply hm
    have h0 := G_eq_zero_of_not_regular _ h
    rw [hG] at h0
    have : hZ d' p m = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      · exact h1
    rw [this, Int.cast_zero]
  refine ⟨fun t => ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hd := pow_q_succ_dvd_G (p := p) (d := d' + 1) (n := p) (by have := H.hdp; omega)
      (by have := H.hdp; omega) _ hreg 0 t (by simp [circ]; exact hlt)
    rw [hG, pow_succ] at hd
    have := (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mp hd
    exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr this)
  · have := hreg.1 0
    simpa [circ] using this

theorem Rbar_eq (H : SecHyp d' p) (𝓜 : Finset (Prof p ((d' + 1) * p))) :
    Rbar 𝓜 = ∑ S : Finset (Idx (UB d' p) p),
      (-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) * aeval (sigmaS S) (Gm 𝓜) := by
  have hcard := card_Idx (d' := d') (p := p)
  have hd1 : red (aCoef (Lc d' p) (fun _ => d' + 1)) = ∑ S : Finset (Idx (UB d' p) p),
      (-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        aeval (sigmaS S) (divMonomial (fun _ : Fin p => d' + 1)) :=
    red_aCoef (fun _ => by have := H.hdp; omega) (by rw [hcard]; simp [mul_comm])
  have hm : ∀ m ∈ 𝓜, C ((hZ d' p m : ZMod p)) * red (aCoef (Lc d' p) (fun c => (m c : ℕ))) =
      ∑ S : Finset (Idx (UB d' p) p), (-1 : SeedP d' p) ^ (Fintype.card (Idx (UB d' p) p) - S.card) *
        (C ((hZ d' p m : ZMod p)) * aeval (sigmaS S) (divMonomial (fun c => (m c : ℕ)))) := by
    intro m _
    by_cases h0 : (hZ d' p m : ZMod p) = 0
    · simp [h0]
    · obtain ⟨hlt, hs⟩ := hZ_ne_zero_imp H h0
      rw [red_aCoef hlt (by rw [hcard]; exact hs), Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
  rw [Rbar, hd1, Finset.sum_congr rfl hm, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Gm, map_sub, map_mul, map_sum, aeval_C, algebraMap_eq]
  rw [mul_sub, Finset.mul_sum]
  ring

end AlonTarsiFourP
