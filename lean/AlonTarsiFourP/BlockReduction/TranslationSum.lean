/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.RowTranslation

/-!
# The translation sum of `G_𝓜` is `-H`

`𝒯 G_𝓜 = ∑_c G_𝓜 ∘ (· - c) = -H_n` (`trans_Gm`): the term `η x^(d𝟏)/(d𝟏)!` is translation invariant and appears
`p` times, and the translates of the representatives `m ∈ 𝓜` run once through the nonconstant profiles; the
constant profile `d𝟏` has `h(d𝟏) = 0` (Lemma 2.6).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {d' p : ℕ} [hp : Fact p.Prime]

lemma rename_divMonomial (c : Fin p) (m : Fin p → ℕ) :
    rename (fun t => t - c) (divMonomial m : MvPolynomial (Fin p) (ZMod p)) = divMonomial (fun t => m (t + c)) := by
  have hexp : (toExp m).mapDomain (fun t : Fin p => t - c) = toExp (fun t => m (t + c)) := by
    refine Finsupp.ext fun t => ?_
    rw [show (fun t : Fin p => t - c) = ⇑(Equiv.subRight c) from rfl, Finsupp.mapDomain_equiv_apply]
    simp
  have hcoef : (∏ j, ((m j)! : ZMod p))⁻¹ = (∏ j, ((m (j + c))! : ZMod p))⁻¹ := by
    congr 1
    exact (Equiv.prod_comp (Equiv.addRight c) (fun j => ((m j)! : ZMod p))).symm
  rw [divMonomial, divMonomial, rename_monomial, hexp, hcoef]

lemma sum_orbit_reps {N : ℕ} {𝓜 : Finset (Prof p N)} (h𝓜 : ProfReps 𝓜) {R : Type*} [AddCommMonoid R]
    (ψ : Prof p N → R) :
    ∑ m ∈ 𝓜, ∑ τ : ZMod p, ψ (τ +ᵥ m) = ∑ m ∈ univ.filter (fun m : Prof p N => NonC m), ψ m := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => x.2 +ᵥ x.1) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun m hm => ?_)
    (fun x _ => rfl)
  · rw [Finset.mem_product] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nonC_vadd _ _).mpr (h𝓜.1 _ hx.1)⟩
  · rw [Finset.mem_product] at hx hy
    have hm : NonC (x.2 +ᵥ x.1) := (nonC_vadd _ _).mpr (h𝓜.1 _ hx.1)
    obtain ⟨m0, -, huniq⟩ := h𝓜.2 _ hm
    have e1 : x.1 = m0 := huniq x.1 ⟨hx.1, x.2, rfl⟩
    have e2 : y.1 = m0 := huniq y.1 ⟨hy.1, y.2, hxy.symm⟩
    have h1 : x.1 = y.1 := e1.trans e2.symm
    have h2 : (-y.2 + x.2) +ᵥ x.1 = x.1 := by
      rw [add_vadd, hxy, h1, ← add_vadd, neg_add_cancel, zero_vadd]
    have h3 := eq_zero_of_fixed (h𝓜.1 _ hx.1) h2
    exact Prod.ext h1 (by rw [neg_add_eq_zero] at h3; exact h3.symm)
  · obtain ⟨m', ⟨hm', τ, hτ⟩, -⟩ := h𝓜.2 m (Finset.mem_filter.mp hm).2
    exact ⟨(m', τ), Finset.mem_product.mpr ⟨hm', Finset.mem_univ _⟩, hτ⟩

lemma hcoef_eq (H : SecHyp d' p) (m : Prof p ((d' + 1) * p)) :
    hcoef p ((d' + 1) * p) (fun c => (m c : ℕ)) = (hZ d' p m : ZMod p) := by
  rw [hcoef, hZ, B_dp (by have := H.hdp; omega) (by have := H.hdp; omega)]

lemma hcoef_const (H : SecHyp d' p) : hcoef p ((d' + 1) * p) (fun _ => d' + 1) = 0 := by
  rw [hcoef, B_dp (by have := H.hdp; omega) (by have := H.hdp; omega)]
  have hc : circ (fun _ : Fin p => d' + 1) = constTable p (d' + 1) := by ext i j; rfl
  rw [hc]
  have := pow_succ_dvd_G_constTable (p := p) H.hd2 H.hde (by have := H.hdp; omega)
  rw [show (d' + 1 + 1).choose 2 = (d' + 2).choose 2 from rfl] at this
  obtain ⟨k, hk⟩ := this
  rw [hk, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
  push_cast
  simp

/-- **`𝒯 G_𝓜 = -H`.** -/
theorem trans_Gm (H : SecHyp d' p) {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜) :
    ∑ c : Fin p, rename (fun t => t - c) (Gm 𝓜) = -AlonTarsiFourP.H p ((d' + 1) * p) := by
  classical
  set ψ : Prof p ((d' + 1) * p) → MvPolynomial (Fin p) (ZMod p) :=
    fun m => C ((hZ d' p m : ZMod p)) * divMonomial (fun c => (m c : ℕ))
  have hψ : ∀ (c : Fin p) (m : Prof p ((d' + 1) * p)),
      rename (fun t => t - c) (C ((hZ d' p m : ZMod p)) * divMonomial (fun c => (m c : ℕ))) =
        ψ (ZMod.finEquiv p c +ᵥ m) := by
    intro c m
    rw [map_mul, rename_C, rename_divMonomial]
    simp only [ψ, hZ]
    rw [G_circ_vadd (H.hde.mul_right p)]
    congr 2
    funext t
    rw [prof_vadd_apply, shiftFin_eq_add, RingEquiv.symm_apply_apply]
  have hη : ∑ c : Fin p, rename (fun t => t - c)
      (C ((etaZ d' p : ZMod p)) * divMonomial (fun _ : Fin p => d' + 1)) = 0 := by
    simp only [map_mul, rename_C, rename_divMonomial]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [Gm, Finset.sum_congr rfl fun c _ => map_sub _ _ _, Finset.sum_sub_distrib, hη, zero_sub]
  congr 1
  simp only [map_sum, hψ]
  rw [Finset.sum_comm]
  have hτ : ∀ m : Prof p ((d' + 1) * p), ∑ c : Fin p, ψ (ZMod.finEquiv p c +ᵥ m) = ∑ τ : ZMod p, ψ (τ +ᵥ m) :=
    fun m => Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun τ => ψ (τ +ᵥ m))
  simp only [hτ]
  rw [sum_orbit_reps h𝓜 ψ, AlonTarsiFourP.H]
  refine Finset.sum_bij_ne_zero (fun m _ _ => fun c => (m c : ℕ)) (fun m hm hne => ?_)
    (fun m _ _ m' _ _ h => ?_) (fun m hm hne => ?_) (fun m _ _ => ?_)
  · have h0 : (hZ d' p m : ZMod p) ≠ 0 := fun h => hne (by simp only [ψ]; rw [h, map_zero, zero_mul])
    obtain ⟨hlt, hs⟩ := hZ_ne_zero_imp H h0
    simp only [profiles, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨hlt, hs⟩
  · funext c; exact Fin.ext (congrFun h c)
  · simp only [profiles, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hm
    have hle : ∀ c, m c < (d' + 1) * p + 1 := fun c => by have := hm.1 c; nlinarith [H.hd2]
    refine ⟨fun c => ⟨m c, hle c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, rfl⟩
    · by_contra hc
      apply hne
      have hconst : ∀ c, m c = m 0 := fun c => by
        by_contra h; exact hc ⟨c, 0, fun h' => h (congrArg Fin.val h')⟩
      have hm0 : m 0 = d' + 1 := by
        have := hm.2
        rw [Finset.sum_congr rfl fun c _ => hconst c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at this
        have : p * m 0 = p * (d' + 1) := by rw [this]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
      have : m = fun _ => d' + 1 := by funext c; rw [hconst c, hm0]
      rw [this, hcoef_const H, map_zero, zero_mul]
    · intro h
      apply hne
      simp only [ψ] at h
      rw [← hcoef_eq H] at h
      exact h
  · simp only [ψ]
    rw [hcoef_eq H]

end AlonTarsiFourP
