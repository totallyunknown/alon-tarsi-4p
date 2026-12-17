/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSymmetry

/-!
# Equation (6.5): centred sets

* `colourSet B`: `𝒞(B)`, the colour sum at an ordering of a four-element set `B ⊂ 𝔽_p`; `colourSet_eq`: it is
  `𝒞(u)` for every ordering `u` of `B` (Lemma 6.8(b)).
* `Centred B`: `B` has four elements and sum zero.
* `cp_centred`: `c_p = 24 ∑_B 𝒞(B)`, the sum over all centred sets (for `p ≥ 5`, from Lemma 6.1): every ordered
  quadruple of distinct elements has exactly one translate with sum zero.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two orderings of the same set differ by a permutation. -/
lemma exists_perm_of_image_eq {u v : Fin 4 → ZMod p} (hu : Function.Injective u)
    (h : univ.image v = univ.image u) : ∃ σ : Equiv.Perm (Fin 4), v = u ∘ σ := by
  have hmem : ∀ i, ∃ j, u j = v i := fun i => by
    have : v i ∈ univ.image u := h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    simpa using this
  choose τ hτ using hmem
  have hv : Function.Injective v := by
    have hc : (univ.image v).card = (univ : Finset (Fin 4)).card := by
      rw [h, Finset.card_image_of_injective _ hu]
    have := Finset.card_image_iff.mp hc
    exact fun a b hab => this (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hτ_inj : Function.Injective τ := fun a b hab => hv (by rw [← hτ a, ← hτ b, hab])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), ?_⟩
  funext i
  simp [hτ]

/-- `𝒞(B)`: the colour sum at an ordering of `B` (and `0` if `B` does not have four elements). -/
noncomputable def colourSet (B : Finset (ZMod p)) : ZMod p :=
  if h : ∃ u : Fin 4 → ZMod p, Function.Injective u ∧ univ.image u = B then colourSum p (Classical.choose h) else 0

/-- `𝒞(B) = 𝒞(u)` for every ordering `u` of `B`. -/
theorem colourSet_eq {u : Fin 4 → ZMod p} (hu : Function.Injective u) : colourSet (univ.image u) = colourSum p u := by
  have h : ∃ v : Fin 4 → ZMod p, Function.Injective v ∧ univ.image v = univ.image u := ⟨u, hu, rfl⟩
  rw [colourSet, dif_pos h]
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq hu (Classical.choose_spec h).2
  rw [hσ, colourSum_perm]

/-- A centred set: four elements with sum zero. -/
def Centred (B : Finset (ZMod p)) : Prop := B.card = 4 ∧ ∑ b ∈ B, b = 0

lemma sum_ite_zero_first (g : (Fin 4 → ZMod p) → ZMod p) :
    ∑ u : Fin 4 → ZMod p, (if u 0 = 0 then g u else 0) = ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, g ![0, x, y, z] := by
  rw [sum_fun_fin_four]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `c_p` as a sum over the injective colourings `u` with `u_0 = 0`. -/
lemma cp_injective (hsq : SquareZero p) :
    cp p = ∑ u : Fin 4 → ZMod p, if u 0 = 0 ∧ Function.Injective u then colourSum p u else 0 := by
  rw [cp, ← sum_ite_zero_first (fun u => colourSum p u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h0 : u 0 = 0
  · by_cases hi : Function.Injective u
    · simp [h0, hi]
    · simp only [h0, hi, and_false, if_false, if_true]
      rw [Function.Injective] at hi
      push Not at hi
      obtain ⟨a, b, hab, hne⟩ := hi
      exact colourSum_eq_zero_of_eq hsq u hne hab
  · simp [h0]

/-- The shift to the centred translate is a bijection between the injective colourings with `u_0 = 0` and the
injective colourings with sum zero. -/
lemma sum_shift (hp5 : 5 ≤ p) (g : (Fin 4 → ZMod p) → ZMod p) (hg : ∀ u m, g (fun i => u i + m) = g u) :
    ∑ u : Fin 4 → ZMod p, (if u 0 = 0 ∧ Function.Injective u then g u else 0) =
      ∑ v : Fin 4 → ZMod p, (if ∑ i, v i = 0 ∧ Function.Injective v then g v else 0) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u i => u i - (4 : ZMod p)⁻¹ * ∑ j, u j) (fun v i => v i - v 0) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨?_, fun a b hab => hu.2 (by simpa using hab)⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨by simp, fun a b hab => hv.2 (by simpa using hab)⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    funext i
    simp [hu.1]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    funext i
    simp only [Finset.sum_sub_distrib, hv.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      zero_sub, mul_neg]
    field_simp
    ring
  · intro u _
    have := hg u (-((4 : ZMod p)⁻¹ * ∑ j, u j))
    simp only [← sub_eq_add_neg] at this
    exact this.symm

/-- The number of orderings of a centred set is `24`. -/
lemma sum_orderings {B : Finset (ZMod p)} (hB : B.card = 4) (f : (Fin 4 → ZMod p) → ZMod p)
    (hf : ∀ u v : Fin 4 → ZMod p, Function.Injective u → univ.image u = B → univ.image v = B → f v = f u) :
    ∑ v : Fin 4 → ZMod p, (if Function.Injective v ∧ univ.image v = B then f v else 0) =
      24 * (if h : ∃ u : Fin 4 → ZMod p, Function.Injective u ∧ univ.image u = B then f (Classical.choose h) else 0) := by
  have hex : ∃ u : Fin 4 → ZMod p, Function.Injective u ∧ univ.image u = B := by
    have e := B.equivFin
    rw [hB] at e
    refine ⟨fun i => (e.symm i : ZMod p), fun a b hab => e.symm.injective (Subtype.ext hab), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [dif_pos hex]
  obtain ⟨hu, hub⟩ := Classical.choose_spec hex
  set u := Classical.choose hex
  rw [← Finset.sum_filter]
  have hcard : (univ.filter fun v : Fin 4 → ZMod p => Function.Injective v ∧ univ.image v = B).card = 24 := by
    rw [show (24 : ℕ) = Fintype.card (Equiv.Perm (Fin 4)) by rw [Fintype.card_perm]; rfl]
    refine (Finset.card_bij' (fun v hv => (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
        (show Function.Injective (fun i => (Classical.choose (exists_perm_of_image_eq hu
          ((Finset.mem_filter.mp hv).2.2.trans hub.symm))) i) from
          (Classical.choose (exists_perm_of_image_eq hu ((Finset.mem_filter.mp hv).2.2.trans hub.symm))).injective))))
      (fun σ _ => u ∘ σ) ?_ ?_ ?_ ?_)
    · intro v hv; exact Finset.mem_univ _
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hu.comp σ.injective, ?_⟩
      rw [← hub, ← Finset.image_image]
      simp
    · intro v hv
      have := Classical.choose_spec (exists_perm_of_image_eq hu ((Finset.mem_filter.mp hv).2.2.trans hub.symm))
      exact this.symm
    · intro σ _
      have hv : u ∘ σ ∈ univ.filter fun v : Fin 4 → ZMod p => Function.Injective v ∧ univ.image v = B := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu.comp σ.injective, ?_⟩
        rw [← hub, ← Finset.image_image]
        simp
      have := Classical.choose_spec (exists_perm_of_image_eq hu ((Finset.mem_filter.mp hv).2.2.trans hub.symm))
      refine Equiv.ext fun i => ?_
      exact hu (congrFun this i).symm
  rw [Finset.sum_congr rfl fun v hv => hf u v hu hub (Finset.mem_filter.mp hv).2.2, Finset.sum_const, hcard,
    nsmul_eq_mul]
  norm_num

/-- **`c_p = 24 ∑_B 𝒞(B)`**, the sum over all centred four-element sets `B ⊂ 𝔽_p` (from Lemma 6.1, `p ≥ 5`). -/
theorem cp_centred (hp5 : 5 ≤ p) (hsq : SquareZero p) :
    cp p = 24 * ∑ B ∈ univ.filter (fun B : Finset (ZMod p) => Centred B), colourSet B := by
  rw [cp_injective hsq, sum_shift hp5 (fun u => colourSum p u) (fun u m => by
    have := colourSum_affine u (l := 1) one_ne_zero m
    simpa using this)]
  have fib : ∑ v : Fin 4 → ZMod p, (if ∑ i, v i = 0 ∧ Function.Injective v then colourSum p v else 0) =
      ∑ B ∈ univ.filter (fun B : Finset (ZMod p) => Centred B), ∑ v : Fin 4 → ZMod p,
        (if Function.Injective v ∧ univ.image v = B then colourSum p v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Function.Injective v
    · have hs : ∑ b ∈ univ.image v, b = ∑ i, v i := Finset.sum_image fun a _ b _ h => hv h
      have hc : (univ.image v).card = 4 := by rw [Finset.card_image_of_injective _ hv]; rfl
      simp only [hv, true_and, and_true]
      rw [Finset.sum_ite_eq]
      have hm : (univ.image v ∈ univ.filter fun B : Finset (ZMod p) => Centred B) ↔ ∑ i, v i = 0 := by
        rw [Finset.mem_filter, Centred, hc, hs]; simp
      exact if_congr hm.symm rfl rfl
    · simp [hv]
  rw [fib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hB4 : B.card = 4 := (Finset.mem_filter.mp hB).2.1
  rw [sum_orderings hB4 (fun u => colourSum p u) (fun u v hu hub hvb => by
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq hu (hvb.trans hub.symm)
    simp only [hσ, colourSum_perm])]
  rfl

end AlonTarsiFourP
