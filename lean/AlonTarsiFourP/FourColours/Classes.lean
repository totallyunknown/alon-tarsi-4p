/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.CentredSets

/-!
# Equation (6.5)

The scalings `λ ∈ 𝔽_p^×` act on the centred sets, and `𝒞(λ B) = 𝒞(B)` (Lemma 6.8(b)). Let `h_B` be the number of
scalings with `λ B = B` (`hB`). For a set `R` of representatives of the scaling classes of centred sets,

`c_p = -∑_(B ∈ R) (24/h_B) 𝒞(B)` (`cp_classes`, for `p ≥ 5`, from Lemma 6.1).

The orbit of `B` has `(p - 1)/h_B` elements, which is `-1/h_B` modulo `p`.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical Pointwise

variable {p : ℕ} [hp : Fact p.Prime]

/-- A four-element set has an ordering. -/
lemma exists_ordering {B : Finset (ZMod p)} (hB : B.card = 4) :
    ∃ u : Fin 4 → ZMod p, Function.Injective u ∧ univ.image u = B := by
  have e := B.equivFin
  rw [hB] at e
  refine ⟨fun i => (e.symm i : ZMod p), fun a b hab => e.symm.injective (Subtype.ext hab), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact (e.symm i).2
  · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩

lemma smul_image (g : (ZMod p)ˣ) (u : Fin 4 → ZMod p) :
    g • univ.image u = univ.image (fun i => (g : ZMod p) * u i) := by
  rw [Finset.smul_finset_def, Finset.image_image]
  rfl

lemma centred_smul (g : (ZMod p)ˣ) {B : Finset (ZMod p)} (h : Centred B) : Centred (g • B) := by
  refine ⟨by rw [Finset.card_smul_finset]; exact h.1, ?_⟩
  rw [Finset.smul_finset_def, Finset.sum_image (fun a _ b _ hab => smul_left_cancel g hab)]
  simp only [Units.smul_def, smul_eq_mul]
  rw [← Finset.mul_sum, h.2, mul_zero]

lemma colourSet_smul (g : (ZMod p)ˣ) {B : Finset (ZMod p)} (hB : B.card = 4) : colourSet (g • B) = colourSet B := by
  obtain ⟨u, hu, rfl⟩ := exists_ordering hB
  rw [smul_image, colourSet_eq hu, colourSet_eq (fun a b hab => hu (g.isUnit.mul_left_cancel hab))]
  have := colourSum_affine u (l := (g : ZMod p)) g.ne_zero 0
  simpa using this

/-- `h_B`: the number of scalings `λ` with `λ B = B`. -/
noncomputable def hB (B : Finset (ZMod p)) : ℕ := (univ.filter fun g : (ZMod p)ˣ => g • B = B).card

/-- The orbit of `B` under the scalings. -/
noncomputable def scaleOrbit (B : Finset (ZMod p)) : Finset (Finset (ZMod p)) :=
  univ.filter fun B' => ∃ g : (ZMod p)ˣ, g • B = B'

/-- `|orbit(B)| h_B = p - 1`. -/
lemma card_orbit_mul_hB (B : Finset (ZMod p)) : (scaleOrbit B).card * hB B = p - 1 := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ZMod p)ˣ B
  rw [ZMod.card_units] at h
  rw [← h]
  congr 1
  · rw [scaleOrbit, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun B' => by simp [MulAction.mem_orbit_iff])
  · rw [hB, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => by simp [MulAction.mem_stabilizer_iff])

lemma card_orbit_cast (B : Finset (ZMod p)) :
    ((scaleOrbit B).card : ZMod p) = -((hB B : ℕ) : ZMod p)⁻¹ := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (card_orbit_mul_hB B)
  simp only [Nat.cast_mul] at h
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hp1] at h
  have hne : ((hB B : ℕ) : ZMod p) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_eq_neg] at h
    exact one_ne_zero h
  field_simp
  linear_combination h

/-- **Equation (6.5)**: for a set `R` of representatives of the scaling classes of the centred four-element sets,
`c_p = -∑_(B ∈ R) (24/h_B) 𝒞(B)` (for `p ≥ 5`, from Lemma 6.1). -/
theorem cp_classes (hp5 : 5 ≤ p) (hsq : SquareZero p) (R : Finset (Finset (ZMod p))) (hRc : ∀ B ∈ R, Centred B)
    (hR : ∀ B, Centred B → ∃! B', B' ∈ R ∧ ∃ g : (ZMod p)ˣ, g • B' = B) :
    cp p = -∑ B ∈ R, 24 * ((hB B : ℕ) : ZMod p)⁻¹ * colourSet B := by
  rw [cp_centred hp5 hsq]
  set C := univ.filter (fun B : Finset (ZMod p) => Centred B)
  let rep : Finset (ZMod p) → Finset (ZMod p) := fun B =>
    if h : Centred B then Classical.choose (hR B h).exists else ∅
  have hrep : ∀ B, Centred B → rep B ∈ R ∧ ∃ g : (ZMod p)ˣ, g • rep B = B := fun B h => by
    simp only [rep, dif_pos h]
    exact Classical.choose_spec (hR B h).exists
  have hmaps : ∀ B ∈ C, rep B ∈ R := fun B hB => (hrep B (Finset.mem_filter.mp hB).2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ B' ∈ R, C.filter (fun B => rep B = B') = scaleOrbit B' := by
    intro B' hB'
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleOrbit, C]
    constructor
    · rintro ⟨hc, rfl⟩
      exact (hrep B hc).2
    · rintro ⟨g, rfl⟩
      have hc := centred_smul g (hRc B' hB')
      refine ⟨hc, ?_⟩
      exact (hR _ hc).unique (hrep _ hc) ⟨hB', g, rfl⟩
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun B' hB' => ?_
  rw [hfib B' hB']
  have hconst : ∀ B ∈ scaleOrbit B', colourSet B = colourSet B' := by
    intro B hB
    simp only [scaleOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨g, rfl⟩ := hB
    exact colourSet_smul g (hRc B' hB').1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_orbit_cast]
  ring

/-- **Equation (6.5)** with Lemma 6.1 discharged. -/
theorem cp_classes_final (hp5 : 5 ≤ p) (R : Finset (Finset (ZMod p))) (hRc : ∀ B ∈ R, Centred B)
    (hR : ∀ B, Centred B → ∃! B', B' ∈ R ∧ ∃ g : (ZMod p)ˣ, g • B' = B) :
    cp p = -∑ B ∈ R, 24 * ((hB B : ℕ) : ZMod p)⁻¹ * colourSet B :=
  cp_classes hp5 (square_zero (by omega)) R hRc hR

end AlonTarsiFourP
