/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.Extraction

/-!
# The terms `∅ ≠ S ⊂ 𝖳` of Lemma 6.2 vanish (Lemma 6.3, change of the double star)

For `S` inside the double star, `det(J - 1_S) = 0`, so `f_S` satisfies the hypotheses of Lemma 3.4
(`nilpHyp_fS`). Choosing a position `e_0 ∈ S` and a double star avoiding `e_0`, the corresponding degenerate change
of the phases multiplies `f_S` by row or column exponentials modulo `t^p`; `gaTR_Pprod_shear` then gives
`τ ℛ 𝒫_l(f_S) = 0` (`gaTR_Pprod_fS_of_T`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma gPh_zero_left (j : Fin 4) : gPh ((0 : Fin 4), j) = (0 : GA p) := by simp [gPh]

lemma gPh_zero_right (i : Fin 4) : gPh (i, (0 : Fin 4)) = (0 : GA p) := by simp [gPh]

lemma gPh_succ (i j : Fin 3) : gPh (i.succ, j.succ) = (gR (i, j) : GA p) := by
  simp [gPh, Fin.succ_ne_zero]

lemma expSeries_neg_pow (u : Fin 3 × Fin 3) : expSeries p (-(gR u : GA p)) ^ p = 1 := by
  refine expSeries_pow_p ?_
  rw [neg_pow, gR_pow, mul_zero]

lemma expSeries_gR_pow (u : Fin 3 × Fin 3) : expSeries p (gR u : GA p) ^ p = 1 := expSeries_pow_p (gR_pow u)

/-- For `S` inside the double star, `det(J - 1_S) = 0`. -/
lemma map_gaAug_fS (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0) : (fS p S).map gaAug = 0 := by
  classical
  rw [fS, map_det_poly]
  have hent : ∀ i j, (Polynomial.C (gYS S (i, j)) * expSeries p (gPh (i, j)) : Polynomial (GA p)).map gaAug =
      Polynomial.C (if (i, j) ∈ S then 0 else 1) := by
    intro i j
    rw [Polynomial.map_mul, Polynomial.map_C, map_gaAug_expSeries, gaAug_gPh, expSeries_zero, mul_one, gYS]
    split_ifs
    · simp
    · rw [gaAug_gY]
  have hrow : ∀ i : Fin 3, ∀ j : Fin 4, ((i.succ, j) ∈ S ↔ j = 0 ∧ (i.succ, (0 : Fin 4)) ∈ S) := by
    intro i j
    constructor
    · intro h
      rcases hS _ h with h1 | h1
      · exact absurd h1 (Fin.succ_ne_zero i)
      · exact ⟨h1, h1 ▸ h⟩
    · rintro ⟨rfl, h⟩; exact h
  set M := (Matrix.of fun i j => (Polynomial.C (gYS S (i, j)) * expSeries p (gPh (i, j)) : Polynomial (GA p))).map
    (Polynomial.map gaAug)
  have hrow_eq : ∀ a b : Fin 3, ((a.succ, (0 : Fin 4)) ∈ S ↔ (b.succ, (0 : Fin 4)) ∈ S) →
      M a.succ = M b.succ := by
    intro a b hab
    funext j
    simp only [M, Matrix.map_apply, Matrix.of_apply, hent]
    congr 1
    have e1 := hrow a j
    have e2 := hrow b j
    by_cases h1 : (a.succ, j) ∈ S
    · rw [if_pos h1, if_pos (e2.mpr ⟨(e1.mp h1).1, hab.mp (e1.mp h1).2⟩)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (e1.mpr ⟨(e2.mp h2).1, hab.mpr (e2.mp h2).2⟩))]
  by_cases h01 : ((0 : Fin 3).succ, (0 : Fin 4)) ∈ S ↔ ((1 : Fin 3).succ, (0 : Fin 4)) ∈ S
  · exact Matrix.det_zero_of_row_eq (by decide) (hrow_eq 0 1 h01)
  by_cases h02 : ((0 : Fin 3).succ, (0 : Fin 4)) ∈ S ↔ ((2 : Fin 3).succ, (0 : Fin 4)) ∈ S
  · exact Matrix.det_zero_of_row_eq (by decide) (hrow_eq 0 2 h02)
  have h12 : ((1 : Fin 3).succ, (0 : Fin 4)) ∈ S ↔ ((2 : Fin 3).succ, (0 : Fin 4)) ∈ S := by tauto
  exact Matrix.det_zero_of_row_eq (by decide) (hrow_eq 1 2 h12)

lemma nilpHyp_fS (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0) :
    NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) (fS p S) := by
  refine ⟨fun x hx => pow_p_eq_zero_of_aug (RingHom.mem_ker.mp hx), fun n => ?_⟩
  rw [RingHom.mem_ker, ← Polynomial.coeff_map, map_gaAug_fS S hS, Polynomial.coeff_zero]

lemma modU_entry_add (y g θ : GA p) :
    ModU p (Polynomial.C y * expSeries p (g + θ)) (Polynomial.C y * (expSeries p g * expSeries p θ)) :=
  (ModU.refl _).mul (modU_expSeries_add g θ)

lemma modU_entry_cancel (y : GA p) (θ : GA p) :
    ModU p (Polynomial.C y * expSeries p 0) (Polynomial.C y * (expSeries p 0 * (expSeries p θ * expSeries p (-θ)))) := by
  refine (ModU.refl _).mul ?_
  rw [expSeries_zero, one_mul]
  have := modU_expSeries_add (p := p) θ (-θ)
  rwa [add_neg_cancel, expSeries_zero] at this

/-- Case `e_0 = (0, j_0)`, `j_0 ≠ 0`: a column shift. -/
theorem gaTR_Pprod_fS_col (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0) (jj : Fin 3)
    (he₀ : ((0 : Fin 4), jj.succ) ∈ S) (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    gaTR (Pprod p l (fS p S)) = 0 := by
  classical
  set u₁ : Fin 3 × Fin 3 := (0, jj)
  set c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p := fun v => Pi.single v 1 - if v.2 = jj then Pi.single u₁ 1 else 0
  have hlin : ∀ v, linPh (c v) = (gR v : GA p) - if v.2 = jj then gR u₁ else 0 := by
    intro v
    simp only [c]
    rw [linPh_sub, linPh_single]
    split_ifs
    · rw [linPh_single]
    · rw [linPh_zero]
  refine gaTR_Pprod_shear S c u₁ (by simp [c, u₁]) (fun _ => 1)
    (fun j => if j = jj.succ then expSeries p (-gR u₁) else 1) (fun _ => one_pow _)
    (fun j => by split_ifs; exacts [expSeries_neg_pow _, one_pow _]) ?_ (nilpHyp_fS S hS) l hl
  intro i j
  refine Fin.cases ?_ (fun ii => ?_) i
  · rw [gPh_zero_left, map_zero]
    by_cases hj : j = jj.succ
    · subst hj
      have : gYS S ((0 : Fin 4), jj.succ) = (0 : GA p) := by rw [gYS, if_pos he₀]
      rw [this]
      simpa using ModU.refl (p := p) (0 : Polynomial (GA p))
    · rw [if_neg hj, one_mul, one_mul]; exact ModU.refl _
  · refine Fin.cases ?_ (fun jj' => ?_) j
    · rw [gPh_zero_right, map_zero, if_neg (Fin.succ_ne_zero jj).symm, one_mul, one_mul]
      exact ModU.refl _
    · rw [gPh_succ, gaSubst_gR, hlin]
      by_cases hjj : jj' = jj
      · subst hjj
        rw [if_pos rfl, if_pos rfl, sub_eq_add_neg, one_mul,
          show expSeries p (-gR u₁) * (Polynomial.C (gYS S (ii.succ, jj'.succ)) * expSeries p (gR (ii, jj'))) =
            Polynomial.C (gYS S (ii.succ, jj'.succ)) * (expSeries p (gR (ii, jj')) * expSeries p (-gR u₁)) by ring]
        exact modU_entry_add _ _ _
      · rw [if_neg hjj, sub_zero, if_neg (fun h => hjj (Fin.succ_injective _ h)), one_mul, one_mul]
        exact ModU.refl _

/-- Case `e_0 = (i_0, 0)`, `i_0 ≠ 0`: a row shift. -/
theorem gaTR_Pprod_fS_row (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0) (ii : Fin 3)
    (he₀ : (ii.succ, (0 : Fin 4)) ∈ S) (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    gaTR (Pprod p l (fS p S)) = 0 := by
  classical
  set u₁ : Fin 3 × Fin 3 := (ii, 0)
  set c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p := fun v => Pi.single v 1 - if v.1 = ii then Pi.single u₁ 1 else 0
  have hlin : ∀ v, linPh (c v) = (gR v : GA p) - if v.1 = ii then gR u₁ else 0 := by
    intro v
    simp only [c]
    rw [linPh_sub, linPh_single]
    split_ifs
    · rw [linPh_single]
    · rw [linPh_zero]
  refine gaTR_Pprod_shear S c u₁ (by simp [c, u₁]) (fun i => if i = ii.succ then expSeries p (-gR u₁) else 1)
    (fun _ => 1) (fun i => by split_ifs; exacts [expSeries_neg_pow _, one_pow _]) (fun _ => one_pow _) ?_
    (nilpHyp_fS S hS) l hl
  intro i j
  refine Fin.cases ?_ (fun ii' => ?_) j
  · rw [gPh_zero_right, map_zero]
    by_cases hi : i = ii.succ
    · subst hi
      have : gYS S (ii.succ, (0 : Fin 4)) = (0 : GA p) := by rw [gYS, if_pos he₀]
      rw [this]
      simpa using ModU.refl (p := p) (0 : Polynomial (GA p))
    · rw [if_neg hi, one_mul, one_mul]; exact ModU.refl _
  · refine Fin.cases ?_ (fun i' => ?_) i
    · rw [gPh_zero_left, map_zero, if_neg (Fin.succ_ne_zero ii).symm, one_mul, one_mul]
      exact ModU.refl _
    · rw [gPh_succ, gaSubst_gR, hlin]
      by_cases hii : i' = ii
      · subst hii
        rw [if_pos rfl, if_pos rfl, sub_eq_add_neg, one_mul,
          show expSeries p (-gR u₁) * (Polynomial.C (gYS S (i'.succ, ii'.succ)) * expSeries p (gR (i', ii'))) =
            Polynomial.C (gYS S (i'.succ, ii'.succ)) * (expSeries p (gR (i', ii')) * expSeries p (-gR u₁)) by ring]
        exact modU_entry_add _ _ _
      · rw [if_neg hii, sub_zero, if_neg (fun h => hii (Fin.succ_injective _ h)), one_mul, one_mul]
        exact ModU.refl _

/-- Case `e_0 = (0, 0)`: a shift of all of `𝖴`. -/
theorem gaTR_Pprod_fS_corner (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0)
    (he₀ : ((0 : Fin 4), (0 : Fin 4)) ∈ S) (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    gaTR (Pprod p l (fS p S)) = 0 := by
  classical
  set u₁ : Fin 3 × Fin 3 := (0, 0)
  set c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p := fun v => Pi.single v 1 - Pi.single u₁ 1
  have hlin : ∀ v, linPh (c v) = (gR v : GA p) - gR u₁ := by
    intro v
    simp only [c]
    rw [linPh_sub, linPh_single, linPh_single]
  refine gaTR_Pprod_shear S c u₁ (by simp [c, u₁]) (fun i => if i = 0 then 1 else expSeries p (-gR u₁))
    (fun j => if j = 0 then expSeries p (gR u₁) else 1)
    (fun i => by split_ifs; exacts [one_pow _, expSeries_neg_pow _])
    (fun j => by split_ifs; exacts [expSeries_gR_pow _, one_pow _]) ?_ (nilpHyp_fS S hS) l hl
  intro i j
  refine Fin.cases ?_ (fun ii => ?_) i
  · rw [gPh_zero_left, map_zero, if_pos rfl, one_mul]
    by_cases hj : j = 0
    · subst hj
      have : gYS S ((0 : Fin 4), (0 : Fin 4)) = (0 : GA p) := by rw [gYS, if_pos he₀]
      rw [this]
      simpa using ModU.refl (p := p) (0 : Polynomial (GA p))
    · rw [if_neg hj, one_mul]; exact ModU.refl _
  · rw [if_neg (Fin.succ_ne_zero ii)]
    refine Fin.cases ?_ (fun jj => ?_) j
    · rw [gPh_zero_right, map_zero, if_pos rfl,
        show expSeries p (gR u₁) * (expSeries p (-gR u₁) * (Polynomial.C (gYS S (ii.succ, 0)) * expSeries p 0)) =
          Polynomial.C (gYS S (ii.succ, 0)) * (expSeries p 0 * (expSeries p (gR u₁) * expSeries p (-gR u₁))) by ring]
      exact modU_entry_cancel _ _
    · rw [gPh_succ, gaSubst_gR, hlin, if_neg (Fin.succ_ne_zero jj), one_mul, sub_eq_add_neg,
        show expSeries p (-gR u₁) * (Polynomial.C (gYS S (ii.succ, jj.succ)) * expSeries p (gR (ii, jj))) =
          Polynomial.C (gYS S (ii.succ, jj.succ)) * (expSeries p (gR (ii, jj)) * expSeries p (-gR u₁)) by ring]
      exact modU_entry_add _ _ _

/-- **Lemma 6.3, the terms `∅ ≠ S ⊂ 𝖳`.** `τ ℛ 𝒫_l(f_S) = 0`. -/
theorem gaTR_Pprod_fS_of_T (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 = 0 ∨ e.2 = 0) (hne : S.Nonempty)
    (l : Fin 4 → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) : gaTR (Pprod p l (fS p S)) = 0 := by
  obtain ⟨⟨a, b⟩, he⟩ := hne
  rcases hS _ he with ha | hb
  · simp only at ha
    subst ha
    rcases Fin.eq_zero_or_eq_succ b with hb | ⟨jj, rfl⟩
    · subst hb; exact gaTR_Pprod_fS_corner S hS he l hl
    · exact gaTR_Pprod_fS_col S hS jj he l hl
  · simp only at hb
    subst hb
    rcases Fin.eq_zero_or_eq_succ a with ha | ⟨ii, rfl⟩
    · subst ha; exact gaTR_Pprod_fS_corner S hS he l hl
    · exact gaTR_Pprod_fS_row S hS ii he l hl

end AlonTarsiFourP
