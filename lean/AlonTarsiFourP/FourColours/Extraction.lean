/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ExtractionPreparation
import AlonTarsiFourP.FourColours.ColourSum

/-!
# The terms `S ≠ ∅` of Lemma 6.2 vanish (Lemma 6.3)

* `gaTR_thetaS_of_U`: if `S` contains a position of `𝖴`, the phase there occurs only together with `Y_e = 0`, so
  `τ ℛ Θ_S` vanishes on every evaluated form.
* `gaTR_Pprod_shear`: the change of the double star, as a degenerate linear substitution `κ` of the phases: if
  `κ f_S ≡ f_S ∏ E(±θ)` modulo `t^p` (row and column phases), then `κ 𝒫_l(f_S) = 𝒫_l(f_S)` by Lemma 3.4 (c) and
  `𝒩(fE) = 𝒩(f)`, hence `τ ℛ 𝒫_l(f_S) = τ ℛ κ 𝒫_l(f_S) = 0`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma linPh_single (v : Fin 3 × Fin 3) : linPh (Pi.single v 1) = (gR v : GA p) := by
  classical
  rw [linPh, Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Pi.single_apply, hw]
  · simp

lemma linPh_sub (c d : Fin 3 × Fin 3 → ZMod p) : linPh (c - d) = (linPh c - linPh d : GA p) := by
  rw [linPh, linPh, linPh]
  simp only [Pi.sub_apply, map_sub, sub_mul]
  exact Finset.sum_sub_distrib _ _

lemma linPh_zero : linPh (0 : Fin 3 × Fin 3 → ZMod p) = (0 : GA p) := by simp [linPh]

lemma map_expSeries_ringHom (φ : GA p →+* GA p) (hφ : ∀ a, φ (algebraMap (ZMod p) (GA p) a) = algebraMap (ZMod p) (GA p) a)
    (c : GA p) : (expSeries p c).map φ = expSeries p (φ c) := by
  simp only [expSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_mul, map_pow, hφ]

lemma gaAug_gaSubst (c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p) (x : GA p) :
    gaAug (gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _) x) = gaAug x := by
  obtain ⟨F, rfl⟩ := gaMk_surjective x
  rw [gaSubst_mk, gaAug_mk]
  have h : (gaAug : GA p →+* ZMod p).comp (MvPolynomial.eval₂Hom (algebraMap (ZMod p) (GA p))
      (Sum.elim gY fun u => linPh (c u))) = MvPolynomial.eval (Sum.elim (fun _ => 1) (fun _ => 0)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp [gaAug_algebraMap]
    · rcases v with e | u
      · simp [gaAug_gY]
      · simp [linPh, gR, gaAug_mk]
  exact RingHom.congr_fun h F

/-- If `S` contains a position of `𝖴`, `τ ℛ Θ_S` vanishes on every evaluated form. -/
theorem gaTR_thetaS_of_U (S : Finset (Fin 4 × Fin 4)) (u : Fin 3 × Fin 3) (hu : uPos u ∈ S)
    (G : MvPolynomial (Fin p) (ZMod p)) : gaTR (thetaS S (momentEval p 3 G)) = 0 := by
  classical
  set c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p := fun v => if v = u then 0 else Pi.single v 1
  set κ := gaSubst (fun v => linPh (c v)) (fun v => linPh_pow _)
  have hκa : ∀ a, κ (algebraMap (ZMod p) (GA p) a) = algebraMap (ZMod p) (GA p) a := gaSubst_algebraMap _ _
  have hfix : (fS p S).map κ = fS p S := by
    rw [fS, map_det_poly]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.map_mul, Polynomial.map_C,
      map_expSeries_ringHom κ hκa]
    have h1 : κ (gYS S (i, j)) = gYS S (i, j) := by
      rw [gYS]; split_ifs
      · exact map_zero _
      · exact gaSubst_gY _ _ _
    by_cases he : (i, j) = uPos u
    · have h0 : gYS S (i, j) = (0 : GA p) := by rw [gYS, if_pos (he ▸ hu)]
      rw [h1, h0]; simp
    · have h2 : κ (gPh (i, j)) = gPh (i, j) := by
        rw [gPh]
        split_ifs with h
        · rw [gaSubst_gR]
          have hv : (i.pred h.1, j.pred h.2) ≠ u := by
            intro hv; apply he; rw [← hv]; simp [uPos]
          simp only [c, if_neg hv, linPh_single]
        · exact map_zero _
      rw [h1, h2]
  have hX : κ (thetaS S (momentEval p 3 G)) = thetaS S (momentEval p 3 G) := by
    rw [thetaS_momentEval, ringHom_aeval κ hκa]
    have : (fun i : Fin p => κ ((fS p S).coeff (i : ℕ))) = fun i : Fin p => (fS p S).coeff (i : ℕ) :=
      funext fun i => by rw [← Polynomial.coeff_map, hfix]
    rw [this]
  rw [← hX]
  exact gaTR_gaSubst_eq_zero c u (by simp [c]) _

/-! ### The change of the double star -/

lemma modU_of_coeff {R : Type*} [CommRing R] {F G : Polynomial R} (h : ∀ n < p, F.coeff n = G.coeff n) :
    ModU p F G := by
  rw [ModU, Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [Polynomial.coeff_sub, h n hn, sub_self]

lemma modU_expSeries_add (a b : GA p) : ModU p (expSeries p (a + b)) (expSeries p a * expSeries p b) :=
  modU_of_coeff fun n hn => (expSeries_mul_coeff a b hn).symm

/-- `𝒩(E f) = 𝒩(f)` for `E^p = 1` and `f^p = 0`, hence `𝒫_l(E f) = 𝒫_l(f)`. -/
lemma Pprod_mul_unit {S : Type*} [CommRing S] [Algebra (ZMod p) S] {f E : Polynomial S} (hf : f ^ p = 0)
    (hE : E ^ p = 1) {k : ℕ} (l : Fin k → ℕ) : Pprod p l (E * f) = Pprod p l f := by
  have hN : (E * f) ^ (p - 1) * Polynomial.derivative (E * f) = f ^ (p - 1) * Polynomial.derivative f := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
    rw [Polynomial.derivative_mul, mul_pow]
    have e1 : E ^ (p - 1) * f ^ (p - 1) * (Polynomial.derivative E * f + E * Polynomial.derivative f) =
        E ^ (p - 1) * Polynomial.derivative E * (f ^ (p - 1) * f) +
          (E ^ (p - 1) * E) * (f ^ (p - 1) * Polynomial.derivative f) := by ring
    rw [e1, ← pow_succ, ← pow_succ, hp1, hf, hE, mul_zero, zero_add, one_mul]
  simp only [Pprod, P, hN]

/-- `f_S` and `κ f_S` satisfy the hypotheses of Lemma 3.4 if `f_S` does. -/
lemma nilpHyp_map_gaSubst (c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p) {f : Polynomial (GA p)}
    (hf : NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) f) :
    NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p))
      (f.map (gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _))) := by
  refine ⟨hf.1, fun n => ?_⟩
  rw [Polynomial.coeff_map, RingHom.mem_ker, gaAug_gaSubst]
  exact hf.2 n

lemma nilpHyp_mul_left {f : Polynomial (GA p)} (hf : NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) f)
    (E : Polynomial (GA p)) : NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) (E * f) := by
  refine ⟨hf.1, fun n => ?_⟩
  rw [RingHom.mem_ker, ← Polynomial.coeff_map, Polynomial.map_mul]
  have : f.map gaAug = 0 := by
    ext m; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact RingHom.mem_ker.mp (hf.2 m)
  rw [this, mul_zero, Polynomial.coeff_zero]

/-- **Change of the double star.** Let `κ` substitute the phases by linear forms, one of them zero. If the entries
of `κ f_S` agree modulo `t^p` with those of `f_S` multiplied by row factors `α_i` and column factors `β_j` with
`α_i^p = β_j^p = 1`, then `τ ℛ 𝒫_l(f_S) = 0`. -/
theorem gaTR_Pprod_shear (S : Finset (Fin 4 × Fin 4)) (c : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ZMod p)
    (u₁ : Fin 3 × Fin 3) (hc : c u₁ = 0) (α β : Fin 4 → Polynomial (GA p)) (hα : ∀ i, α i ^ p = 1)
    (hβ : ∀ j, β j ^ p = 1)
    (hentry : ∀ i j, ModU p (Polynomial.C (gYS S (i, j)) *
        expSeries p (gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _) (gPh (i, j))))
      (β j * (α i * (Polynomial.C (gYS S (i, j)) * expSeries p (gPh (i, j))))))
    (hnil : NilpHyp p (RingHom.ker (gaAug : GA p →+* ZMod p)) (fS p S)) (l : Fin 4 → ℕ)
    (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) : gaTR (Pprod p l (fS p S)) = 0 := by
  classical
  set κ := gaSubst (fun u => linPh (c u)) (fun u => linPh_pow _)
  have hκa : ∀ a, κ (algebraMap (ZMod p) (GA p) a) = algebraMap (ZMod p) (GA p) a := gaSubst_algebraMap _ _
  set E := (∏ i, α i) * ∏ j, β j
  have hE : E ^ p = 1 := by
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    simp [hα, hβ]
  -- `κ f_S ≡ E f_S`
  have hmod : ModU p ((fS p S).map κ) (E * fS p S) := by
    have h1 : (fS p S).map κ = (Matrix.of fun i j => Polynomial.C (gYS S (i, j)) *
        expSeries p (κ (gPh (i, j)))).det := by
      rw [fS, map_det_poly]
      congr 1
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.map_mul, Polynomial.map_C,
        map_expSeries_ringHom κ hκa]
      have hy : κ (gYS S (i, j)) = gYS S (i, j) := by
        rw [gYS]; split_ifs
        · exact map_zero _
        · exact gaSubst_gY _ _ _
      rw [hy]
    have h2 : (Matrix.of fun i j => β j * (α i * (Polynomial.C (gYS S (i, j)) * expSeries p (gPh (i, j))))).det =
        E * fS p S := by
      have e1 := Matrix.det_mul_row β (Matrix.of fun i j => α i * (Polynomial.C (gYS S (i, j)) *
        expSeries p (gPh (i, j))))
      have e2 := Matrix.det_mul_column α (Matrix.of fun i j => Polynomial.C (gYS S (i, j)) *
        expSeries p (gPh (i, j)))
      simp only [Matrix.of_apply] at e1 e2
      rw [e1, e2, fS]
      ring
    rw [h1, ← h2]
    exact ModU.det fun i j => hentry i j
  have hf0 : fS p S ^ p = 0 := poly_pow_eq_zero hnil.1 hnil.2
  have hfix : κ (Pprod p l (fS p S)) = Pprod p l (fS p S) := by
    rw [← Pprod_map, nilpotentC p hp.out (GA p) _ _ _ (nilpHyp_map_gaSubst c hnil) (nilpHyp_mul_left hnil E)
      (fun n hn => ModU.coeff_eq hmod hn) 4 l hl, Pprod_mul_unit hf0 hE]
  rw [← hfix]
  exact gaTR_gaSubst_eq_zero c u₁ hc _

end AlonTarsiFourP
