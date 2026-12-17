/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.FullSeeds

/-!
# Translation of row `1`

Translating all seeds of row `1` by `c` multiplies `det M` by the seed `δ_c`, so it translates the seed `σZ`
(`rename_sigmaZ`), and `eval_(trRow1 c A)(projP (G(σZ))) = eval_A(projP ((G ∘ (· - c))(σZ)))` (`eval_trRow1`). Grouping
the arrays by the translation class of the seed at `(1, 0)` replaces `G` by `𝒯 G = ∑_c G ∘ (· - c)` and normalises
that seed to `𝓑` (`sum_norm_row1`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {d' p : ℕ} [hp : Fact p.Prime]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

/-- Translation of the seeds of row `1` by `c`. -/
def trRow1 (c : Fin p) (A : MPos → Finset (Fin p)) : MPos → Finset (Fin p) :=
  fun e => if e.1 = 1 then translate (A e) c else A e

/-- The corresponding map of the variables. -/
def rho1 (c : Fin p) (v : MPos × Fin p) : MPos × Fin p := if v.1.1 = 1 then (v.1, v.2 - c) else v

lemma seedPtB_trRow1 (c : Fin p) (A : MPos → Finset (Fin p)) :
    (seedPtB (trRow1 c A) : MPos × Fin p → ZMod p) = seedPtB A ∘ rho1 c := by
  funext v
  by_cases h : v.1.1 = 1
  · simp [seedPtB, trRow1, rho1, h, mem_translate]
  · simp [seedPtB, trRow1, rho1, h]

lemma posDeg_mapDomain_rho1 (c : Fin p) (m : MPos × Fin p →₀ ℕ) (e : MPos) :
    posDeg (m.mapDomain (rho1 c)) e = posDeg m e := by
  classical
  rw [posDeg, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp), posDeg]
  refine Finsupp.sum_congr fun v _ => ?_
  have : (rho1 c v).1 = v.1 := by unfold rho1; split_ifs <;> rfl
  rw [this]

lemma projP_rename_rho1 (c : Fin p) (W : MPos → Prop) [DecidablePred W] (P : SeedQ d' p) :
    projP W (rename (rho1 c) P) = rename (rho1 c) (projP W P) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, projP_sum, projP_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rename_monomial, projP_monomial, projP_monomial]
  simp only [posDeg_mapDomain_rho1]
  split_ifs <;> simp [rename_monomial]

/-- The seed `δ_c`. -/
noncomputable def deltaC (c : Fin p) : CircA p (SeedQ d' p) := circOf fun s => if s = c then 1 else 0

lemma rename_sigmaZ (c : Fin p) (t : Fin p) : rename (rho1 c) (sigmaZ d' p t) = sigmaZ d' p (t - c) := by
  classical
  set f : SeedQ d' p →+* SeedQ d' p := (rename (rho1 c) : SeedQ d' p →ₐ[ZMod p] SeedQ d' p).toRingHom
  have hmap : (Zq d' p).map (circMap f) = (Zq d' p).updateRow 1 ((deltaC (d' := d') c) • (Zq d' p) 1) := by
    refine Matrix.ext fun r j => ?_
    by_cases hr : r = 1
    · subst hr
      rw [Matrix.updateRow_self]
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      simp only [Matrix.map_apply, circMap_apply, Zq, circOf_apply, f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_X, rho1, if_true, Pi.smul_apply, smul_eq_mul, Subring.coe_mul, Matrix.mul_apply, deltaC]
      rw [Finset.sum_eq_single (a + c)]
      · rw [show a + c - a = c by abel, if_pos rfl, one_mul]
        congr 2; abel
      · intro s _ hs; rw [if_neg (fun h => hs (by rw [← h]; abel)), zero_mul]
      · simp
    · rw [Matrix.updateRow_ne hr]
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      simp [Zq, circOf_apply, f, rho1, hr]
  have h1 : rename (rho1 c) (sigmaZ d' p t) = (deltaC c * (Zq d' p).det).1 0 t := by
    rw [sigmaZ, show (rename (rho1 c)) ((Zq d' p).det.1 0 t) = (circMap f (Zq d' p).det).1 0 t from rfl,
      RingHom.map_det]
    change ((Zq d' p).map (circMap f)).det.1 0 t = _
    rw [hmap, det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [h1, Subring.coe_mul, Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [deltaC, circOf_apply, sub_zero, if_true, one_mul, sigmaZ]
    rw [circ_apply_eq (Zq d' p).det.2]
  · intro s _ hs; simp [deltaC, hs]
  · simp

lemma psiOf_rename (c : Fin p) (G : MvPolynomial (Fin p) (ZMod p)) :
    rename (rho1 c) (psiOf (d' := d') G) = psiOf (rename (fun t => t - c) G) := by
  rw [psiOf, psiOf, ← AlgHom.comp_apply, comp_aeval, aeval_rename]
  congr 2
  funext t
  simp only [Function.comp_apply, rename_sigmaZ]

theorem eval_trRow1 (c : Fin p) (A : MPos → Finset (Fin p)) (G : MvPolynomial (Fin p) (ZMod p)) :
    eval (seedPtB (trRow1 c A)) (projP (fun _ => True) (psiOf (d' := d') G)) =
      eval (seedPtB A) (projP (fun _ => True) (psiOf (rename (fun t => t - c) G))) := by
  rw [seedPtB_trRow1, ← eval_rename, ← projP_rename_rho1, psiOf_rename]

lemma card_trRow1 (c : Fin p) (A : MPos → Finset (Fin p)) : ∑ e, (trRow1 c A e).card = ∑ e, (A e).card := by
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [trRow1]; split_ifs <;> simp [card_translate]

/-- The summand `(-1)^|A| eval_A(projP (G(σZ)))`. -/
noncomputable def fA (G : MvPolynomial (Fin p) (ZMod p)) (A : MPos → Finset (Fin p)) : ZMod p :=
  (-1 : ZMod p) ^ (∑ e, (A e).card) * eval (seedPtB A) (projP (fun _ => True) (psiOf (d' := d') G))

lemma fA_sum {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial (Fin p) (ZMod p)) (A : MPos → Finset (Fin p)) :
    fA (d' := d') (∑ i ∈ s, G i) A = ∑ i ∈ s, fA (G i) A := by
  simp only [fA, psiOf, map_sum, projP_sum, Finset.mul_sum]

lemma fA_add (G G' : MvPolynomial (Fin p) (ZMod p)) (A : MPos → Finset (Fin p)) :
    fA (d' := d') (G + G') A = fA G A + fA G' A := by
  simp only [fA, psiOf, map_add, projP_add, mul_add]

lemma fA_neg (G : MvPolynomial (Fin p) (ZMod p)) (A : MPos → Finset (Fin p)) :
    fA (d' := d') (-G) A = -fA G A := by
  have h := fA_add (d' := d') G (-G) A
  rw [add_neg_cancel] at h
  have h0 : fA (d' := d') 0 A = 0 := by simp [fA, psiOf, projP]
  rw [h0] at h
  linear_combination -h

lemma fA_trRow1 (c : Fin p) (G : MvPolynomial (Fin p) (ZMod p)) (A : MPos → Finset (Fin p)) :
    fA (d' := d') G (trRow1 c A) = fA (rename (fun t => t - c) G) A := by
  rw [fA, fA, card_trRow1, eval_trRow1]

lemma trRow1_trRow1 (c c' : Fin p) (A : MPos → Finset (Fin p)) : trRow1 c' (trRow1 c A) = trRow1 (c + c') A := by
  funext e; simp only [trRow1]; split_ifs <;> simp [translate_translate]

lemma trRow1_zero (A : MPos → Finset (Fin p)) : trRow1 0 A = A := by
  funext e; simp only [trRow1]; split_ifs <;> simp [translate_zero]

open Classical in
/-- **Normalisation of the seed at `(1, 0)`.** -/
theorem sum_norm_row1 {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (C : (MPos → Finset (Fin p)) → Prop)
    [DecidablePred C] (hC : ∀ A A', (∀ e, e.1 ≠ 1 → A e = A' e) → (C A ↔ C A')) (G : MvPolynomial (Fin p) (ZMod p)) :
    ∑ A ∈ univ.filter C, fA (d' := d') G A =
      ∑ A ∈ univ.filter (fun A => C A ∧ A (1, 0) ∈ 𝓑), fA (∑ c : Fin p, rename (fun t => t - c) G) A +
      ∑ A ∈ univ.filter (fun A => C A ∧ ¬ IsNonconst p (A (1, 0))), fA G A := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ.filter C) (fun A => IsNonconst p (A (1, 0)))
    (fA (d' := d') G)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  rw [← hsplit]
  refine congrArg (· + _) ?_
  simp only [fA_sum]
  rw [← Finset.sum_product']
  have hCt : ∀ c A, C (trRow1 c A) ↔ C A := fun c A =>
    hC _ _ fun e he => by simp [trRow1, he]
  symm
  refine Finset.sum_bij (fun x _ => trRow1 x.2 x.1) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun A hA => ?_)
    (fun x _ => (fA_trRow1 x.2 G x.1).symm)
  · rw [Finset.mem_product, Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hCt _ _).mpr hx.1.2.1, ?_⟩
    simp only [trRow1, if_true]
    exact isNonconst_translate (h𝓑.1 _ hx.1.2.2) _
  · rw [Finset.mem_product, Finset.mem_filter] at hx hy
    have h10 := congrFun hxy (1, 0)
    simp only [trRow1, if_true] at h10
    obtain ⟨hb, hc⟩ := reps_translate_inj h𝓑 hx.1.2.2 hy.1.2.2 h10
    have h1 : x.1 = y.1 := by
      have := congrArg (trRow1 (-x.2)) hxy
      rw [trRow1_trRow1, trRow1_trRow1, hc, add_neg_cancel, trRow1_zero, trRow1_zero] at this
      exact this
    exact Prod.ext h1 hc
  · rw [Finset.mem_filter] at hA
    obtain ⟨b, ⟨hb, c₀, hbc⟩, -⟩ := h𝓑.2 _ hA.2.2
    refine ⟨(trRow1 c₀ A, -c₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hCt _ _).mpr hA.2.1, ?_⟩, Finset.mem_univ _⟩, ?_⟩
    · simp only [trRow1, if_true]; rw [← hbc]; exact hb
    · simp only
      rw [trRow1_trRow1, add_neg_cancel, trRow1_zero]

end AlonTarsiFourP
