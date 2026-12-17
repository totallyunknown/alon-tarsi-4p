/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.RowPairs

/-!
# Proposition 7.4: states

For a colour vector `u`, a *state* is `X = (x_0, …, x_3) ∈ L^4` with `∑_i x_i = ∑_i u_i x_i = 0` (`IsState`). The
quadruples `(W_0, …, W_3)` of `𝒞(u)` correspond to four states `X, Y, Z, W` (the spatial rows) with `X + Y + Z + W = 0`
(`colourSum_eq_states`). By Lemma 7.3 the product `∏_i A(W_i)` is `∏_i (1/s_(i,h(i)))` times `r_*(X) r_*(Y) r_*(Z) r_*(W)`
times a sum over `I ∈ {0,1}^4` (`prod_resWeight`).
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime]

/-- States and families of four vectors: `X i` is the row of colour `i`. -/
abbrev St (p : ℕ) := Fin 4 → Fin 4 → ZMod p

instance instFintypeSt : Fintype (St p) := Pi.instFintype

/-- `X` is a state for the colours `u`. -/
def IsState (u : Fin 4 → ZMod p) (X : St p) : Prop :=
  (∀ i, ∑ c, X i c = 0) ∧ ∑ i, X i = 0 ∧ ∑ i, u i • X i = 0

/-- `r_*(X) = ∏_i r(x_i)`. -/
noncomputable def rStar (X : St p) : ZMod p := ∏ i, rW (X i)

/-- The component `q_I` of `q ∈ 𝔽_p^2`. -/
def comp (q : ZMod p × ZMod p) (k : Fin 2) : ZMod p := if k = 0 then q.1 else q.2

/-- The sign `(-1)^|I|`. -/
def sgnI (I : Fin 4 → Fin 2) : ZMod p := ∏ i, if I i = 0 then 1 else -1

/-- The colour matrix `W_i` of four states: its rows are the entries of colour `i`. -/
def M4 (Q : (St p × St p) × (St p × St p)) (i : Fin 4) : Matrix (Fin 4) (Fin 4) (ZMod p) :=
  ![Q.1.1 i, Q.1.2 i, Q.2.1 i, Q.2.2 i]

/-- The four states of a quadruple. -/
def toStates : (Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) ≃ (St p × St p) × (St p × St p) where
  toFun W := ((fun i => W i 0, fun i => W i 1), (fun i => W i 2, fun i => W i 3))
  invFun Q := M4 Q
  left_inv W := by
    funext i r
    fin_cases r <;> rfl
  right_inv Q := rfl

/-- The condition on four states. -/
def Cond4 (u : Fin 4 → ZMod p) (Q : (St p × St p) × (St p × St p)) : Prop :=
  IsState u Q.1.1 ∧ IsState u Q.1.2 ∧ IsState u Q.2.1 ∧ IsState u Q.2.2 ∧ Q.1.1 + Q.1.2 + Q.2.1 + Q.2.2 = 0

lemma cond_iff (u : Fin 4 → ZMod p) (Q : (St p × St p) × (St p × St p)) :
    ((∀ i, InV p (M4 Q i)) ∧ ∑ i, M4 Q i = 0 ∧ ∑ i, u i • M4 Q i = 0) ↔ Cond4 u Q := by
  obtain ⟨⟨X, Y⟩, ⟨Z, W⟩⟩ := Q
  have hm : ∀ (M N : Matrix (Fin 4) (Fin 4) (ZMod p)), M = N ↔ ∀ r, M r = N r := fun M N =>
    ⟨fun h r => h ▸ rfl, fun h => funext h⟩
  have hs : ∀ (F : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (r : Fin 4), (∑ i, F i) r = ∑ i, F i r := fun F r =>
    Finset.sum_apply r _ _
  have hu : ∀ (F : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (r : Fin 4), (∑ i, u i • F i) r = ∑ i, u i • F i r :=
    fun F r => by rw [hs]; rfl
  have h1 : (∀ i, InV p (M4 ((X, Y), (Z, W)) i)) ↔ ((∀ i, ∑ c, X i c = 0) ∧ (∀ i, ∑ c, Y i c = 0) ∧
      (∀ i, ∑ c, Z i c = 0) ∧ (∀ i, ∑ c, W i c = 0)) ∧ X + Y + Z + W = 0 := by
    simp only [InV, M4, funext_iff, Pi.add_apply, Pi.zero_apply, Fin.forall_fin_succ, Fin.sum_univ_four,
      IsEmpty.forall_iff, and_true]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    tauto
  have h2 : (∑ i, M4 ((X, Y), (Z, W)) i = 0) ↔ ∑ i, X i = 0 ∧ ∑ i, Y i = 0 ∧ ∑ i, Z i = 0 ∧ ∑ i, W i = 0 := by
    rw [hm]
    simp only [hs, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    rfl
  have h3 : (∑ i, u i • M4 ((X, Y), (Z, W)) i = 0) ↔
      ∑ i, u i • X i = 0 ∧ ∑ i, u i • Y i = 0 ∧ ∑ i, u i • Z i = 0 ∧ ∑ i, u i • W i = 0 := by
    rw [hm]
    simp only [hu, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    rfl
  rw [h1, h2, h3]
  simp only [Cond4, IsState]
  tauto

open Classical in
lemma colourSum_eq_states (u : Fin 4 → ZMod p) :
    colourSum p u = ∑ Q : (St p × St p) × (St p × St p), if Cond4 u Q then ∏ i, resWeight p (M4 Q i) else 0 := by
  rw [colourSum, ← (toStates (p := p)).symm.sum_comp]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have : (toStates (p := p)).symm Q = M4 Q := rfl
  rw [this]
  exact if_congr (cond_iff u Q) rfl rfl

lemma det2_sum (q q' : ZMod p × ZMod p) :
    det2 q q' = ∑ k : Fin 2, (if k = 0 then 1 else -1) * comp q k * comp q' (Fin.rev k) := by
  rw [Fin.sum_univ_two, det2]
  simp [comp]
  ring

lemma prod_det2 (q q' : Fin 4 → ZMod p × ZMod p) :
    ∏ i, det2 (q i) (q' i) = ∑ I : Fin 4 → Fin 2, sgnI I * (∏ i, comp (q i) (I i)) * ∏ i, comp (q' i) (Fin.rev (I i)) := by
  simp_rw [det2_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sgnI, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- `s_i = x_i + y_i`, `q_i = q_(s_i)(a_(s_i)(x_i, y_i))`, `q'_i = q_(s_i)(a_(s_i)(z_i, w_i))`. -/
def sQ (Q : (St p × St p) × (St p × St p)) (i : Fin 4) : Fin 4 → ZMod p := Q.1.1 i + Q.1.2 i

/-- The first projections. -/
noncomputable def qQ (Q : (St p × St p) × (St p × St p)) (i : Fin 4) : ZMod p × ZMod p :=
  qS (sQ Q i) (aS (sQ Q i) (Q.1.1 i) (Q.1.2 i))

/-- The second projections. -/
noncomputable def qQ' (Q : (St p × St p) × (St p × St p)) (i : Fin 4) : ZMod p × ZMod p :=
  qS (sQ Q i) (aS (sQ Q i) (Q.2.1 i) (Q.2.2 i))

open Classical in
lemma prod_resWeight (hpo : Odd p) (u : Fin 4 → ZMod p) (Q : (St p × St p) × (St p × St p)) (hQ : Cond4 u Q) :
    ∏ i, resWeight p (M4 Q i) = if ∀ i, sQ Q i ≠ 0 then
      (∏ i, sQ Q i (piv (sQ Q i)))⁻¹ * (rStar Q.1.1 * rStar Q.1.2 * rStar Q.2.1 * rStar Q.2.2) *
        ∑ I : Fin 4 → Fin 2, sgnI I * (∏ i, comp (qQ Q i) (I i)) * ∏ i, comp (qQ' Q i) (Fin.rev (I i))
      else 0 := by
  have hV : ∀ i, InV p (M4 Q i) := ((cond_iff u Q).mpr hQ).1
  split_ifs with hs
  · have e : ∀ i, resWeight p (M4 Q i) = -(rW (Q.1.1 i) * rW (Q.1.2 i) * rW (Q.2.1 i) * rW (Q.2.2 i)) *
        (sQ Q i (piv (sQ Q i)))⁻¹ * det2 (qQ Q i) (qQ' Q i) := fun i =>
      (lemma73 hpo (M4 Q i) (hV i)).2 (hs i)
    simp_rw [e]
    rw [← prod_det2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, rStar]
    ring
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((lemma73 hpo (M4 Q i) (hV i)).1 hi)

end AlonTarsiFourP
