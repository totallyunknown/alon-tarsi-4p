/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksPhi

/-!
# Lemma 3.8 for the index set `κ' ⊕ pt`

`several38`: for the block circulant table `M(m)` with seeds `m_(u,v)` (`u, v ∈ κ' ⊕ pt`),
`p^B(s)` divides the weighted coefficient `M(m)! [Z^(M(m))] det(Z)^s` and its quotient is congruent modulo `p` to
`m! [x^m] H_s(det_A x)`, where `x` is the matrix of seed variables over the group algebra.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (Divided)

variable {p : ℕ} [hp : Fact p.Prime] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The exponent of the seed monomial `x^m` in the target variables. -/
noncomputable def nu38 (m : K38 κ' → K38 κ' → Fin p → ℕ) : GT p (K38 κ') (I38 κ' p) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun x => m (Sum.inr ()) x.1 x.2) fun y => m (Sum.inl y.1.1) y.1.2 y.2)

/-- The last-row variables of the specialised ring. -/
noncomputable def S38 (κ' : Type*) [Fintype κ'] [DecidableEq κ'] (p : ℕ) : Finset (GV p (K38 κ') (I38 κ' p)) :=
  univ.filter fun v => v.isLeft

lemma mapDomain_specV_tab38_eq (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    Finsupp.mapDomain specV (tab38 m) = Gunpsi (scaleR p (nu38 m)) := by
  ext v
  rcases v with ⟨a, ⟨v, j⟩⟩ | ⟨⟨u, v⟩, e⟩
  · rw [mapDomain_specV_inl]
    simp [Gunpsi, nu38, tab38_apply]
  · rw [mapDomain_specV_tab38_inr]
    simp [Gunpsi, nu38]

lemma prod_S38 (f : GV p (K38 κ') (I38 κ' p) → ℤ) :
    ∏ v ∈ S38 κ' p, f v = ∏ w : Fin p × (K38 κ' × Fin p), f (Sum.inl w) := by
  rw [S38, prod_filter, Fintype.prod_sum_type]
  simp

lemma prod_lastS (f : Row38 κ' p × Row38 κ' p → ℤ) :
    ∏ v ∈ lastS κ' p, f v = ∏ a : Fin p, ∏ c : Row38 κ' p, f (Sum.inr ((), a), c) := by
  rw [lastS, prod_filter, Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp [Fintype.prod_prod_type]

lemma prod_S38_eq_lastS (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    ∏ v ∈ S38 κ' p, ((Finsupp.mapDomain specV (tab38 m) v)! : ℤ) = ∏ v ∈ lastS κ' p, ((tab38 m v)! : ℤ) := by
  rw [prod_S38, prod_lastS, Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => ?_
  rw [← Fintype.prod_equiv eqR.symm (fun x => ((tab38 m (Sum.inr ((), a), eqR.symm x))! : ℤ)) _ (fun _ => rfl)]
  refine prod_congr rfl fun x _ => ?_
  rw [mapDomain_specV_inl]

lemma prod_tab38_factorial (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    ((∏ x, ((tab38 m x)! : ℤ) : ℤ) : ZMod p) = ∏ u, ∏ v, ∏ e, ((m u v e)! : ZMod p) := by
  push_cast
  rw [Fintype.prod_prod_type]
  rw [← Fintype.prod_equiv eqR.symm (fun r => ∏ c, (((tab38 m (eqR.symm r, c))! : ℕ) : ZMod p)) _ (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun u _ => ?_
  have h1 : ∀ i : Fin p, ∏ c, (((tab38 m (eqR.symm (u, i), c))! : ℕ) : ZMod p) =
      ∏ v, ∏ e, ((m u v e)! : ZMod p) := by
    intro i
    rw [← Fintype.prod_equiv eqR.symm (fun x => (((tab38 m (eqR.symm (u, i), eqR.symm x))! : ℕ) : ZMod p)) _
      (fun _ => rfl), Fintype.prod_prod_type]
    refine prod_congr rfl fun v _ => ?_
    refine Fintype.prod_equiv (Equiv.subRight i) _ _ fun j => ?_
    simp [tab38_apply]
  simp only [h1, prod_const, card_univ, Fintype.card_fin, ZMod.pow_card]

/-- **Lemma 3.8 for `κ' ⊕ pt`.** -/
theorem several38 {s : ℕ} (hs : s ≤ (p - 1) * p) (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    (p : ℤ) ^ B p p s ∣ (∏ x, ((tab38 m x)! : ℤ)) * ((Zgen κ' p).det ^ s).coeff (tab38 m) ∧
    ((((∏ x, ((tab38 m x)! : ℤ)) * ((Zgen κ' p).det ^ s).coeff (tab38 m)) / (p : ℤ) ^ B p p s : ℤ) : ZMod p) =
      (∏ u, ∏ v, ∏ e, ((m u v e)! : ZMod p)) *
        (aeval (fun d => (xs38 (p := p) (κ' := κ')).det.coeff d) (H p s)).coeff (nu38 m) := by
  classical
  set N₀ := tab38 (p := p) m with hN₀
  set μ := Finsupp.mapDomain specV N₀ with hμ
  set P := (Zgen κ' p).det ^ s with hP
  set E : ℤ := ∏ v ∈ lastS κ' p, ((N₀ v)! : ℤ) with hE
  set U : ℤ := ∏ v ∈ univ.filter (fun v => v ∉ lastS κ' p), ((N₀ v)! : ℤ) with hU
  have hall : ∏ x, ((N₀ x)! : ℤ) = E * U := by
    rw [hE, hU, ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ lastS κ' p)]
    congr 1
    exact prod_congr (by ext v; simp) fun _ _ => rfl
  have hdvd : (p : ℤ) ^ B p p s ∣ E * P.coeff N₀ := dvd_lastRow hs N₀
  have hσ : ∀ w n, Divided (S38 κ' p) (n ! : ℤ) (sigma38 (κ' := κ') (X w) ^ n) := by
    intro w n
    rw [sigma38_X]
    exact divided_linear_pow _ _ (fun x _ => by simp [S38]) _ n
  have hA := (claimA_gen hs (sigma38 (κ' := κ')) (S38 κ' p) hσ μ).2
  rw [prod_S38_eq_lastS, map_pow, ← rename_specV_det, ← map_pow, orbit38 hs m] at hA
  -- the form side
  have hform : (substP sigma38 (Gform p s)).coeff μ =
      (aeval (fun d => (xs38 (p := p) (κ' := κ')).det.coeff d) (H p s)).coeff (nu38 m) := by
    rw [← kap38_eq, hμ, mapDomain_specV_tab38_eq, ← coeff_GPhi, GPhi_kap38_Gform, aeval_psi38,
      coeff_pexp p hp.out.pos]
    rw [show (psi38' (κ' := κ') : Fin p → _) = fun d => (xs38 (p := p) (κ' := κ')).det.coeff d from
      funext psi38'_eq_det]
  rw [hform] at hA
  refine ⟨by rw [hall, mul_comm E U, mul_assoc]; exact dvd_mul_of_dvd_right hdvd _, ?_⟩
  rw [hall, mul_comm E U, mul_assoc, Int.mul_ediv_assoc _ hdvd, Int.cast_mul, ← hA, ← mul_assoc,
    ← Int.cast_mul, mul_comm U E, ← hall, prod_tab38_factorial]

end AlonTarsiFourP
