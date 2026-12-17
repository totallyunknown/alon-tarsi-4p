/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovariancePhi

/-!
# `Φ` applied to `𝒢(Y(I + t P_c))` (third step of Lemma 3.1)

* `PhiM_sigma_Gform`: `Φ(𝒢(Y(I + tP_c))) = H_s(y + t^p shift_c(y))` (`tauH`), by the orbit argument over the
  tables and the multiplicativity of `Φ`; the fixed tables are the circulants `C(v)`, and
  `Φ(∏_i (Y_(i,i+d) + t Y_(i,i+d-c))) = y_d + t^p y_(d-c)` (`PhiM_sigma_diag`).
* `PhiM_rename_Gform`: `Φ(𝒢(Y)) = H_s(y)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Rotation

/-- The rotation of the variables `Y_ij ↦ Y_(i+g, j+g)`. -/
def rotV (g : Fin p) : Vt p → Vt p
  | Sum.inl w => Sum.inl (w.1 + g, w.2 + g)
  | Sum.inr u => Sum.inr u

lemma rotV_injective (g : Fin p) : Function.Injective (rotV g) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [rotV, Sum.inl.injEq, reduceCtorEq] at h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [show a = b from Prod.ext (add_right_cancel h1) (add_right_cancel h2)]
  · rfl

lemma mapDomain_rotV_rotE (g : Fin p) (m : Vt p →₀ ℕ) : Finsupp.mapDomain (rotV g) (rotE g m) = m := by
  ext v
  rcases v with w | u
  · have : Sum.inl w = rotV g (Sum.inl (w.1 - g, w.2 - g)) := by simp [rotV]
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply_of_injective (rotV_injective g), rotE_inl]
    simp
  · have : (Sum.inr u : Vt p) = rotV g (Sum.inr u) := rfl
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply_of_injective (rotV_injective g), rotE_inr]

lemma coeff_rename_rotV (g : Fin p) (F : MvPolynomial (Vt p) (ZMod p)) (m : Vt p →₀ ℕ) :
    (rename (rotV g) F).coeff m = F.coeff (rotE g m) := by
  conv_lhs => rw [← mapDomain_rotV_rotE g m]
  exact coeff_rename_mapDomain _ (rotV_injective g) _ _

/-- Rotation invariance as invariance under renaming. -/
def InvR (F : MvPolynomial (Vt p) (ZMod p)) : Prop := ∀ g : Fin p, rename (rotV g) F = F

lemma InvR.invC {F : MvPolynomial (Vt p) (ZMod p)} (hF : InvR F) : InvC F := fun g m => by
  rw [← coeff_rename_rotV, hF g]

lemma InvR.mul {F G : MvPolynomial (Vt p) (ZMod p)} (hF : InvR F) (hG : InvR G) : InvR (F * G) := fun g => by
  rw [map_mul, hF g, hG g]

lemma InvR.pow {F : MvPolynomial (Vt p) (ZMod p)} (hF : InvR F) (n : ℕ) : InvR (F ^ n) := fun g => by
  rw [map_pow, hF g]

lemma invR_prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Vt p) (ZMod p)) (h : ∀ i ∈ s, InvR (F i)) :
    InvR (∏ i ∈ s, F i) := fun g => by
  rw [map_prod]; exact prod_congr rfl fun i hi => h i hi g

lemma PhiM_rename_rotV (g : Fin p) (F : MvPolynomial (Vt p) (ZMod p)) : PhiM (rename (rotV g) F) = PhiM F := by
  ext μ; rw [coeff_PhiM, coeff_PhiM, coeff_rename_rotV, isFixedE_unpsi μ g]

/-- The rotation of the `Y`-variables alone. -/
def rotY (g : Fin p) (w : Fin p × Fin p) : Fin p × Fin p := (w.1 + g, w.2 + g)

lemma sigma_rename_rotY (c g : Fin p) (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    sigmaV (ZMod p) c (rename (rotY g) F) = rename (rotV g) (sigmaV (ZMod p) c F) := by
  have : (sigmaV (ZMod p) c).comp (rename (rotY g)) = (rename (rotV g)).comp (sigmaV (ZMod p) c) := by
    refine MvPolynomial.algHom_ext fun w => ?_
    simp [rotY, rotV, sigmaV, sub_add_eq_add_sub]
  exact congrArg (fun f => f F) this

end Rotation

/-! ## `Φ` of a diagonal -/

section Diagonal

lemma unpsi_injective : Function.Injective (unpsi : (Fin p ⊕ Unit →₀ ℕ) → Vt p →₀ ℕ) := fun a b h => by
  rw [← psiE_unpsi a, ← psiE_unpsi b, h]

/-- The exponent of `∏_(i ∈ t) Y_(i,i+d) ∏_(i ∉ t) t Y_(i,i+d-c)`. -/
noncomputable def eDiag (c d : Fin p) (t : Finset (Fin p)) : Vt p →₀ ℕ :=
  ∑ i ∈ t, Finsupp.single (Sum.inl (i, i + d)) 1 +
    ∑ i ∈ tᶜ, (Finsupp.single (Sum.inr ()) 1 + Finsupp.single (Sum.inl (i, i + d - c)) 1)

lemma eDiag_apply_diag {c : Fin p} (hc : c ≠ 0) (d : Fin p) (t : Finset (Fin p)) (i : Fin p) :
    eDiag c d t (Sum.inl (i, i + d)) = if i ∈ t then 1 else 0 := by
  classical
  simp only [eDiag, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h1 : ∀ i' : Fin p, ((Sum.inl (i', i' + d) : Vt p) = Sum.inl (i, i + d)) ↔ i' = i := fun i' => by
    simp only [Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => h.1
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
  have h2 : ∀ i' : Fin p, ¬ ((Sum.inl (i', i' + d - c) : Vt p) = Sum.inl (i, i + d)) := fun i' h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact hc (by have := h2; rw [sub_eq_iff_eq_add] at this; simpa using this.symm)
  simp only [h1, h2, sum_ite_eq', if_false, add_zero, sum_const_zero, reduceCtorEq]

lemma eDiag_univ (c d : Fin p) : eDiag c d univ = unpsi (Finsupp.single (Sum.inl d) 1) := by
  classical
  ext v
  rcases v with ⟨i, j⟩ | u
  · simp only [eDiag, compl_univ, sum_empty, add_zero, Finsupp.finsetSum_apply, Finsupp.single_apply, unpsi,
      Finsupp.coe_equivFunOnFinite_symm, Sum.inl.injEq, Prod.mk.injEq]
    rw [sum_eq_single i (fun b _ hb => if_neg (fun h => hb h.1)) (by simp)]
    by_cases h : i + d = j
    · rw [if_pos ⟨rfl, h⟩, if_pos (by rw [← h]; abel)]
    · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (by rw [h']; abel))]
  · simp [eDiag, unpsi, Finsupp.single_apply]

lemma eDiag_empty (c d : Fin p) :
    eDiag c d ∅ = unpsi (Finsupp.single (Sum.inl (d - c)) 1 + Finsupp.single (Sum.inr ()) p) := by
  classical
  ext v
  rcases v with ⟨i, j⟩ | u
  · simp only [eDiag, compl_empty, sum_empty, zero_add, Finsupp.finsetSum_apply, Finsupp.add_apply,
      Finsupp.single_apply, unpsi, Finsupp.coe_equivFunOnFinite_symm, reduceCtorEq, if_false, zero_add,
      Sum.inl.injEq, Prod.mk.injEq, add_zero]
    rw [sum_eq_single i (fun b _ hb => if_neg (fun h => hb h.1)) (by simp)]
    by_cases h : i + d - c = j
    · rw [if_pos ⟨rfl, h⟩, if_pos (by rw [← h]; abel)]
    · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (by rw [add_sub_assoc, h']; abel))]
  · simp [eDiag, unpsi, Finsupp.single_apply, Finsupp.finsetSum_apply]

open Fin.CommRing in
lemma eDiag_eq_unpsi {c : Fin p} (hc : c ≠ 0) (d : Fin p) (t : Finset (Fin p)) (μ : Fin p ⊕ Unit →₀ ℕ)
    (h : eDiag c d t = unpsi μ) : t = univ ∨ t = ∅ := by
  classical
  have hconst : ∀ i : Fin p, (i ∈ t ↔ i + 1 ∈ t) := by
    intro i
    have h1 := congrArg (fun f : Vt p →₀ ℕ => f (Sum.inl (i, i + d))) h
    have h2 := congrArg (fun f : Vt p →₀ ℕ => f (Sum.inl (i + 1, i + 1 + d))) h
    simp only [eDiag_apply_diag hc] at h1 h2
    simp only [unpsi, Finsupp.coe_equivFunOnFinite_symm, add_sub_cancel_left] at h1 h2
    rw [← h2] at h1
    by_cases a : i ∈ t <;> by_cases b : i + 1 ∈ t <;> simp_all
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hstep : ∀ (k : ℕ) (j : Fin p), j ∈ t → j + (k : Fin p) ∈ t := by
    intro k
    induction k with
    | zero => intro j hj; simpa using hj
    | succ k ih =>
      intro j hj
      rw [Nat.cast_succ, ← add_assoc]
      exact (hconst _).1 (ih j hj)
  by_cases h0 : (0 : Fin p) ∈ t
  · left
    refine eq_univ_of_forall fun i => ?_
    have := hstep i.val 0 h0
    rwa [zero_add, Fin.cast_val_eq_self] at this
  · right
    refine eq_empty_of_forall_notMem fun i hi => h0 ?_
    have := hstep (p - i.val) i hi
    have e : i + ((p - i.val : ℕ) : Fin p) = 0 := by
      have hi' : ((i.val : ℕ) : Fin p) = i := Fin.cast_val_eq_self i
      calc i + ((p - i.val : ℕ) : Fin p) = ((i.val : ℕ) : Fin p) + ((p - i.val : ℕ) : Fin p) := by rw [hi']
        _ = ((i.val + (p - i.val) : ℕ) : Fin p) := (Nat.cast_add _ _).symm
        _ = 0 := by rw [show i.val + (p - i.val) = p by have := i.2; omega, Fin.natCast_self]
    rwa [e] at this

/-- `Φ(∏_i (Y_(i,i+d) + t Y_(i,i+d-c))) = y_d + t^p y_(d-c)` for `c ≠ 0`. -/
lemma PhiM_sigma_diag {c : Fin p} (hc : c ≠ 0) (d : Fin p) :
    PhiM (∏ i : Fin p, sigmaV (ZMod p) c (X (i, i + d))) =
      X (Sum.inl d) + X (Sum.inr ()) ^ p * X (Sum.inl (d - c)) := by
  classical
  have hp2 : (univ : Finset (Fin p)) ≠ ∅ := by
    have : (0 : Fin p) ∈ (univ : Finset (Fin p)) := mem_univ _
    intro h; rw [h] at this; simp at this
  have hexp : ∏ i : Fin p, sigmaV (ZMod p) c (X (i, i + d)) = ∑ t : Finset (Fin p), monomial (eDiag c d t) 1 := by
    simp only [sigmaV, aeval_X]
    rw [Fintype.prod_add]
    refine sum_congr rfl fun t _ => ?_
    have hm : ∀ v : Vt p, (X v : MvPolynomial (Vt p) (ZMod p)) = monomial (Finsupp.single v 1) 1 := fun v => rfl
    simp only [hm, monomial_mul, mul_one]
    rw [← monomial_sum_one, ← monomial_sum_one, monomial_mul, mul_one]
    rfl
  ext μ
  rw [coeff_PhiM, hexp, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_add (univ : Finset (Fin p)) ∅ hp2]
  · rw [eDiag_univ, eDiag_empty, MvPolynomial.coeff_add, X_pow_eq_monomial,
      show (X (Sum.inl d) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) = monomial (Finsupp.single (Sum.inl d) 1) 1 from rfl,
      show (X (Sum.inl (d - c)) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) =
        monomial (Finsupp.single (Sum.inl (d - c)) 1) 1 from rfl, monomial_mul, mul_one, coeff_monomial,
      coeff_monomial]
    congr 1
    · exact if_congr ⟨fun h => unpsi_injective h, fun h => h ▸ rfl⟩ rfl rfl
    · rw [add_comm (Finsupp.single (Sum.inr ()) p)]
      exact if_congr ⟨fun h => unpsi_injective h, fun h => h ▸ rfl⟩ rfl rfl
  · intro t _ ht
    rw [if_neg]
    intro h
    rcases eDiag_eq_unpsi hc d t μ h with h1 | h1
    · exact ht.1 h1
    · exact ht.2 h1
  · simp
  · simp

end Diagonal

end AlonTarsiFourP
