/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceFirstStep
import AlonTarsiTwoP.CountingLemmas

/-!
# The map `Φ` on rotation invariant polynomials (second step of Lemma 3.1)

The simultaneous rotation `Y_ij ↦ Y_(i+g, j+g)` acts on the monomials in `Y` and `t`. The map `Φ` (`PhiM`) keeps the
monomials fixed by the rotation and sends `∏_(i,d) Y_(i,i+d)^(v_d) t^k` to `y^v t^k`; equivalently
`[y^v t^k] Φ(F) = [Y^(C(v)) t^k] F` (`coeff_PhiM`). On rotation invariant polynomials `Φ` is multiplicative
(`PhiM_mul`), because the pairs of monomials with a fixed product that are not both fixed form orbits of length `p`
(`AlonTarsiTwoP.orbit_sums_pGroup`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Phi

/-- The rotation of the exponents: `(g • m)(Y_ij) = m(Y_(i+g, j+g))`. -/
noncomputable def rotE (g : Fin p) (m : Vt p →₀ ℕ) : Vt p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl w => m (Sum.inl (w.1 + g, w.2 + g))
    | Sum.inr u => m (Sum.inr u)

@[simp] lemma rotE_inl (g : Fin p) (m : Vt p →₀ ℕ) (w : Fin p × Fin p) :
    rotE g m (Sum.inl w) = m (Sum.inl (w.1 + g, w.2 + g)) := rfl

@[simp] lemma rotE_inr (g : Fin p) (m : Vt p →₀ ℕ) (u : Unit) : rotE g m (Sum.inr u) = m (Sum.inr u) := rfl

lemma rotE_zero (m : Vt p →₀ ℕ) : rotE 0 m = m := by
  ext v; rcases v with w | u <;> simp

lemma rotE_add (g h : Fin p) (m : Vt p →₀ ℕ) : rotE (g + h) m = rotE h (rotE g m) := by
  ext v; rcases v with w | u
  · simp only [rotE_inl]; congr 3 <;> abel
  · simp

lemma rotE_add_exp (g : Fin p) (a b : Vt p →₀ ℕ) : rotE g (a + b) = rotE g a + rotE g b := by
  ext v; rcases v with w | u <;> simp

/-- A monomial fixed by the rotation. -/
def IsFixedE (m : Vt p →₀ ℕ) : Prop := ∀ g : Fin p, rotE g m = m

/-- The exponent of `Y^(C(v)) t^k` for `μ = (v, k)`. -/
noncomputable def unpsi (μ : Fin p ⊕ Unit →₀ ℕ) : Vt p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl w => μ (Sum.inl (w.2 - w.1))
    | Sum.inr u => μ (Sum.inr u)

/-- The `y`-exponent of a fixed monomial. -/
noncomputable def psiE (m : Vt p →₀ ℕ) : Fin p ⊕ Unit →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl d => m (Sum.inl (0, d))
    | Sum.inr u => m (Sum.inr u)

lemma isFixedE_unpsi (μ : Fin p ⊕ Unit →₀ ℕ) : IsFixedE (unpsi μ) := fun g => by
  ext v; rcases v with w | u
  · simp only [rotE_inl, unpsi, Finsupp.coe_equivFunOnFinite_symm]
    rw [show w.2 + g - (w.1 + g) = w.2 - w.1 by abel]
  · simp [unpsi]

lemma psiE_unpsi (μ : Fin p ⊕ Unit →₀ ℕ) : psiE (unpsi μ) = μ := by
  ext v; rcases v with d | u <;> simp [psiE, unpsi]

lemma unpsi_psiE {m : Vt p →₀ ℕ} (hm : IsFixedE m) : unpsi (psiE m) = m := by
  ext v; rcases v with w | u
  · simp only [unpsi, psiE, Finsupp.coe_equivFunOnFinite_symm]
    have := congrArg (fun f : Vt p →₀ ℕ => f (Sum.inl (0, w.2 - w.1))) (hm w.1)
    simp only [rotE_inl, zero_add, sub_add_cancel] at this
    rw [← this]
  · simp [unpsi, psiE]

open Classical in
/-- `Φ`: keep the fixed monomials, `∏ Y_(i,i+d)^(v_d) t^k ↦ y^v t^k`. -/
noncomputable def PhiM (F : MvPolynomial (Vt p) (ZMod p)) : MvPolynomial (Fin p ⊕ Unit) (ZMod p) :=
  ∑ m ∈ F.support, if IsFixedE m then monomial (psiE m) (F.coeff m) else 0

lemma coeff_PhiM (F : MvPolynomial (Vt p) (ZMod p)) (μ : Fin p ⊕ Unit →₀ ℕ) :
    (PhiM F).coeff μ = F.coeff (unpsi μ) := by
  classical
  rw [PhiM, MvPolynomial.coeff_sum]
  have h : ∀ m ∈ F.support, (if IsFixedE m then monomial (psiE m) (F.coeff m) else 0 :
      MvPolynomial (Fin p ⊕ Unit) (ZMod p)).coeff μ = if m = unpsi μ then F.coeff m else 0 := by
    intro m _
    split_ifs with h1 h2 h2
    · rw [coeff_monomial, if_pos (by rw [h2, psiE_unpsi])]
    · rw [coeff_monomial, if_neg (fun h => h2 (by rw [← h, unpsi_psiE h1]))]
    · exact absurd (h2 ▸ isFixedE_unpsi μ) h1
    · rfl
  rw [sum_congr rfl h, sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 hm).symm

lemma PhiM_add (F G : MvPolynomial (Vt p) (ZMod p)) : PhiM (F + G) = PhiM F + PhiM G := by
  ext μ; rw [MvPolynomial.coeff_add, coeff_PhiM, coeff_PhiM, coeff_PhiM, MvPolynomial.coeff_add]

lemma PhiM_C_mul (c : ZMod p) (F : MvPolynomial (Vt p) (ZMod p)) : PhiM (C c * F) = C c * PhiM F := by
  ext μ; rw [coeff_PhiM, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_PhiM]

lemma PhiM_zero : PhiM (0 : MvPolynomial (Vt p) (ZMod p)) = 0 := by
  ext μ; rw [coeff_PhiM]; rfl

lemma PhiM_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Vt p) (ZMod p)) :
    PhiM (∑ i ∈ s, F i) = ∑ i ∈ s, PhiM (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PhiM_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, PhiM_add, ih]

/-- Rotation invariance of a polynomial. -/
def InvC (F : MvPolynomial (Vt p) (ZMod p)) : Prop := ∀ (g : Fin p) (m : Vt p →₀ ℕ), F.coeff (rotE g m) = F.coeff m

lemma psiE_add (a b : Vt p →₀ ℕ) : psiE (a + b) = psiE a + psiE b := by
  ext v; rcases v with d | u <;> simp [psiE]

lemma unpsi_add (α β : Fin p ⊕ Unit →₀ ℕ) : unpsi (α + β) = unpsi α + unpsi β := by
  ext v; rcases v with w | u <;> simp [unpsi]

lemma isFixedE_add {a b : Vt p →₀ ℕ} (ha : IsFixedE a) (hb : IsFixedE b) : IsFixedE (a + b) := fun g => by
  rw [rotE_add_exp, ha g, hb g]

/-- **Multiplicativity of `Φ`** on rotation invariant polynomials. -/
theorem PhiM_mul {F G : MvPolynomial (Vt p) (ZMod p)} (hF : InvC F) (hG : InvC G) :
    PhiM (F * G) = PhiM F * PhiM G := by
  classical
  ext μ
  rw [coeff_PhiM, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  simp only [coeff_PhiM]
  set M := unpsi μ with hM
  have hMfix : IsFixedE M := isFixedE_unpsi μ
  -- the action on the pairs with sum `M`
  let U := antidiagonal M
  have hmemU : ∀ (g : Fin p) (x : (Vt p →₀ ℕ) × (Vt p →₀ ℕ)), x ∈ U → (rotE g x.1, rotE g x.2) ∈ U := by
    intro g x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← rotE_add_exp, hx, hMfix g]
  let act : AddAction (Fin p) U :=
    { vadd := fun g x => ⟨(rotE g x.1.1, rotE g x.1.2), hmemU g x.1 x.2⟩
      zero_vadd := fun x => Subtype.ext (Prod.ext (rotE_zero _) (rotE_zero _))
      add_vadd := fun g h x => Subtype.ext (Prod.ext (by rw [add_comm g h]; exact rotE_add h g _)
        (by rw [add_comm g h]; exact rotE_add h g _)) }
  let f : U → ZMod p := fun x => F.coeff x.1.1 * G.coeff x.1.2
  have hf : ∀ (g : Fin p) (x : U), f (g +ᵥ x) = f x := by
    intro g x
    change F.coeff (rotE g x.1.1) * G.coeff (rotE g x.1.2) = _
    rw [hF, hG]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := 1) (by simp)
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hy
  have h1 : ∑ x ∈ antidiagonal M, F.coeff x.1 * G.coeff x.2 = ∑ x : U, f x :=
    (Finset.sum_coe_sort U (fun x => F.coeff x.1 * G.coeff x.2)).symm
  rw [h1, hy]
  -- the fixed pairs
  have hfixiff : ∀ x : U, (∀ g : Fin p, g +ᵥ x = x) ↔ IsFixedE x.1.1 ∧ IsFixedE x.1.2 := by
    intro x
    constructor
    · intro h
      exact ⟨fun g => congrArg (fun z : U => z.1.1) (h g), fun g => congrArg (fun z : U => z.1.2) (h g)⟩
    · rintro ⟨h1, h2⟩ g
      exact Subtype.ext (Prod.ext (h1 g) (h2 g))
  refine Finset.sum_nbij' (fun x => (psiE x.1.1, psiE x.1.2))
    (fun y => if h : (unpsi y.1, unpsi y.2) ∈ U then ⟨_, h⟩ else ⟨(M, 0), by simp [U]⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    have hx' := x.2
    rw [HasAntidiagonal.mem_antidiagonal] at hx' ⊢
    rw [← psiE_add, hx', hM, psiE_unpsi]
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (unpsi y.1, unpsi y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← unpsi_add, hy']
    rw [mem_filter, dif_pos hin]
    exact ⟨mem_univ _, (hfixiff _).2 ⟨isFixedE_unpsi _, isFixedE_unpsi _⟩⟩
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    have hin : (unpsi (psiE x.1.1), unpsi (psiE x.1.2)) ∈ U := by
      rw [unpsi_psiE h1, unpsi_psiE h2]; exact x.2
    simp only [dif_pos hin]
    exact Subtype.ext (Prod.ext (unpsi_psiE h1) (unpsi_psiE h2))
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (unpsi y.1, unpsi y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← unpsi_add, hy']
    simp only [dif_pos hin, psiE_unpsi]
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    change F.coeff x.1.1 * G.coeff x.1.2 = _
    rw [unpsi_psiE h1, unpsi_psiE h2]

end Phi

end AlonTarsiFourP
