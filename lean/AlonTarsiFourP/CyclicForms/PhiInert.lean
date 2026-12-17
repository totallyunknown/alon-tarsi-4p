/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.ClaimGeneral
import AlonTarsiTwoP.CountingLemmas

/-!
# The map `Φ` for a block row with inert variables

The general form of `CyclicForms/CovariancePhi.lean`: the variables are `Y_(a,(u,i))` (`a, i ∈ ℤ/p`, `u ∈ κ`, a `p × (κ × p)` block
row) and inert variables indexed by `ι`. The rotation acts by `Y_(a,(u,i)) ↦ Y_(a+g,(u,i+g))`; `GPhi` keeps the fixed
monomials and sends `∏_(a,u,e) Y_(a,(u,a+e))^(v_(u,e))` to `y^v` (`coeff_GPhi`), and it is multiplicative on
rotation invariant polynomials (`GPhi_mul`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The variables `Y_(a,(u,i))` and the inert variables. -/
abbrev GV (p : ℕ) (κ ι : Type*) := (Fin p × (κ × Fin p)) ⊕ ι

/-- The target variables `y_(u,e)` and the inert variables. -/
abbrev GT (p : ℕ) (κ ι : Type*) := (κ × Fin p) ⊕ ι

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

section GPhi

/-- The rotation of the exponents: `(g • m)(Y_ij) = m(Y_(i+g, j+g))`. -/
noncomputable def GrotE (g : Fin p) (m : GV p κ ι →₀ ℕ) : GV p κ ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl w => m (Sum.inl (w.1 + g, (w.2.1, w.2.2 + g)))
    | Sum.inr u => m (Sum.inr u)

@[simp] lemma GrotE_inl (g : Fin p) (m : GV p κ ι →₀ ℕ) (w : Fin p × (κ × Fin p)) :
    GrotE g m (Sum.inl w) = m (Sum.inl (w.1 + g, (w.2.1, w.2.2 + g))) := rfl

@[simp] lemma GrotE_inr (g : Fin p) (m : GV p κ ι →₀ ℕ) (u : ι) : GrotE g m (Sum.inr u) = m (Sum.inr u) := rfl

lemma GrotE_zero (m : GV p κ ι →₀ ℕ) : GrotE 0 m = m := by
  ext v; rcases v with w | u <;> simp

lemma GrotE_add (g h : Fin p) (m : GV p κ ι →₀ ℕ) : GrotE (g + h) m = GrotE h (GrotE g m) := by
  ext v; rcases v with w | u
  · simp only [GrotE_inl]; congr 3
    · abel
    · congr 1; abel
  · simp

lemma GrotE_add_exp (g : Fin p) (a b : GV p κ ι →₀ ℕ) : GrotE g (a + b) = GrotE g a + GrotE g b := by
  ext v; rcases v with w | u <;> simp

/-- A monomial fixed by the rotation. -/
def GIsFixed (m : GV p κ ι →₀ ℕ) : Prop := ∀ g : Fin p, GrotE g m = m

/-- The exponent of `Y^(C(v)) t^k` for `μ = (v, k)`. -/
noncomputable def Gunpsi (μ : GT p κ ι →₀ ℕ) : GV p κ ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl w => μ (Sum.inl (w.2.1, w.2.2 - w.1))
    | Sum.inr u => μ (Sum.inr u)

/-- The `y`-exponent of a fixed monomial. -/
noncomputable def GpsiE (m : GV p κ ι →₀ ℕ) : GT p κ ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v with
    | Sum.inl d => m (Sum.inl (0, (d.1, d.2)))
    | Sum.inr u => m (Sum.inr u)

lemma gIsFixed_Gunpsi (μ : GT p κ ι →₀ ℕ) : GIsFixed (Gunpsi μ) := fun g => by
  ext v; rcases v with w | u
  · simp only [GrotE_inl, Gunpsi, Finsupp.coe_equivFunOnFinite_symm]
    rw [show w.2.2 + g - (w.1 + g) = w.2.2 - w.1 by abel]
  · simp [Gunpsi]

lemma GpsiE_Gunpsi (μ : GT p κ ι →₀ ℕ) : GpsiE (Gunpsi μ) = μ := by
  ext v; rcases v with d | u <;> simp [GpsiE, Gunpsi]

lemma Gunpsi_GpsiE {m : GV p κ ι →₀ ℕ} (hm : GIsFixed m) : Gunpsi (GpsiE m) = m := by
  ext v; rcases v with w | u
  · simp only [Gunpsi, GpsiE, Finsupp.coe_equivFunOnFinite_symm]
    have := congrArg (fun f : GV p κ ι →₀ ℕ => f (Sum.inl (0, (w.2.1, w.2.2 - w.1)))) (hm w.1)
    simp only [GrotE_inl, zero_add, sub_add_cancel] at this
    rw [← this]
  · simp [Gunpsi, GpsiE]

open Classical in
/-- `Φ`: keep the fixed monomials, `∏ Y_(i,i+d)^(v_d) t^k ↦ y^v t^k`. -/
noncomputable def GPhi (F : MvPolynomial (GV p κ ι) (ZMod p)) : MvPolynomial (GT p κ ι) (ZMod p) :=
  ∑ m ∈ F.support, if GIsFixed m then monomial (GpsiE m) (F.coeff m) else 0

lemma coeff_GPhi (F : MvPolynomial (GV p κ ι) (ZMod p)) (μ : GT p κ ι →₀ ℕ) :
    (GPhi F).coeff μ = F.coeff (Gunpsi μ) := by
  classical
  rw [GPhi, MvPolynomial.coeff_sum]
  have h : ∀ m ∈ F.support, (if GIsFixed m then monomial (GpsiE m) (F.coeff m) else 0 :
      MvPolynomial (GT p κ ι) (ZMod p)).coeff μ = if m = Gunpsi μ then F.coeff m else 0 := by
    intro m _
    split_ifs with h1 h2 h2
    · rw [coeff_monomial, if_pos (by rw [h2, GpsiE_Gunpsi])]
    · rw [coeff_monomial, if_neg (fun h => h2 (by rw [← h, Gunpsi_GpsiE h1]))]
    · exact absurd (h2 ▸ gIsFixed_Gunpsi μ) h1
    · rfl
  rw [sum_congr rfl h, sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 hm).symm

lemma GPhi_add (F G : MvPolynomial (GV p κ ι) (ZMod p)) : GPhi (F + G) = GPhi F + GPhi G := by
  ext μ; rw [MvPolynomial.coeff_add, coeff_GPhi, coeff_GPhi, coeff_GPhi, MvPolynomial.coeff_add]

lemma GPhi_C_mul (c : ZMod p) (F : MvPolynomial (GV p κ ι) (ZMod p)) : GPhi (C c * F) = C c * GPhi F := by
  ext μ; rw [coeff_GPhi, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_GPhi]

lemma GPhi_zero : GPhi (0 : MvPolynomial (GV p κ ι) (ZMod p)) = 0 := by
  ext μ; rw [coeff_GPhi]; rfl

lemma GPhi_sum {τ : Type*} (s : Finset τ) (F : τ → MvPolynomial (GV p κ ι) (ZMod p)) :
    GPhi (∑ i ∈ s, F i) = ∑ i ∈ s, GPhi (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GPhi_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, GPhi_add, ih]

/-- Rotation invariance of a polynomial. -/
def GInvC (F : MvPolynomial (GV p κ ι) (ZMod p)) : Prop := ∀ (g : Fin p) (m : GV p κ ι →₀ ℕ), F.coeff (GrotE g m) = F.coeff m

lemma GpsiE_add (a b : GV p κ ι →₀ ℕ) : GpsiE (a + b) = GpsiE a + GpsiE b := by
  ext v; rcases v with d | u <;> simp [GpsiE]

lemma Gunpsi_add (α β : GT p κ ι →₀ ℕ) : Gunpsi (α + β) = Gunpsi α + Gunpsi β := by
  ext v; rcases v with w | u <;> simp [Gunpsi]

lemma gIsFixed_add {a b : GV p κ ι →₀ ℕ} (ha : GIsFixed a) (hb : GIsFixed b) : GIsFixed (a + b) := fun g => by
  rw [GrotE_add_exp, ha g, hb g]

/-- **Multiplicativity of `Φ`** on rotation invariant polynomials. -/
theorem GPhi_mul {F G : MvPolynomial (GV p κ ι) (ZMod p)} (hF : GInvC F) (hG : GInvC G) :
    GPhi (F * G) = GPhi F * GPhi G := by
  classical
  ext μ
  rw [coeff_GPhi, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  simp only [coeff_GPhi]
  set M := Gunpsi μ with hM
  have hMfix : GIsFixed M := gIsFixed_Gunpsi μ
  -- the action on the pairs with sum `M`
  let U := antidiagonal M
  have hmemU : ∀ (g : Fin p) (x : (GV p κ ι →₀ ℕ) × (GV p κ ι →₀ ℕ)), x ∈ U → (GrotE g x.1, GrotE g x.2) ∈ U := by
    intro g x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← GrotE_add_exp, hx, hMfix g]
  let act : AddAction (Fin p) U :=
    { vadd := fun g x => ⟨(GrotE g x.1.1, GrotE g x.1.2), hmemU g x.1 x.2⟩
      zero_vadd := fun x => Subtype.ext (Prod.ext (GrotE_zero _) (GrotE_zero _))
      add_vadd := fun g h x => Subtype.ext (Prod.ext (by rw [add_comm g h]; exact GrotE_add h g _)
        (by rw [add_comm g h]; exact GrotE_add h g _)) }
  let f : U → ZMod p := fun x => F.coeff x.1.1 * G.coeff x.1.2
  have hf : ∀ (g : Fin p) (x : U), f (g +ᵥ x) = f x := by
    intro g x
    change F.coeff (GrotE g x.1.1) * G.coeff (GrotE g x.1.2) = _
    rw [hF, hG]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := 1) (by simp)
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hy
  have h1 : ∑ x ∈ antidiagonal M, F.coeff x.1 * G.coeff x.2 = ∑ x : U, f x :=
    (Finset.sum_coe_sort U (fun x => F.coeff x.1 * G.coeff x.2)).symm
  rw [h1, hy]
  -- the fixed pairs
  have hfixiff : ∀ x : U, (∀ g : Fin p, g +ᵥ x = x) ↔ GIsFixed x.1.1 ∧ GIsFixed x.1.2 := by
    intro x
    constructor
    · intro h
      exact ⟨fun g => congrArg (fun z : U => z.1.1) (h g), fun g => congrArg (fun z : U => z.1.2) (h g)⟩
    · rintro ⟨h1, h2⟩ g
      exact Subtype.ext (Prod.ext (h1 g) (h2 g))
  refine Finset.sum_nbij' (fun x => (GpsiE x.1.1, GpsiE x.1.2))
    (fun y => if h : (Gunpsi y.1, Gunpsi y.2) ∈ U then ⟨_, h⟩ else ⟨(M, 0), by simp [U]⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    have hx' := x.2
    rw [HasAntidiagonal.mem_antidiagonal] at hx' ⊢
    rw [← GpsiE_add, hx', hM, GpsiE_Gunpsi]
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (Gunpsi y.1, Gunpsi y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← Gunpsi_add, hy']
    rw [mem_filter, dif_pos hin]
    exact ⟨mem_univ _, (hfixiff _).2 ⟨gIsFixed_Gunpsi _, gIsFixed_Gunpsi _⟩⟩
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    have hin : (Gunpsi (GpsiE x.1.1), Gunpsi (GpsiE x.1.2)) ∈ U := by
      rw [Gunpsi_GpsiE h1, Gunpsi_GpsiE h2]; exact x.2
    simp only [dif_pos hin]
    exact Subtype.ext (Prod.ext (Gunpsi_GpsiE h1) (Gunpsi_GpsiE h2))
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (Gunpsi y.1, Gunpsi y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← Gunpsi_add, hy']
    simp only [dif_pos hin, GpsiE_Gunpsi]
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    change F.coeff x.1.1 * G.coeff x.1.2 = _
    rw [Gunpsi_GpsiE h1, Gunpsi_GpsiE h2]

end GPhi

end AlonTarsiFourP
