/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.PhiInert
import AlonTarsiFourP.CyclicForms.CovarianceKappa

/-!
# Rotations and the orbit argument for `GPhi`

The general forms of the rotation lemmas of `CyclicForms/CovarianceRotation.lean` and of `PhiM_kappa_Gform`: for an algebra homomorphism
`kap` from the polynomials in the `p × p` matrix `W` to the polynomials in the block row and the inert variables that
commutes with the rotations, `Φ(kap(𝒢)) = H_s(ψ)` with `ψ_d = Φ(kap(∏_i W_(i,i+d)))` (`GPhi_kappa_Gform`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff sgn)

variable {p : ℕ} [hp : Fact p.Prime]

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

section GRotation

/-- The rotation of the variables `Y_ij ↦ Y_(i+g, j+g)`. -/
def GrotV (g : Fin p) : GV p κ ι → GV p κ ι
  | Sum.inl w => Sum.inl (w.1 + g, (w.2.1, w.2.2 + g))
  | Sum.inr u => Sum.inr u

lemma GrotV_injective (g : Fin p) : Function.Injective (GrotV (κ := κ) (ι := ι) g) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [GrotV, Sum.inl.injEq, reduceCtorEq] at h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    rw [show a = b from Prod.ext (add_right_cancel h1) (Prod.ext h3 (add_right_cancel h4))]
  · rw [h]

lemma mapDomain_GrotV_GrotE (g : Fin p) (m : GV p κ ι →₀ ℕ) : Finsupp.mapDomain (GrotV g) (GrotE g m) = m := by
  ext v
  rcases v with w | u
  · have : (Sum.inl w : GV p κ ι) = GrotV g (Sum.inl (w.1 - g, (w.2.1, w.2.2 - g))) := by simp [GrotV]
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply_of_injective (GrotV_injective g), GrotE_inl]
    simp
  · have : (Sum.inr u : GV p κ ι) = GrotV g (Sum.inr u) := rfl
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply_of_injective (GrotV_injective g), GrotE_inr]

lemma coeff_rename_GrotV (g : Fin p) (F : MvPolynomial (GV p κ ι) (ZMod p)) (m : GV p κ ι →₀ ℕ) :
    (rename (GrotV g) F).coeff m = F.coeff (GrotE g m) := by
  conv_lhs => rw [← mapDomain_GrotV_GrotE g m]
  exact coeff_rename_mapDomain _ (GrotV_injective g) _ _

/-- Rotation invariance as invariance under renaming. -/
def GInvR (F : MvPolynomial (GV p κ ι) (ZMod p)) : Prop := ∀ g : Fin p, rename (GrotV g) F = F

lemma GInvR.invC {F : MvPolynomial (GV p κ ι) (ZMod p)} (hF : GInvR F) : GInvC F := fun g m => by
  rw [← coeff_rename_GrotV, hF g]

lemma GInvR.mul {F G : MvPolynomial (GV p κ ι) (ZMod p)} (hF : GInvR F) (hG : GInvR G) : GInvR (F * G) := fun g => by
  rw [map_mul, hF g, hG g]

lemma GInvR.pow {F : MvPolynomial (GV p κ ι) (ZMod p)} (hF : GInvR F) (n : ℕ) : GInvR (F ^ n) := fun g => by
  rw [map_pow, hF g]

lemma gInvR_prod {τ : Type*} (s : Finset τ) (F : τ → MvPolynomial (GV p κ ι) (ZMod p)) (h : ∀ i ∈ s, GInvR (F i)) :
    GInvR (∏ i ∈ s, F i) := fun g => by
  rw [map_prod]; exact prod_congr rfl fun i hi => h i hi g

lemma GPhi_rename_GrotV (g : Fin p) (F : MvPolynomial (GV p κ ι) (ZMod p)) : GPhi (rename (GrotV g) F) = GPhi F := by
  ext μ; rw [coeff_GPhi, coeff_GPhi, coeff_rename_GrotV, gIsFixed_Gunpsi μ g]

end GRotation

section GKappa

lemma GPhi_one : GPhi (1 : MvPolynomial (GV p κ ι) (ZMod p)) = 1 := by
  classical
  ext μ
  rw [coeff_GPhi, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
  by_cases h : μ = 0
  · rw [if_pos (show 0 = μ from h.symm), if_pos (show (0 : GV p κ ι →₀ ℕ) = Gunpsi μ by
      rw [h]; ext v; rcases v with w | u <;> simp [Gunpsi])]
  · rw [if_neg (show ¬ (0 : GV p κ ι →₀ ℕ) = Gunpsi μ from fun h0 => h (by
      rw [← GpsiE_Gunpsi μ, ← h0]; ext v; rcases v with d | u <;> simp [GpsiE])),
      if_neg (show ¬ (0 : GT p κ ι →₀ ℕ) = μ from fun h' => h h'.symm)]

lemma GPhi_pow {F : MvPolynomial (GV p κ ι) (ZMod p)} (hF : GInvR F) (n : ℕ) : GPhi (F ^ n) = GPhi F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, GPhi_one]
  | succ n ih => rw [pow_succ, GPhi_mul (hF.pow n).invC hF.invC, ih, pow_succ]

lemma GPhi_prod_pow (F : Fin p → MvPolynomial (GV p κ ι) (ZMod p)) (hF : ∀ d, GInvR (F d)) (v : Fin p → ℕ) :
    GPhi (∏ d, F d ^ v d) = ∏ d, GPhi (F d) ^ v d := by
  classical
  have : ∀ s : Finset (Fin p), GPhi (∏ d ∈ s, F d ^ v d) = ∏ d ∈ s, GPhi (F d) ^ v d := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, prod_empty, GPhi_one]
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, GPhi_mul ((hF a).pow _).invC
        (gInvR_prod s _ fun d _ => (hF d).pow _).invC, GPhi_pow (hF a), ih]
  exact this univ

variable (kap : MvPolynomial (Fin p × Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (GV p κ ι) (ZMod p))

/-- **`Φ(κ(𝒢)) = H_s(ψ)`** for a rotation equivariant `κ` with `Φ(κ(∏_i Y_(i,i+d))) = ψ_d`. -/
theorem GPhi_kappa_Gform (hκ : ∀ g F, kap (rename (rotY g) F) = rename (GrotV g) (kap F)) (s : ℕ)
    (ψ : Fin p → MvPolynomial (GT p κ ι) (ZMod p)) (hψ : ∀ d, GPhi (kap (Qd d)) = ψ d) :
    GPhi (kap (Gform p s)) = aeval ψ (H p s) := by
  classical
  set cN : (Fin p × Fin p →₀ ℕ) → ZMod p := fun N => gN p s N * (∏ w, ((N w)! : ZMod p))⁻¹ with hcN
  have hL : GPhi (kap (Gform p s)) = ∑ N ∈ redExps p, C (cN N) * GPhi (kap (monomial N 1)) := by
    rw [Gform, map_sum, GPhi_sum]
    refine sum_congr rfl fun N _ => ?_
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, GPhi_C_mul]
  -- the orbit argument
  let U := redExps p
  let act : AddAction (Fin p) U :=
    { vadd := fun g N => ⟨Finsupp.mapDomain (rotY g) N.1, mapDomain_rotY_mem N.2⟩
      zero_vadd := fun N => Subtype.ext (by
        change Finsupp.mapDomain (rotY 0) N.1 = N.1
        rw [rotY_zero, Finsupp.mapDomain_id])
      add_vadd := fun g h N => Subtype.ext (by
        change Finsupp.mapDomain (rotY (g + h)) N.1 = Finsupp.mapDomain (rotY g) (Finsupp.mapDomain (rotY h) N.1)
        rw [rotY_add, Finsupp.mapDomain_comp]) }
  let f : U → MvPolynomial (GT p κ ι) (ZMod p) := fun N => C (cN N.1) * GPhi (kap (monomial N.1 1))
  have hf : ∀ (g : Fin p) (N : U), f (g +ᵥ N) = f N := by
    intro g N
    change C (cN (Finsupp.mapDomain (rotY g) N.1)) * GPhi (kap (monomial (Finsupp.mapDomain (rotY g) N.1) 1)) = _
    rw [hcN]
    simp only
    rw [gN_rot, prod_factorial_rot, ← rename_monomial, hκ, GPhi_rename_GrotV]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := 1) (by simp)
  have hp0 : ((p : ℕ) : MvPolynomial (GT p κ ι) (ZMod p)) = 0 := by
    rw [← map_natCast (C : ZMod p →+* MvPolynomial (GT p κ ι) (ZMod p)), ZMod.natCast_self, map_zero]
  rw [hp0, zero_mul, sub_eq_zero] at hy
  have h1 : ∑ N ∈ redExps p, C (cN N) * GPhi (kap (monomial N 1)) = ∑ N : U, f N :=
    (Finset.sum_coe_sort U (fun N => C (cN N) * GPhi (kap (monomial N 1)))).symm
  rw [hL, h1, hy]
  -- the fixed points are the circulants
  have hinvQ : ∀ d, GInvR (kap (Qd d)) := fun d g => by rw [← hκ, rename_Qd]
  have hcirc_mem : ∀ v ∈ Fintype.piFinset (fun _ : Fin p => range p), expOf (circ v) ∈ U := by
    intro v hv
    exact mem_redExps.2 fun w => by
      simp only [AlonTarsiConstants.expOf_apply, circ]
      exact mem_range.1 (Fintype.mem_piFinset.1 hv _)
  have hfixval : ∀ v ∈ Fintype.piFinset (fun _ : Fin p => range p),
      C (cN (expOf (circ v))) * GPhi (kap (monomial (expOf (circ v)) 1)) =
        C (hcoef p s v * (∏ d, ((v d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ v d := by
    intro v _
    rw [hcN]
    simp only
    rw [prod_factorial_circ, monomial_circ, map_prod]
    simp only [map_pow]
    rw [GPhi_prod_pow _ hinvQ]
    simp only [hψ]
    rfl
  have h0mem : (0 : Fin p × Fin p →₀ ℕ) ∈ U := mem_redExps.2 fun w => by
    show (0 : Fin p × Fin p →₀ ℕ) w < p
    simp [hp.out.pos]
  have hfix : ∑ N ∈ univ.filter (fun N : U => ∀ g : Fin p, g +ᵥ N = N), f N =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin p => range p),
        C (hcoef p s v * (∏ d, ((v d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ v d := by
    refine Finset.sum_nbij' (fun N => fun d => N.1 (0, d))
      (fun v => if h : expOf (circ v) ∈ U then ⟨_, h⟩ else ⟨0, h0mem⟩) ?_ ?_ ?_ ?_ ?_
    · intro N _
      exact Fintype.mem_piFinset.2 fun d => mem_range.2 (mem_redExps.1 N.2 _)
    · intro v hv
      rw [mem_filter, dif_pos (hcirc_mem v hv)]
      refine ⟨mem_univ _, fun g => Subtype.ext ?_⟩
      change Finsupp.mapDomain (rotY g) (expOf (circ v)) = expOf (circ v)
      ext w
      simp only [mapDomain_rotY_apply, AlonTarsiConstants.expOf_apply, circ]
      congr 1; abel
    · intro N hN
      have hfx : ∀ g : Fin p, Finsupp.mapDomain (rotY g) N.1 = N.1 := fun g =>
        congrArg Subtype.val ((mem_filter.1 hN).2 g)
      have hN' := fixed_eq_circ hfx
      rw [dif_pos (by rw [← hN']; exact N.2)]
      exact Subtype.ext hN'.symm
    · intro v hv
      simp only [dif_pos (hcirc_mem v hv)]
      funext d
      simp [AlonTarsiConstants.expOf_apply, circ]
    · intro N hN
      have hfx : ∀ g : Fin p, Finsupp.mapDomain (rotY g) N.1 = N.1 := fun g =>
        congrArg Subtype.val ((mem_filter.1 hN).2 g)
      have hN' := fixed_eq_circ hfx
      change C (cN N.1) * GPhi (kap (monomial N.1 1)) = _
      rw [← hfixval _ (Fintype.mem_piFinset.2 fun d => mem_range.2 (mem_redExps.1 N.2 _)), ← hN']
  rw [hfix]
  -- the right side
  rw [H, map_sum]
  have hR : ∀ m ∈ profiles p s, aeval ψ (C (hcoef p s m) * divMonomial m) =
      C (hcoef p s m * (∏ d, ((m d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ m d := by
    intro m _
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, divMonomial, aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp), map_mul]
    simp only [toExp_apply]
    ring
  rw [sum_congr rfl hR, profiles, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · rw [hcoef_eq_zero hv, zero_mul, map_zero, zero_mul]

end GKappa

end AlonTarsiFourP
