/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceKappa

/-!
# Infinitesimal covariance of the cyclic form (Lemma 3.1 to first order)

**`seedLowering`**: for `s ≤ bp` and `c ≠ 0`, the derivation `∂_c x_d = x_(d-c)` of the seed ring satisfies
`∂_c H_s = s H_s` in the truncated ring. This is the coefficient of `t^p` in the covariance
`H_s(y + t^p shift_c(y)) = (1 + t^p)^s H_s(y)` (Lemma 3.1 with `u = δ_0 + t^p δ_c`), obtained from `claimA` by
applying `Φ` (`PhiM_sigma_Gform`, `PhiM_rename_Gform`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Phi2

/-- `y_d + t^p y_(d-c)`. -/
noncomputable def tauV (c d : Fin p) : MvPolynomial (Fin p ⊕ Unit) (ZMod p) :=
  X (Sum.inl d) + X (Sum.inr ()) ^ p * X (Sum.inl (d - c))

lemma PhiM_sigma_Gform {c : Fin p} (hc : c ≠ 0) (s : ℕ) :
    PhiM (sigmaV (ZMod p) c (Gform p s)) = aeval (tauV c) (H p s) :=
  PhiM_kappa_Gform (sigmaV (ZMod p) c) (sigma_rename_rotY c) s _ fun d => by
    rw [Qd, map_prod, PhiM_sigma_diag hc]; rfl

lemma PhiM_monomial_unpsi (α : Fin p ⊕ Unit →₀ ℕ) (a : ZMod p) :
    PhiM (monomial (unpsi α) a) = monomial α a := by
  classical
  ext μ
  rw [coeff_PhiM, coeff_monomial, coeff_monomial]
  exact if_congr ⟨fun h => unpsi_injective h, fun h => h ▸ rfl⟩ rfl rfl

lemma rename_inl_Qd (d : Fin p) :
    rename Sum.inl (Qd d) = monomial (unpsi (Finsupp.single (Sum.inl d) 1)) (1 : ZMod p) := by
  rw [← eDiag_univ 0 d, Qd, map_prod]
  simp only [rename_X]
  have hm : ∀ v : Vt p, (X v : MvPolynomial (Vt p) (ZMod p)) = monomial (Finsupp.single v 1) 1 := fun v => rfl
  simp only [hm]
  rw [← monomial_sum_one, eDiag, compl_univ, sum_empty, add_zero]

lemma rename_inl_rotY (g : Fin p) (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    rename Sum.inl (rename (rotY g) F) = rename (rotV g) (rename Sum.inl F) := by
  rw [rename_rename, rename_rename]; rfl

lemma PhiM_rename_Gform (s : ℕ) : PhiM (rename Sum.inl (Gform p s)) = rename Sum.inl (H p s) := by
  rw [PhiM_kappa_Gform (rename Sum.inl) rename_inl_rotY s (fun d => X (Sum.inl d)) fun d => by
    rw [rename_inl_Qd, PhiM_monomial_unpsi]; rfl]
  have : (aeval fun d : Fin p => (X (Sum.inl d) : MvPolynomial (Fin p ⊕ Unit) (ZMod p))) = rename Sum.inl :=
    MvPolynomial.algHom_ext fun d => by simp
  rw [this]

lemma Gform_rot (s : ℕ) (g : Fin p) : rename (rotY g) (Gform p s) = Gform p s := by
  classical
  rw [Gform, map_sum]
  simp only [map_mul, rename_C, rename_monomial]
  refine Finset.sum_nbij' (fun N => Finsupp.mapDomain (rotY g) N) (fun N => Finsupp.mapDomain (rotY (-g)) N)
    (fun N hN => mapDomain_rotY_mem hN) (fun N hN => mapDomain_rotY_mem hN) ?_ ?_ ?_
  · intro N _
    rw [← Finsupp.mapDomain_comp, ← rotY_add, neg_add_cancel, rotY_zero, Finsupp.mapDomain_id]
  · intro N _
    rw [← Finsupp.mapDomain_comp, ← rotY_add, add_neg_cancel, rotY_zero, Finsupp.mapDomain_id]
  · intro N _
    rw [gN_rot, prod_factorial_rot]

lemma invR_rename_inl_Gform (s : ℕ) : InvR (rename Sum.inl (Gform p s)) := fun g => by
  rw [← rename_inl_rotY, Gform_rot]

lemma invR_rename_inr (Q : MvPolynomial Unit (ZMod p)) : InvR (rename Sum.inr Q) := fun g => by
  rw [rename_rename]; rfl

lemma unpsi_mapDomain_inr (b : Unit →₀ ℕ) :
    unpsi (Finsupp.mapDomain Sum.inr b : Fin p ⊕ Unit →₀ ℕ) = Finsupp.mapDomain Sum.inr b := by
  ext v
  rcases v with w | u
  · simp [unpsi, mapDomain_inr_apply_inl]
  · simp [unpsi, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

lemma PhiM_rename_inr (Q : MvPolynomial Unit (ZMod p)) : PhiM (rename Sum.inr Q) = rename Sum.inr Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, PhiM_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [rename_monomial, rename_monomial, ← unpsi_mapDomain_inr, PhiM_monomial_unpsi]

lemma PhiM_sub (F G : MvPolynomial (Vt p) (ZMod p)) : PhiM (F - G) = PhiM F - PhiM G := by
  ext μ; rw [MvPolynomial.coeff_sub, coeff_PhiM, coeff_PhiM, coeff_PhiM, MvPolynomial.coeff_sub]

end Phi2

/-! ## The difference vanishes on reduced monomials -/

section Diff

/-- `((1 + t)^p)^s`. -/
noncomputable def Q1 (p s : ℕ) : MvPolynomial Unit (ZMod p) := ((1 + X ()) ^ p) ^ s

lemma NX_decomp (N : Vt p →₀ ℕ) :
    N = NX (Finsupp.equivFunOnFinite.symm fun w => N (Sum.inl w)) (N (Sum.inr ())) := by
  ext v
  rcases v with w | u
  · simp [NX, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_apply_inl]
  · simp [NX, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, mapDomain_inl_apply_inr]

lemma coeff_D_eq_zero {s : ℕ} (hs : s ≤ (p - 1) * p) (c : Fin p) (N : Vt p →₀ ℕ)
    (hN : ∀ w, N (Sum.inl w) < p) :
    (sigmaV (ZMod p) c (Gform p s) - rename Sum.inl (Gform p s) * rename Sum.inr (Q1 p s)).coeff N = 0 := by
  rw [NX_decomp N, MvPolynomial.coeff_sub]
  set E : Fin p × Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm fun w => N (Sum.inl w)
  have hE : E ∈ redExps p := mem_redExps.2 fun w => hN w
  rw [claimA hs c hE, NX, coeff_rename_inl_mul_inr, Q1]
  ring

/-- `Φ` of the difference vanishes on the monomials with reduced `y`-part. -/
lemma coeff_W_eq_zero {s : ℕ} (hs : s ≤ (p - 1) * p) {c : Fin p} (hc : c ≠ 0) (μ : Fin p ⊕ Unit →₀ ℕ)
    (hμ : ∀ d, μ (Sum.inl d) < p) :
    (aeval (tauV c) (H p s) - rename Sum.inl (H p s) * rename Sum.inr (Q1 p s)).coeff μ = 0 := by
  rw [← PhiM_sigma_Gform hc, ← PhiM_rename_Gform, ← PhiM_rename_inr,
    ← PhiM_mul (invR_rename_inl_Gform s).invC (invR_rename_inr _).invC, ← PhiM_sub, coeff_PhiM]
  refine coeff_D_eq_zero hs c _ fun w => ?_
  simp only [unpsi, Finsupp.coe_equivFunOnFinite_symm]
  exact hμ _

end Diff

/-! ## The coefficient of `t^p` -/

section FirstOrder

/-- The seed derivation `∂_c x_d = x_(d-c)`. -/
noncomputable def dC (c : Fin p) : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)) :=
  mkDerivation (ZMod p) fun d => X (d - c)

/-- `T = t^p`. -/
noncomputable def Tp : MvPolynomial (Fin p ⊕ Unit) (ZMod p) := X (Sum.inr ()) ^ p

/-- The ideal `(t^(2p))`. -/
noncomputable def Jt : Ideal (MvPolynomial (Fin p ⊕ Unit) (ZMod p)) := Ideal.span {(Tp (p := p)) ^ 2}

lemma tau_first_order (c : Fin p) (F : MvPolynomial (Fin p) (ZMod p)) :
    aeval (tauV c) F - (rename Sum.inl F + Tp * rename Sum.inl (dC c F)) ∈ Jt (p := p) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add F G hF hG =>
    have := Ideal.add_mem _ hF hG
    rw [map_add, map_add, map_add, map_add]
    convert this using 1; ring
  | mul_X F d hF =>
    obtain ⟨j, hj⟩ : ∃ j, aeval (tauV c) F = rename Sum.inl F + Tp * rename Sum.inl (dC c F) + j ∧ j ∈ Jt (p := p) :=
      ⟨_, by ring, hF⟩
    have hT2 : (Tp (p := p)) ^ 2 ∈ Jt (p := p) := Ideal.subset_span rfl
    rw [map_mul, hj.1, aeval_X, tauV, map_mul, rename_X, Derivation.leibniz, dC, mkDerivation_X, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, rename_X, rename_X]
    have : (rename Sum.inl F + Tp * rename Sum.inl ((mkDerivation (ZMod p) fun d => X (d - c)) F) + j) *
        (X (Sum.inl d) + X (Sum.inr ()) ^ p * X (Sum.inl (d - c))) -
        (rename Sum.inl F * X (Sum.inl d) + Tp * (rename Sum.inl F * X (Sum.inl (d - c)) +
          X (Sum.inl d) * rename Sum.inl ((mkDerivation (ZMod p) fun d => X (d - c)) F))) =
        Tp ^ 2 * (rename Sum.inl ((mkDerivation (ZMod p) fun d => X (d - c)) F) * X (Sum.inl (d - c))) +
          j * (X (Sum.inl d) + X (Sum.inr ()) ^ p * X (Sum.inl (d - c))) := by
      rw [Tp]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hT2) (Ideal.mul_mem_right _ _ hj.2)

lemma one_add_pow_first_order (s : ℕ) :
    (1 + Tp (p := p)) ^ s - (1 + (s : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp) ∈ Jt (p := p) := by
  have hT2 : (Tp (p := p)) ^ 2 ∈ Jt (p := p) := Ideal.subset_span rfl
  induction s with
  | zero => simp
  | succ s ih =>
    have : (1 + Tp (p := p)) ^ (s + 1) - (1 + ((s + 1 : ℕ) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp) =
        ((1 + Tp) ^ s - (1 + (s : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp)) * (1 + Tp) +
          (s : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp ^ 2 := by push_cast; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hT2)

lemma rename_inr_Q1 (s : ℕ) : rename Sum.inr (Q1 p s) = (1 + Tp (p := p)) ^ s := by
  rw [Q1, map_pow, map_pow, map_add, map_one, rename_X, add_pow_char, one_pow, Tp]

/-- Every element of `(t^(2p))` has `t`-degree at least `2p` in each monomial. -/
lemma coeff_Jt_eq_zero {F : MvPolynomial (Fin p ⊕ Unit) (ZMod p)} (hF : F ∈ Jt (p := p))
    {μ : Fin p ⊕ Unit →₀ ℕ} (hμ : μ (Sum.inr ()) < 2 * p) : F.coeff μ = 0 := by
  classical
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.1 hF
  rw [Tp, ← pow_mul, X_pow_eq_monomial, coeff_monomial_mul']
  rw [if_neg]
  intro h
  have := h (Sum.inr ())
  simp only [Finsupp.single_eq_same] at this
  omega

lemma coeff_Tp_mul_rename (G : MvPolynomial (Fin p) (ZMod p)) (ν : Fin p →₀ ℕ) :
    (Tp * rename Sum.inl G).coeff (Finsupp.mapDomain Sum.inl ν + Finsupp.mapDomain Sum.inr (Finsupp.single () p)) =
      G.coeff ν := by
  rw [mul_comm, Tp, show (X (Sum.inr ()) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) ^ p =
    rename Sum.inr (X () ^ p) by rw [map_pow, rename_X], coeff_rename_inl_mul_inr, X_pow_eq_monomial,
    coeff_monomial, if_pos rfl, mul_one]

lemma coeff_rename_inl_mapDomain_t (G : MvPolynomial (Fin p) (ZMod p)) (ν : Fin p →₀ ℕ) :
    (rename Sum.inl G).coeff (Finsupp.mapDomain Sum.inl ν + Finsupp.mapDomain Sum.inr (Finsupp.single () p)) = 0 := by
  rw [show rename Sum.inl G = rename Sum.inl G * rename Sum.inr (1 : MvPolynomial Unit (ZMod p)) by simp,
    coeff_rename_inl_mul_inr, MvPolynomial.coeff_one, if_neg, mul_zero]
  intro h
  have := congrArg (fun f : Unit →₀ ℕ => f ()) h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
  exact hp.out.ne_zero this.symm

/-- **Lemma 3.1, first order**: `∂_c H_s = s H_s` in the truncated seed ring, for `s ≤ bp` and `c ≠ 0`. -/
theorem seedLowering {s : ℕ} (hs : s ≤ (p - 1) * p) {c : Fin p} (hc : c ≠ 0) :
    trunc p (dC c (H p s) - C (s : ZMod p) * H p s) = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_trunc]
  change _ = (0 : ZMod p)
  split_ifs with hν
  · set μ := Finsupp.mapDomain Sum.inl ν + Finsupp.mapDomain Sum.inr (Finsupp.single () p) with hμ
    have hμp : ∀ d, μ (Sum.inl d) < p := fun d => by
      simp [hμ, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_apply_inl, hν d]
    have hμt : μ (Sum.inr ()) < 2 * p := by
      simp [hμ, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, mapDomain_inl_apply_inr]
      have := hp.out.pos; omega
    set R := rename Sum.inl (H p s) with hR
    have hW := coeff_W_eq_zero hs hc μ hμp
    rw [rename_inr_Q1, MvPolynomial.coeff_sub] at hW
    have h1 := coeff_Jt_eq_zero (tau_first_order c (H p s)) hμt
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, ← hR, hμ, coeff_rename_inl_mapDomain_t,
      coeff_Tp_mul_rename, ← hμ] at h1
    have h2 := coeff_Jt_eq_zero (Ideal.mul_mem_left _ R (one_add_pow_first_order (p := p) s)) hμt
    rw [mul_sub, mul_add, mul_one, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, hμ,
      coeff_rename_inl_mapDomain_t, ← hμ] at h2
    have h3 : (R * ((s : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp)).coeff μ = (s : ZMod p) * (H p s).coeff ν := by
      rw [show R * ((s : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) * Tp) = C (s : ZMod p) * (Tp * R) by
        rw [← map_natCast C]; ring, MvPolynomial.coeff_C_mul, hR, hμ, coeff_Tp_mul_rename]
    rw [h3] at h2
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
    linear_combination hW - h1 + h2
  · rfl

end FirstOrder

end AlonTarsiFourP
