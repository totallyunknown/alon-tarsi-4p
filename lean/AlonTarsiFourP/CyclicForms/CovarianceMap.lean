/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceReduced
import AlonTarsiFourP.CyclicForms.CovarianceInfinitesimal

/-!
# Lemma 3.1, second step: the map `Φ`

Apply the map `Φ` (`GPhi`, one block, inert seed `l`) to `claim31`. It is multiplicative on rotation invariant
polynomials, `Φ(σ(𝒢_s)) = H_s(y · l^[p])` with `(y · l^[p])_d = ∑_e y_e l_(d-e)^p` (`GPhi_kappa_Gform` and
`GPhi_prod_linear`), `Φ(𝒢_s(Y)) = H_s(y)`, and `Φ(det C(l)^s) = (∑_j l_j)^(ps)` by (3.1). So
`H_s(y · l^[p]) = (∑_j l_j)^(ps) H_s(y)` on the monomials whose `y`-part has exponents `< p` (`coeff_cov_phi`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The target variables `y_((), e)` and the seed `l`. -/
abbrev T31 (p : ℕ) := GT p Unit (Fin p)

variable (p) in
/-- `σ` over `𝔽_p`. -/
noncomputable def kap31 : MvPolynomial (Fin p × Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (V31 p) (ZMod p) :=
  aeval fun w => ∑ j : Fin p, X (yv (w.1, j)) * X (Sum.inr (w.2 - j))

lemma substP_sigma31 (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    substP (sigma31 p).toRingHom F = kap31 p F := by
  have : substP (sigma31 p).toRingHom = (kap31 p).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun w => ?_)
    · simp [substP, kap31]
    · simp [substP, kap31, sigma31_X]
  rw [this]; rfl

lemma kap31_rotY (g : Fin p) (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    kap31 p (rename (rotY g) F) = rename (GrotV g) (kap31 p F) := by
  have : (kap31 p).comp (rename (rotY g)) = (rename (GrotV g)).comp (kap31 p) := by
    refine MvPolynomial.algHom_ext fun w => ?_
    simp only [AlgHom.comp_apply, rename_X, kap31, aeval_X, map_sum, map_mul]
    refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun j => ?_
    simp only [Equiv.subRight_apply, rotY, yv, GrotV, sub_add_cancel]
    congr 2
    abel_nf
  exact congrArg (fun f => f F) this

lemma sum_unit_fin {M : Type*} [AddCommMonoid M] (f : Unit × Fin p → M) : ∑ x, f x = ∑ e : Fin p, f ((), e) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique]

/-- `ψ_d = ∑_e y_e l_(d-e)^p`. -/
noncomputable def psi31 (d : Fin p) : MvPolynomial (T31 p) (ZMod p) :=
  ∑ x : Unit × Fin p, X (Sum.inl x) * rename Sum.inr ((X (d - x.2) : MvPolynomial (Fin p) (ZMod p)) ^ p)

lemma GPhi_kap31_Qd (d : Fin p) : GPhi (kap31 p (Qd d)) = psi31 d := by
  have h : kap31 p (Qd d) = ∏ a : Fin p, ∑ x : Unit × Fin p,
      (X (Sum.inl (a, (x.1, a + x.2))) : MvPolynomial (V31 p) (ZMod p)) *
        rename Sum.inr ((X (d - x.2) : MvPolynomial (Fin p) (ZMod p))) := by
    rw [Qd, map_prod]
    refine prod_congr rfl fun a _ => ?_
    simp only [kap31, aeval_X, rename_X]
    rw [sum_unit_fin]
    refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun e => ?_).symm
    simp only [Equiv.coe_addLeft, yv]
    congr 2
    abel_nf
  rw [h, GPhi_prod_linear]
  rfl

/-- `Φ(σ(𝒢_s)) = H_s(ψ)`. -/
lemma GPhi_kap31_Gform (s : ℕ) : GPhi (kap31 p (Gform p s)) = aeval psi31 (H p s) :=
  GPhi_kappa_Gform (kap31 p) kap31_rotY s psi31 GPhi_kap31_Qd

lemma rename_yv_rotY (g : Fin p) (F : MvPolynomial (Fin p × Fin p) (ZMod p)) :
    rename yv (rename (rotY g) F) = rename (GrotV g) (rename yv F) := by
  rw [rename_rename, rename_rename]; rfl

lemma GPhi_rename_yv_Qd (d : Fin p) :
    GPhi (rename yv (Qd d)) = (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p)) := by
  classical
  have h : rename yv (Qd d) = ∏ a : Fin p, ∑ x : Unit × Fin p,
      (X (Sum.inl (a, (x.1, a + x.2))) : MvPolynomial (V31 p) (ZMod p)) *
        rename Sum.inr (if x.2 = d then (1 : MvPolynomial (Fin p) (ZMod p)) else 0) := by
    rw [Qd, map_prod]
    refine prod_congr rfl fun a _ => ?_
    rw [rename_X, sum_unit_fin]
    simp only [apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    simp [yv]
  rw [h, GPhi_prod_linear, sum_unit_fin]
  simp only [apply_ite, ite_pow, one_pow, zero_pow hp.out.ne_zero, map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp

lemma GPhi_rename_yv_Gform (s : ℕ) :
    GPhi (rename yv (Gform p s)) = aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p)))
      (H p s) :=
  GPhi_kappa_Gform (rename yv) rename_yv_rotY s _ GPhi_rename_yv_Qd

lemma coeff_rename_inr_of {α : Type*} (Q : MvPolynomial (Fin p) (ZMod p)) {N : α ⊕ Fin p →₀ ℕ}
    {a : α} (ha : N (Sum.inl a) ≠ 0) : (rename Sum.inr Q : MvPolynomial (α ⊕ Fin p) (ZMod p)).coeff N = 0 := by
  refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ ha
  rw [← hu, mapDomain_inr_apply_inl]

lemma GPhi_rename_inr (Q : MvPolynomial (Fin p) (ZMod p)) :
    GPhi (rename Sum.inr Q : MvPolynomial (V31 p) (ZMod p)) = rename Sum.inr Q := by
  classical
  ext μ
  rw [coeff_GPhi]
  by_cases h : ∀ x, μ (Sum.inl x) = 0
  · have h1 : μ = Finsupp.mapDomain Sum.inr (partR μ) := by
      conv_lhs => rw [decomp_sum μ]
      rw [show partL μ = 0 from Finsupp.ext fun x => h x, Finsupp.mapDomain_zero, zero_add]
    have h2 : Gunpsi μ = Finsupp.mapDomain Sum.inr (partR μ) := by
      ext v
      rcases v with ⟨a, u, i⟩ | b
      · rw [mapDomain_inr_apply_inl]; simp [Gunpsi, h]
      · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]; simp [Gunpsi]
    rw [h2, coeff_rename_mapDomain _ Sum.inr_injective]
    conv_rhs => rw [h1]
    rw [coeff_rename_mapDomain _ Sum.inr_injective]
  · push Not at h
    obtain ⟨⟨u, e⟩, hx⟩ := h
    rw [coeff_rename_inr_of Q hx, coeff_rename_inr_of Q (a := (0, (u, e))) (by simpa [Gunpsi] using hx)]

lemma GInvR_rename_yv_Gform (s : ℕ) : GInvR (rename yv (Gform p s) : MvPolynomial (V31 p) (ZMod p)) := fun g => by
  rw [← rename_yv_rotY, Gform_rot]

lemma GInvR_rename_inr (Q : MvPolynomial (Fin p) (ZMod p)) : GInvR (rename Sum.inr Q : MvPolynomial (V31 p) (ZMod p)) :=
  fun g => by rw [rename_rename]; rfl

lemma GPhi_sub (F G : MvPolynomial (V31 p) (ZMod p)) : GPhi (F - G) = GPhi F - GPhi G := by
  ext μ; rw [MvPolynomial.coeff_sub, coeff_GPhi, coeff_GPhi, coeff_GPhi, MvPolynomial.coeff_sub]

lemma map_detCl : MvPolynomial.map (Int.castRingHom (ZMod p)) (detCl p) =
    (∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ p := by
  rw [detCl, RingHom.map_det]
  have h := circDet p hp.out (MvPolynomial (Fin p) (ZMod p)) (fun j => X j)
  rw [← h]
  congr 1
  ext j k
  simp

/-- **`H_s(y · l^[p]) = (∑_j l_j)^(ps) H_s(y)`** on the monomials whose `y`-part has exponents `< p`, for `s ≤ bp`. -/
theorem coeff_cov_phi {s : ℕ} (hs : s ≤ (p - 1) * p) (μ : T31 p →₀ ℕ) (hμ : ∀ e, μ (Sum.inl ((), e)) < p) :
    (aeval psi31 (H p s)).coeff μ =
      (aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p))) (H p s) *
        rename Sum.inr (((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ p) ^ s)).coeff μ := by
  set Q := MvPolynomial.map (Int.castRingHom (ZMod p)) (detCl p) ^ s with hQ
  have hD : GPhi (substP (sigma31 p).toRingHom (Gform p s) - rename yv (Gform p s) * rename Sum.inr Q) =
      aeval psi31 (H p s) - aeval (fun d : Fin p => (X (Sum.inl ((), d)) : MvPolynomial (T31 p) (ZMod p))) (H p s) *
        rename Sum.inr (((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ p) ^ s) := by
    rw [GPhi_sub, substP_sigma31, GPhi_kap31_Gform,
      GPhi_mul (GInvR_rename_yv_Gform s).invC (GInvR_rename_inr Q).invC, GPhi_rename_yv_Gform, GPhi_rename_inr, hQ,
      map_detCl]
  have h0 := congrArg (fun F => F.coeff μ) hD
  simp only [coeff_GPhi, MvPolynomial.coeff_sub] at h0
  rw [claim31 hs _ (fun w => by simpa [Gunpsi, yv] using hμ (w.2 - w.1)), sub_self] at h0
  exact sub_eq_zero.1 h0.symm

end AlonTarsiFourP
