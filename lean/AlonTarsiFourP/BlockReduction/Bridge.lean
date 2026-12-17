/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.MomentSeries

/-!
# From binary arrays to the phase functional

For normalised seeds `a_e` and phases `r`, the array `A(a, r)` has the seeds `a_e + r_e` (`r_e = 0` on `𝖳`). Its
moment series are `|a_e| E(r_e u) B̂_(a_e)(u)` modulo `u^p` (`coeff_entry`), so the moments of `det_𝖠(λ_e A_e)` are the
coefficients of `det(λ_e |a_e| E(r_e u) B̂_e(u))`, and
`eval_A(projP (G(Y(σZ)))) = (∏_e |a_e|) ℱ-term` (`bridge`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {d' p : ℕ} [hp : Fact p.Prime]

/-- The binary moment `X_j(a) = ∑_(t ∈ a) t^j`. -/
noncomputable def xMom (a : Finset (Fin p)) (j : ℕ) : ZMod p := ∑ t ∈ a, (((t : ℕ) : ZMod p)) ^ j

/-- The normalised moment series `B̂_a(u)` over `𝔽_p`. -/
noncomputable def nmPoly (a : Finset (Fin p)) : Polynomial (ZMod p) :=
  1 + ∑ j : Fin p, if (j : ℕ) = 0 then 0 else
    Polynomial.C (((j : ℕ)! : ZMod p)⁻¹ * normMoment p a (j : ℕ)) * Polynomial.X ^ (j : ℕ)

lemma coeff_nmPoly {a : Finset (Fin p)} (ha : (a.card : ZMod p) ≠ 0) {j : ℕ} (hj : j < p) :
    (a.card : ZMod p) * (nmPoly a).coeff j = ((j ! : ℕ) : ZMod p)⁻¹ * xMom a j := by
  classical
  rw [nmPoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp only
    by_cases h0 : j = 0
    · subst h0
      simp [xMom]
    · rw [if_neg h0, if_neg h0, Polynomial.coeff_C_mul_X_pow, if_pos rfl, zero_add, normMoment]
      rw [xMom]
      field_simp
  · intro b _ hb
    split_ifs
    · rfl
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h; exact hb (Fin.ext h.symm)
  · simp

lemma coeff_expSeries_mul (ρ : ZMod p) (f : Polynomial (ZMod p)) {i : ℕ} (hi : i < p) :
    (expSeries p ρ * f).coeff i = ∑ j ∈ range (i + 1), (((i - j) ! : ℕ) : ZMod p)⁻¹ * ρ ^ (i - j) * f.coeff j := by
  classical
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (expSeries p ρ).coeff a * f.coeff b)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < i + 1 := Finset.mem_range.mp hj
  rw [show i + 1 - 1 - j = i - j by omega, show i - (i - j) = j by omega]
  congr 1
  rw [expSeries, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i - j, by omega⟩]
  · simp only
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Algebra.algebraMap_self, RingHom.id_apply]
  · intro b _ hb
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h; exact hb (Fin.ext h.symm)
  · simp

theorem key_trans {a : Finset (Fin p)} (ha : (a.card : ZMod p) ≠ 0) (c : Fin p) {i : ℕ} (hi : i < p) :
    (a.card : ZMod p) * (expSeries p (((c : ℕ) : ZMod p)) * nmPoly a).coeff i =
      ∑ s ∈ translate a c, (((s : ℕ) : ZMod p)) ^ i * ((i ! : ℕ) : ZMod p)⁻¹ := by
  classical
  rw [coeff_expSeries_mul _ _ hi, Finset.mul_sum]
  have h1 : ∀ j ∈ range (i + 1), (a.card : ZMod p) * ((((i - j) ! : ℕ) : ZMod p)⁻¹ * ((c : ℕ) : ZMod p) ^ (i - j) *
      (nmPoly a).coeff j) = ∑ t ∈ a, ((t : ℕ) : ZMod p) ^ j * ((c : ℕ) : ZMod p) ^ (i - j) *
        (((j ! : ℕ) : ZMod p)⁻¹ * (((i - j) ! : ℕ) : ZMod p)⁻¹) := by
    intro j hj
    have hjp : j < p := by have := Finset.mem_range.mp hj; omega
    rw [show (a.card : ZMod p) * ((((i - j) ! : ℕ) : ZMod p)⁻¹ * ((c : ℕ) : ZMod p) ^ (i - j) * (nmPoly a).coeff j) =
      (((i - j) ! : ℕ) : ZMod p)⁻¹ * ((c : ℕ) : ZMod p) ^ (i - j) * ((a.card : ZMod p) * (nmPoly a).coeff j) by ring,
      coeff_nmPoly ha hjp, xMom, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hmap : translate a c = a.image (· + c) := rfl
  rw [hmap, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cast_fin_add, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← choose_div hi hj']
  push_cast; ring

lemma finEquiv_eq_cast (x : Fin p) : ZMod.finEquiv p x = ((x : ℕ) : ZMod p) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
  rfl

lemma cast_finEquiv_symm (ρ : ZMod p) : ((((ZMod.finEquiv p).symm ρ : Fin p) : ℕ) : ZMod p) = ρ := by
  rw [← finEquiv_eq_cast, RingEquiv.apply_symm_apply]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

local notation "Lam" => MvPolynomial MPos (ZMod p)

/-- The phase at a position: `r_e` on `𝖴`, `0` on `𝖳`. -/
def rv (r : Fin d' × Fin d' → ZMod p) (e : MPos) : ZMod p :=
  if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then r (uIdx e h) else 0

/-- The array `A(a, r)` with the seeds `a_e + r_e`. -/
noncomputable def arrAR (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (e : MPos) : Finset (Fin p) :=
  translate (a e) ((ZMod.finEquiv p).symm (rv r e))

/-- The normalised moments of the seeds `a`. -/
noncomputable def nmv (a : MPos → Finset (Fin p)) (x : Fin (d' + 1) × Fin (d' + 1) × Fin p) : ZMod p :=
  normMoment p (a (x.1, x.2.1)) (x.2.2 : ℕ)

/-- The evaluation of the phases at `r` and of the moments at the normalised seeds `a`. -/
noncomputable def epsAR (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) :
    CRing p d' →ₐ[ZMod p] ZMod p :=
  (aeval (nmv a)).comp (evalPhases p d' r)

lemma epsAR_phaseVar (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (e : MPos) :
    epsAR a r (phaseVar p d' e) = rv r e := by
  by_cases h : e.1 ≠ 0 ∧ e.2 ≠ 0
  · rw [phaseVar_of_mem h, rv, dif_pos h]
    simp [epsAR, evalPhases]
  · rw [phaseVar_of_not_mem h, rv, dif_neg h, map_zero]

lemma map_epsAR_expSeries (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (c : CRing p d') :
    (expSeries p c).map (epsAR a r : CRing p d' →+* ZMod p) = expSeries p (epsAR a r c) := by
  simp only [expSeries, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

lemma map_epsAR_normSeries (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (e : MPos) :
    (normSeries p d' e).map (epsAR a r : CRing p d' →+* ZMod p) = nmPoly (a e) := by
  simp only [normSeries, nmPoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, map_mul]
    congr 2
    · simp [epsAR]
    · simp [epsAR, evalPhases, nmv]

/-- The evaluation `ε` followed by the scaling `λ_e ↦ |a_e| λ_e`. -/
noncomputable def phiAR (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) : YRing p d' →+* Lam :=
  (aeval (fun e => C (((a e).card : ℕ) : ZMod p) * X e) : Lam →ₐ[ZMod p] Lam).toRingHom.comp
    (MvPolynomial.map (epsAR a r : CRing p d' →+* ZMod p))

lemma phiAR_X (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (e : MPos) :
    phiAR a r (X e) = C (((a e).card : ℕ) : ZMod p) * X e := by
  simp [phiAR]

lemma phiAR_C (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (c : CRing p d') :
    phiAR a r (C c) = C (epsAR a r c) := by
  simp [phiAR]

lemma entry_coeff (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p) (e : MPos)
    (ha : (((a e).card : ℕ) : ZMod p) ≠ 0) {i : ℕ} (hi : i < p) :
    ((entrySeries p d' e).map (phiAR a r)).coeff i =
      momC i (circOf fun s => if s ∈ arrAR a r e then (X e : Lam) else 0) := by
  classical
  rw [Polynomial.coeff_map, entrySeries, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_mul, phiAR_X, phiAR_C]
  have h1 : epsAR a r ((expSeries p (phaseVar p d' e) * normSeries p d' e).coeff i) =
      (expSeries p (rv r e) * nmPoly (a e)).coeff i := by
    rw [show (epsAR a r) ((expSeries p (phaseVar p d' e) * normSeries p d' e).coeff i) =
      ((expSeries p (phaseVar p d' e) * normSeries p d' e).map (epsAR a r : CRing p d' →+* ZMod p)).coeff i from
        (Polynomial.coeff_map _ _).symm]
    rw [Polynomial.map_mul, map_epsAR_expSeries, map_epsAR_normSeries, epsAR_phaseVar]
  rw [h1]
  have h2 := key_trans ha ((ZMod.finEquiv p).symm (rv r e)) hi
  rw [cast_finEquiv_symm] at h2
  rw [momC]
  simp only [circOf_apply, sub_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [cmom, algebraMap_eq]
  rw [← Finset.sum_mul, ← map_sum, arrAR, ← h2, map_mul]
  ring

lemma map_det_polyD {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) : (M.det).map f = (M.map (Polynomial.map f)).det := by
  have := RingHom.map_det (Polynomial.mapRingHom f) M
  simpa using this

/-- The circulant matrix of the scaled binary array. -/
noncomputable def matN (A : MPos → Finset (Fin p)) : Matrix (Fin (d' + 1)) (Fin (d' + 1)) (CircA p Lam) :=
  (Zq d' p).map (circMap (psiA A : SeedQ d' p →ₐ[ZMod p] Lam).toRingHom)

lemma matN_apply (A : MPos → Finset (Fin p)) (r j : Fin (d' + 1)) :
    matN A r j = circOf fun s => if s ∈ A (r, j) then (X (r, j) : Lam) else 0 := by
  refine Subtype.ext (Matrix.ext fun a c => ?_)
  simp only [matN, Matrix.map_apply, circMap_apply, Zq, circOf_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    psiA_X]

lemma det_coeff (a : MPos → Finset (Fin p)) (r : Fin d' × Fin d' → ZMod p)
    (ha : ∀ e, (((a e).card : ℕ) : ZMod p) ≠ 0) {i : ℕ} (hi : i < p) :
    momC i (matN (arrAR a r)).det = ((detSeries p d').map (phiAR a r)).coeff i := by
  classical
  set mk := Ideal.Quotient.mk (uIdeal (p := p) Lam)
  have hentry : ∀ r' j, momQ (matN (arrAR a r) r' j) = mk ((entrySeries p d' (r', j)).map (phiAR a r)) := by
    intro r' j
    rw [momQ_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff]
    intro n hn
    rw [Polynomial.coeff_sub, coeff_mser, if_pos hn, entry_coeff a r (r', j) (ha _) hn, matN_apply, sub_self]
  have hdet : momQ (matN (arrAR a r)).det = mk ((detSeries p d').map (phiAR a r)) := by
    rw [RingHom.map_det, detSeries, map_det_polyD, RingHom.map_det]
    congr 1
    refine Matrix.ext fun r' j => ?_
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, hentry]
    rfl
  rw [momQ_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff] at hdet
  have := hdet i hi
  rw [Polynomial.coeff_sub, coeff_mser, if_pos hi, sub_eq_zero] at this
  exact this

lemma psiA_momentY (A : MPos → Finset (Fin p)) (i : ℕ) :
    psiA A (aeval (sigmaZ d' p) (momentY p i)) = momC i (matN A).det := by
  have h1 : ∀ t, psiA A (sigmaZ d' p t) = (matN A).det.1 0 t := by
    intro t
    rw [sigmaZ, show (psiA A) ((Zq d' p).det.1 0 t) =
      (circMap (psiA A : SeedQ d' p →ₐ[ZMod p] Lam).toRingHom (Zq d' p).det).1 0 t from rfl, RingHom.map_det]
    rfl
  have e1 : ∀ x : ZMod p, psiA A (C x : SeedQ d' p) = C x := fun x => by simp [psiA, psiT]
  simp only [momentY, momentX, map_mul, map_sum, aeval_C, aeval_X, momC, cmom, h1, algebraMap_eq, e1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, ← C_mul, mul_comm (((i ! : ℕ) : ZMod p)⁻¹), C_mul]

lemma coeff_scale (c : MPos → ZMod p) (Q : Lam) :
    (aeval (fun e => C (c e) * X e) Q).coeff (constP MPos p) = (∏ e, c e ^ p) * Q.coeff (constP MPos p) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single (constP MPos p)]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, coeff_C_mul]
    have : ∏ e : MPos, (X e : Lam) ^ (constP MPos p) e = monomial (constP MPos p) 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
    rw [this, coeff_monomial, if_pos rfl, mul_one]
    simp [constP]; ring
  · intro m _ hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, coeff_C_mul]
    have : ∏ e : MPos, (X e : Lam) ^ m e = monomial m 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
    rw [this, coeff_monomial, if_neg hm, mul_zero]
  · intro h; rw [notMem_support_iff.mp h]; simp

lemma ringHom_aevalD {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →+* B) (hf : ∀ a, f (algebraMap (ZMod p) A a) = algebraMap (ZMod p) B a) {σ : Type*} (c : σ → A)
    (G : MvPolynomial σ (ZMod p)) : f (aeval c G) = aeval (fun i => f (c i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add F G hF hG => simp [hF, hG]
  | mul_X F i h => simp [h]

/-- **The bridge to the phase functional.** -/
theorem bridge (G : MvPolynomial (Fin p) (ZMod p)) (a : MPos → Finset (Fin p))
    (ha : ∀ e, (((a e).card : ℕ) : ZMod p) ≠ 0) (r : Fin d' × Fin d' → ZMod p) :
    eval (seedPtB (arrAR a r)) (projP (fun _ => True) (psiOf (d' := d') (ofMoments p G))) =
      (∏ e, (((a e).card : ℕ) : ZMod p)) * eval (nmv a) (evalPhases p d' r (phaseFormal p d' G)) := by
  rw [eval_projP_eq_coeff]
  have hcomp : psiA (arrAR a r) (psiOf (d' := d') (ofMoments p G)) =
      aeval (fun i : Fin p => psiA (arrAR a r) (aeval (sigmaZ d' p) (momentY p (i : ℕ)))) G := by
    rw [psiOf, ofMoments, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
    congr 2
    funext i
    rw [← AlgHom.comp_apply, comp_aeval]
  have hφ : ∀ x : ZMod p, phiAR a r (algebraMap (ZMod p) (YRing p d') x) = algebraMap (ZMod p) Lam x := by
    intro x
    rw [show algebraMap (ZMod p) (YRing p d') x = C (C x) from rfl, phiAR_C]
    simp [epsAR]
  rw [hcomp]
  simp only [psiA_momentY, det_coeff a r ha (Fin.isLt _), Polynomial.coeff_map]
  rw [← ringHom_aevalD _ hφ, ← momentEval]
  rw [phiAR, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_scale, coeff_map]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ZMod.pow_card _

end AlonTarsiFourP
