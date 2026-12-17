/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Interpolation

/-!
# Pairing the forms `𝒫_l(A)` with the top coefficient

For the moment series `A_d(t) = ∑_{j ≤ d} Y_j t^j` over the truncated ring in `Y_0, ..., Y_d` and a form `φ` of
degree `b - d`, let `λ_φ(x) = [Y^(b𝟙)] φ x`. With the quotient `Q = ∏_i 𝒩(u_i)/Δ(u)^p` of Lemma 3.4 (a),
`quotient_pairing` shows `∑_m λ_φ(Q_m) u^m = (-1)^q Δ(u) φ(h(u))` (Lemma 3.5 after division by `Δ(u)^p`), and with
Lemma 3.4 (b) `(∏_i l_i) λ_φ(𝒫_l(A_d)) = [u^(b - l)] (-1)^q Δ(u) φ(h(u))` (`pairing_Pprod`).

The evaluation `u_i ↦ u_i` happens in the truncated ring with coefficients in `𝔽_p[u]`, where `λ_φ` is
`𝔽_p[u]`-linear; the top coefficient there is computed by Lemma 3.5 over `𝔽_p(u)` (`coeff_top_interp_closed`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Truncation over any coefficient ring -/

section TruncGen

variable {σ R : Type*} [CommRing R]

lemma mem_truncIdeal_iff_gen (F : MvPolynomial σ R) : F ∈ truncIdeal σ R p ↔ trunc p F = 0 := by
  classical
  have hspan : truncIdeal σ R p =
      Ideal.span ((fun s => monomial s (1 : R)) '' {s | ∃ i, s = Finsupp.single i p}) := by
    rw [truncIdeal]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, (X_pow_eq_monomial).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, X_pow_eq_monomial⟩
  rw [hspan, mem_ideal_span_monomial_image]
  constructor
  · intro h
    ext m
    rw [coeff_trunc, MvPolynomial.coeff_zero]
    split_ifs with hm
    · by_contra hc
      obtain ⟨_, ⟨i, rfl⟩, hle⟩ := h m (MvPolynomial.mem_support_iff.2 hc)
      have := hle i; have := hm i; simp at *; omega
    · rfl
  · intro h m hm
    have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
    have : ¬ IsReducedExp p m := by
      intro hr
      have := congrArg (fun G : MvPolynomial σ R => G.coeff m) h
      simp only [coeff_trunc, if_pos hr, MvPolynomial.coeff_zero] at this
      exact hc this
    obtain ⟨i, hi⟩ : ∃ i, p ≤ m i := by by_contra h'; push Not at h'; exact this h'
    exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.2 hi⟩

lemma mk_eq_iff_gen (F G : MvPolynomial σ R) :
    Ideal.Quotient.mk (truncIdeal σ R p) F = Ideal.Quotient.mk (truncIdeal σ R p) G ↔ trunc p F = trunc p G := by
  rw [Ideal.Quotient.eq, mem_truncIdeal_iff_gen, map_sub, sub_eq_zero]

lemma coeff_eq_of_mk_eq {F G : MvPolynomial σ R}
    (h : Ideal.Quotient.mk (truncIdeal σ R p) F = Ideal.Quotient.mk (truncIdeal σ R p) G)
    {m : σ →₀ ℕ} (hm : IsReducedExp p m) : F.coeff m = G.coeff m := by
  classical
  have := congrArg (fun H : MvPolynomial σ R => H.coeff m) ((mk_eq_iff_gen F G).1 h)
  simpa [coeff_trunc, hm] using this

end TruncGen

/-! ## The restricted moment series and the functional `λ_φ` -/

section Pairing

variable {d : ℕ}

variable (p d) in
/-- The moment series `A_d(t) = ∑_{j ≤ d} Y_j t^j` over the truncated ring in `Y_0, ..., Y_d`. -/
noncomputable def momentSeriesD : Polynomial (TruncRing (Fin (d + 1)) p) :=
  ∑ j : Fin (d + 1), Polynomial.C (mkT (Fin (d + 1)) p (X j)) * Polynomial.X ^ (j : ℕ)

lemma momentSeriesD_coeff (n : ℕ) :
    (momentSeriesD p d).coeff n = if h : n < d + 1 then mkT (Fin (d + 1)) p (X ⟨n, h⟩) else 0 := by
  classical
  rw [momentSeriesD, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨n, h⟩ (fun b _ hb => by rw [if_neg]; intro hn; exact hb (Fin.ext hn.symm)) (by simp),
      if_pos rfl]
  · exact sum_eq_zero fun b _ => by rw [if_neg]; intro hn; exact h (hn ▸ b.2)

lemma momentSeriesD_nilp : NilpHyp p (augIdeal (Fin (d + 1)) p) (momentSeriesD p d) := by
  refine ⟨fun x hx => pow_eq_zero_of_mem_augIdeal hx, fun n => ?_⟩
  rw [momentSeriesD_coeff]
  split_ifs with h
  · exact Ideal.subset_span ⟨_, rfl⟩
  · exact Ideal.zero_mem _

/-- `λ_φ(x) = [Y^(b𝟙)] φ x` on the truncated ring in `Y_0, ..., Y_d`. -/
noncomputable def lam0 (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) (x : TruncRing (Fin (d + 1)) p) : ZMod p :=
  (phi * repT x).coeff (topExpo (Fin (d + 1)) p)

lemma topExpo_reduced : IsReducedExp p (topExpo (Fin (d + 1)) p) := fun r => by
  rw [topExpo_apply]; have := hp.out.pos; omega

lemma lam0_mkT (phi F : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    lam0 phi (mkT (Fin (d + 1)) p F) = (phi * F).coeff (topExpo (Fin (d + 1)) p) := by
  rw [lam0]
  refine coeff_eq_of_mk_eq ?_ topExpo_reduced
  rw [map_mul, map_mul]
  exact congrArg _ (mkT_repT _)

lemma lam0_algebraMap_mul (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) (c : ZMod p)
    (x : TruncRing (Fin (d + 1)) p) :
    lam0 phi (algebraMap (ZMod p) _ c * x) = c * lam0 phi x := by
  have hC : algebraMap (ZMod p) (TruncRing (Fin (d + 1)) p) c = mkT (Fin (d + 1)) p (C c) := by
    rw [← MvPolynomial.algebraMap_eq]; rfl
  rw [← mkT_repT x, hC, ← map_mul, lam0_mkT, lam0_mkT, mul_left_comm, coeff_C_mul]

lemma lam0_zero (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) : lam0 phi (0 : TruncRing (Fin (d + 1)) p) = 0 := by
  rw [← map_zero (mkT (Fin (d + 1)) p), lam0_mkT, mul_zero]; rfl

lemma lam0_add (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) (x y : TruncRing (Fin (d + 1)) p) :
    lam0 phi (x + y) = lam0 phi x + lam0 phi y := by
  rw [← mkT_repT x, ← mkT_repT y, ← map_add, lam0_mkT, lam0_mkT, lam0_mkT, mul_add, MvPolynomial.coeff_add]

lemma lam0_sum (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) {ι : Type*} (s : Finset ι)
    (f : ι → TruncRing (Fin (d + 1)) p) : lam0 phi (∑ i ∈ s, f i) = ∑ i ∈ s, lam0 phi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lam0_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, lam0_add, ih]

/-! ## The functional applied coefficientwise -/

/-- `λ_φ` applied to the coefficients of a polynomial in `u` over the truncated ring. -/
noncomputable def lamU {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin k) (TruncRing (Fin (d + 1)) p)) : MvPolynomial (Fin k) (ZMod p) :=
  ∑ m ∈ F.support, monomial m (lam0 phi (F.coeff m))

lemma coeff_lamU {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin k) (TruncRing (Fin (d + 1)) p)) (e : Fin k →₀ ℕ) :
    (lamU phi F).coeff e = lam0 phi (F.coeff e) := by
  classical
  rw [lamU, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, lam0_zero]

lemma lamU_map_mul {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) (G : MvPolynomial (Fin k) (ZMod p))
    (F : MvPolynomial (Fin k) (TruncRing (Fin (d + 1)) p)) :
    lamU phi (MvPolynomial.map (algebraMap (ZMod p) (TruncRing (Fin (d + 1)) p)) G * F) = G * lamU phi F := by
  ext e
  rw [coeff_lamU, coeff_mul, coeff_mul, lam0_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_map, lam0_algebraMap_mul, coeff_lamU]

/-- The same functional on polynomials in `u` over the polynomial ring in the `Y_j`. -/
noncomputable def lamY {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin k) (MvPolynomial (Fin (d + 1)) (ZMod p))) : MvPolynomial (Fin k) (ZMod p) :=
  ∑ m ∈ F.support, monomial m ((phi * F.coeff m).coeff (topExpo (Fin (d + 1)) p))

lemma coeff_lamY {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin k) (MvPolynomial (Fin (d + 1)) (ZMod p))) (e : Fin k →₀ ℕ) :
    (lamY phi F).coeff e = (phi * F.coeff e).coeff (topExpo (Fin (d + 1)) p) := by
  classical
  rw [lamY, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]; rfl

lemma lamU_map_mkT {k : ℕ} (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin k) (MvPolynomial (Fin (d + 1)) (ZMod p))) :
    lamU phi (MvPolynomial.map (mkT (Fin (d + 1)) p) F) = lamY phi F := by
  ext e
  rw [coeff_lamU, coeff_map, lam0_mkT, coeff_lamY]

/-! ## Transfer of the evaluation -/

lemma hom_aeval_X {S₀ T : Type*} [CommRing S₀] [CommRing T] {k : ℕ} (Ψ : MvPolynomial (Fin k) S₀ →+* T)
    (f : Polynomial S₀) (i : Fin k) :
    Ψ (Polynomial.aeval (X i : MvPolynomial (Fin k) S₀) f) = Polynomial.eval₂ (Ψ.comp C) (Ψ (X i)) f := by
  rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq, Polynomial.hom_eval₂]

lemma map_aeval_X {S₀ S₁ : Type*} [CommRing S₀] [CommRing S₁] (g : S₀ →+* S₁) {k : ℕ} (f : Polynomial S₀)
    (i : Fin k) :
    MvPolynomial.map g (Polynomial.aeval (X i : MvPolynomial (Fin k) S₀) f) =
      Polynomial.aeval (X i : MvPolynomial (Fin k) S₁) (f.map g) := by
  rw [hom_aeval_X, Polynomial.aeval_def, Polynomial.eval₂_map, map_X, MvPolynomial.algebraMap_eq]
  congr 1
  ext a <;> simp

lemma calN_map {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (g : S₀ →+* S₁) (f : Polynomial S₀) :
    calN p (f.map g) = (calN p f).map g := by
  rw [calN, calN, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]

variable (p d) in
/-- The moment series `∑_{j ≤ d} Y_j t^j` over the polynomial ring in `Y_0, ..., Y_d`. -/
noncomputable def liftSeries : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
  ∑ j : Fin (d + 1), Polynomial.C (X j) * Polynomial.X ^ (j : ℕ)

lemma map_liftSeries : (liftSeries p d).map (mkT (Fin (d + 1)) p) = momentSeriesD p d := by
  simp [liftSeries, momentSeriesD, Polynomial.map_sum]

/-- The field `𝔽_p(u_1, ..., u_d)`. -/
abbrev KU (p d : ℕ) := FractionRing (MvPolynomial (Fin d) (ZMod p))

/-- The variables `u_i` in `𝔽_p(u)`. -/
noncomputable def cK (i : Fin d) : KU p d := algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (X i)

/-- The evaluation `u_i ↦ u_i ∈ 𝔽_p(u)`, `Y_j ↦ Y_j`. -/
noncomputable def psiK : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p)) →+*
    MvPolynomial (Fin (d + 1)) (KU p d) :=
  eval₂Hom (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) fun i => C (cK i)

lemma algebraMap_monomial_one (m : Fin d →₀ ℕ) :
    algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (monomial m 1) = m.prod fun n e => cK n ^ e := by
  rw [monomial_eq, C_1, one_mul, map_finsuppProd]
  simp only [map_pow, cK]

lemma coeff_top_psiK (phi : MvPolynomial (Fin (d + 1)) (ZMod p))
    (F : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p))) :
    (MvPolynomial.map (algebraMap (ZMod p) (KU p d)) phi * psiK F).coeff (topExpo (Fin (d + 1)) p) =
      algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (lamY phi F) := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, mul_sum, coeff_sum, lamY, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [psiK, eval₂Hom_monomial]
  have hprod : (m.prod fun n e => (C (cK n) : MvPolynomial (Fin (d + 1)) (KU p d)) ^ e) =
      C (m.prod fun n e => cK n ^ e) := by
    rw [map_finsuppProd]; simp only [map_pow]
  rw [hprod, ← algebraMap_monomial_one]
  have hre : MvPolynomial.map (algebraMap (ZMod p) (KU p d)) phi *
      (MvPolynomial.map (algebraMap (ZMod p) (KU p d)) (F.coeff m) *
        C (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (monomial m 1))) =
      C (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (monomial m 1)) *
        MvPolynomial.map (algebraMap (ZMod p) (KU p d)) (phi * F.coeff m) := by
    rw [map_mul]; ring
  rw [hre, coeff_C_mul, coeff_map]
  rw [show monomial m ((phi * F.coeff m).coeff (topExpo (Fin (d + 1)) p)) =
      C ((phi * F.coeff m).coeff (topExpo (Fin (d + 1)) p)) * monomial m 1 by rw [C_mul_monomial, mul_one]]
  rw [map_mul, ← MvPolynomial.algebraMap_eq (R := ZMod p) (σ := Fin d),
    ← IsScalarTower.algebraMap_apply, mul_comm]

lemma psiK_aeval (f : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p))) (i : Fin d) :
    psiK (Polynomial.aeval (X i : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p))) f) =
      Polynomial.eval₂ (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) (C (cK i)) f := by
  rw [hom_aeval_X]
  congr 1
  · exact RingHom.ext fun a => by simp [psiK]
  · simp [psiK]

lemma eval₂_liftSeries (c : KU p d) :
    Polynomial.eval₂ (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) (C c) (liftSeries p d) = ellK c := by
  simp only [liftSeries, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, map_X, ellK, map_pow]
  exact sum_congr rfl fun j _ => mul_comm _ _

lemma eval₂_derivative_liftSeries (c : KU p d) :
    Polynomial.eval₂ (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) (C c)
      (Polynomial.derivative (liftSeries p d)) = ellDK c := by
  simp only [liftSeries, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
    Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, ellDK]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_natCast, map_X, map_pow]
  ring

variable (p d) in
/-- `∏_i 𝒩(u_i)` for the lifted moment series. -/
noncomputable def liftProd : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
  ∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p)))
    (calN p (liftSeries p d))

lemma psiK_liftProd :
    psiK (liftProd p d) = ∏ i : Fin d, (ellK (cK (p := p) i) ^ (p - 1) * ellDK (cK (p := p) i)) := by
  rw [liftProd, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [psiK_aeval, calN, Polynomial.eval₂_mul, Polynomial.eval₂_pow, eval₂_liftSeries,
    eval₂_derivative_liftSeries]

lemma vdm_map {R R' : Type*} [CommRing R] [CommRing R'] (g : R →+* R') {k : ℕ} (c : Fin k → R) :
    g (vdm c) = vdm (fun i => g (c i)) := by
  simp only [vdm, map_prod, map_sub]

lemma cK_injective : Function.Injective (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d)) :=
  IsFractionRing.injective _ _

/-- The pairing on the lifted product: `λ_φ(∏_i 𝒩(u_i)) = (-1)^q Δ(u)^(p+1) φ(h(u))`. -/
lemma lamY_liftProd (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) :
    lamY phi (liftProd p d) = (-1) ^ (d + 1).choose 2 *
      vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) ^ (p + 1) *
      aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ))
        phi := by
  haveI : CharP (KU p d) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (KU p d)).injective p
  apply cK_injective
  rw [← coeff_top_psiK, psiK_liftProd]
  have hc : ∀ i, cK (p := p) (d := d) i ≠ 0 := fun i => by
    rw [cK, ← map_zero (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d))]
    exact cK_injective.ne (X_ne_zero i)
  have hvX : vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) ≠ 0 :=
    (isRegular_vdm_X (S := ZMod p) d).ne_zero
  have hvc : vdm (fun i => cK (p := p) (d := d) i) =
      algebraMap _ (KU p d) (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))) := by
    rw [vdm_map]; rfl
  have hv : vdm (fun i => cK (p := p) (d := d) i) ≠ 0 := by
    rw [hvc, ← map_zero (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d))]
    exact cK_injective.ne hvX
  rw [coeff_top_interp_closed _ hc hv hd (hphi.map _)]
  have hh : hPoly (fun i => cK (p := p) (d := d) i) =
      (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).map (algebraMap _ (KU p d)) := by
    simp only [hPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, cK]
  rw [hh, hvc, map_mul, map_mul, map_pow, map_pow, map_neg, map_one]
  congr 1
  rw [eval_map]
  have := comp_aeval_apply (R := ZMod p) (fun r : Fin (d + 1) =>
      (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ))
    (IsScalarTower.toAlgHom (ZMod p) (MvPolynomial (Fin d) (ZMod p)) (KU p d)) phi
  simp only [IsScalarTower.coe_toAlgHom'] at this
  rw [this, aeval_def]
  simp only [Polynomial.coeff_map]

lemma map_liftProd :
    MvPolynomial.map (mkT (Fin (d + 1)) p) (liftProd p d) =
      ∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (TruncRing (Fin (d + 1)) p))
        (calN p (momentSeriesD p d)) := by
  rw [liftProd, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_aeval_X, ← calN_map, map_liftSeries]

lemma vandermonde_eq_map {S : Type} [CommRing S] [Algebra (ZMod p) S] :
    vandermonde (S := S) d = MvPolynomial.map (algebraMap (ZMod p) S)
      (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))) := by
  rw [vdm_map]; simp only [map_X]; rfl

/-- **The pairing of `𝒫_l(A_d)` with `λ_φ`** (Lemma 3.4 (b) combined with Lemma 3.5): for `1 ≤ l_i ≤ b` and `φ`
homogeneous of degree `b - d`, `(∏_i l_i) [Y^(b𝟙)] φ 𝒫_l(A_d) = [∏_i u_i^(b - l_i)] (-1)^q Δ(u) φ(h(u))`, where
`∏_k (u_k - t) = ∑_r h_r(u) t^r`. -/
theorem pairing (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    (∏ i, (l i : ZMod p)) * lam0 phi (Pprod p l (momentSeriesD p d)) =
      ((-1) ^ (d + 1).choose 2 * vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
        aeval (fun r : Fin (d + 1) =>
          (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)) phi).coeff
        (Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i) := by
  obtain ⟨Q, hQ⟩ := (nilpotentA p hp.out _ _ _ (momentSeriesD_nilp (p := p) (d := d)) d).1
  have hb := (nilpotentB p hp.out _ _ _ (momentSeriesD_nilp (p := p) (d := d)) d).1 l Q hl hQ
  have hlam : lamU phi (∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (TruncRing (Fin (d + 1)) p))
      (calN p (momentSeriesD p d))) =
      vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) ^ p * lamU phi Q := by
    rw [hQ, vandermonde_eq_map (p := p), ← map_pow, lamU_map_mul]
  rw [← map_liftProd, lamU_map_mkT, lamY_liftProd hd hphi] at hlam
  have hreg := ((isRegular_vdm_X (S := ZMod p) d).pow p).left
  have hQl : lamU phi Q = (-1) ^ (d + 1).choose 2 *
      vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
      aeval (fun r : Fin (d + 1) =>
        (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)) phi := by
    apply hreg
    dsimp only
    rw [← hlam]
    ring
  rw [← hQl, coeff_lamU, hb, lam0_algebraMap_mul]

end Pairing

end AlonTarsiFourP
