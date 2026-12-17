/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.PhaseSubstitution
import AlonTarsiFourP.Residue.TrivialSeeds

/-!
# From the coefficient `[y^p]` to the group algebra (Lemma 6.2)

For `S` a set of positions let `Θ_S` be the homomorphism from `𝔽_p[r, z][y]` to `𝔄` with `y_e ↦ 0` on `S`,
`y_e ↦ Y_e` elsewhere, `r_u ↦ r_u` and `z ↦ 0`. Then `τ ℛ Θ_S` is the functional `τ_S` of Lemma 6.2 applied to
`[r^b z^0]` (`gaTR_thetaS_monomial`), and Θ_S maps the moment series `det(y_e E(r_e u) B̂_e(u))` to
`f_S(t) = det(Y^S_e E(t r_e))` (`thetaS_momentEval`).

* `extraction` (**Lemma 6.2**, inclusion and exclusion over all positions): for `Φ` homogeneous of degree `16p` in
  the `y_e`, `[∏_e y_e^p] [r^b z^0] Φ = ∑_S (-1)^|S| τ ℛ Θ_S(Φ)`. Here the degree replaces the row and column sums of
  the paper, and `S` runs over all sixteen positions.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- A ring homomorphism compatible with the scalars commutes with evaluation. -/
lemma ringHom_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (φ : A →+* B) (hφ : ∀ a, φ (algebraMap (ZMod p) A a) = algebraMap (ZMod p) B a) {σ : Type*} (c : σ → A)
    (G : MvPolynomial σ (ZMod p)) : φ (aeval c G) = aeval (fun i => φ (c i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add F G hF hG => simp [hF, hG]
  | mul_X F i h => simp [h]

/-- `Y^S_e`: `0` on `S`, `Y_e` elsewhere. -/
noncomputable def gYS (S : Finset (Fin 4 × Fin 4)) (e : Fin 4 × Fin 4) : GA p := if e ∈ S then 0 else gY e

/-- `f_S(t) = det(Y^S_e E(t r_e))`. -/
noncomputable def fS (p : ℕ) [Fact p.Prime] (S : Finset (Fin 4 × Fin 4)) : Polynomial (GA p) :=
  (Matrix.of fun i j => Polynomial.C (gYS S (i, j)) * expSeries p (gPh (i, j))).det

/-- Phases `r_u ↦ r_u`, seed moments `z ↦ 0`. -/
noncomputable def thetaC (p : ℕ) [Fact p.Prime] : CRing p 3 →ₐ[ZMod p] GA p := aeval (Sum.elim gR (fun _ => 0))

/-- `Θ_S`. -/
noncomputable def thetaS (S : Finset (Fin 4 × Fin 4)) : YRing p 3 →+* GA p := eval₂Hom (thetaC p).toRingHom (gYS S)

lemma thetaC_phaseVar (e : Fin 4 × Fin 4) : thetaC p (phaseVar p 3 e) = gPh e := by
  rw [phaseVar, gPh]
  split_ifs
  · simp [thetaC]
  · exact map_zero _

lemma map_thetaC_normSeries (e : Fin 4 × Fin 4) : (normSeries p 3 e).map (thetaC p : CRing p 3 →+* GA p) = 1 := by
  rw [normSeries, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  split_ifs
  · exact Polynomial.map_zero _
  · simp [thetaC]

lemma map_thetaS_entrySeries (S : Finset (Fin 4 × Fin 4)) (e : Fin 4 × Fin 4) :
    (entrySeries p 3 e).map (thetaS S) = Polynomial.C (gYS S e) * expSeries p (gPh e) := by
  rw [entrySeries, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
  have h1 : (thetaS S).comp (C : CRing p 3 →+* YRing p 3) = (thetaC p : CRing p 3 →+* GA p) := by
    ext x <;> simp [thetaS]
  rw [h1, Polynomial.map_mul, map_thetaC_normSeries, mul_one, map_expSeries, thetaC_phaseVar]
  simp [thetaS]

lemma map_det_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) : (M.det).map f = (M.map (Polynomial.map f)).det := by
  have := RingHom.map_det (Polynomial.mapRingHom f) M
  simpa using this

lemma map_thetaS_detSeries (S : Finset (Fin 4 × Fin 4)) : (detSeries p 3).map (thetaS S) = fS p S := by
  rw [detSeries, map_det_poly, fS]
  congr 1
  ext i j
  simp [map_thetaS_entrySeries]

lemma thetaS_algebraMap (S : Finset (Fin 4 × Fin 4)) (a : ZMod p) :
    thetaS S (algebraMap (ZMod p) (YRing p 3) a) = algebraMap (ZMod p) (GA p) a := by
  rw [MvPolynomial.algebraMap_apply, thetaS, eval₂Hom_C]
  exact (thetaC p).commutes a

lemma thetaS_momentEval (S : Finset (Fin 4 × Fin 4)) (G : MvPolynomial (Fin p) (ZMod p)) :
    thetaS S (momentEval p 3 G) = aeval (fun i : Fin p => (fS p S).coeff (i : ℕ)) G := by
  rw [momentEval, ringHom_aeval _ (thetaS_algebraMap S)]
  have : (fun i : Fin p => thetaS S ((detSeries p 3).coeff (i : ℕ))) = fun i : Fin p => (fS p S).coeff (i : ℕ) :=
    funext fun i => by rw [← Polynomial.coeff_map, map_thetaS_detSeries]
  rw [this]

/-! ### `τ ℛ Θ_S` on monomials -/

lemma gaTR_gY_gR (a : Fin 4 × Fin 4 →₀ ℕ) (c : Fin 3 × Fin 3 → ℕ) :
    gaTR ((∏ e, gY e ^ a e) * ∏ u, (gR u : GA p) ^ c u) = if (∀ e, p ∣ a e) ∧ ∀ u, c u = p - 1 then 1 else 0 := by
  classical
  set m : GVar →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun e => a e) c)
  have hmk : (∏ e, gY e ^ a e) * ∏ u, (gR u : GA p) ^ c u = gaMk p (monomial m 1) := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fintype.prod_sum_type]
    simp only [m, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, map_pow]
    rfl
  rw [hmk, gaTR, gaPatLin_mk, trPat, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]
  have hiff : IsPatExp p (bPat p) m ↔ (∀ e, p ∣ a e) ∧ ∀ u, c u = p - 1 := by
    simp only [IsPatExp, m, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, bPat]
  by_cases h : (∀ e, p ∣ a e) ∧ ∀ u, c u = p - 1
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma thetaS_monomial (S : Finset (Fin 4 × Fin 4)) (a : Fin 4 × Fin 4 →₀ ℕ) (q : CRing p 3) :
    thetaS S (monomial a q) = (if ∀ e ∈ S, a e = 0 then ∏ e, gY e ^ a e else 0) * thetaC p q := by
  classical
  rw [thetaS, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
  congr 1
  split_ifs with h
  · refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ S
    · rw [gYS, if_pos he, h e he, pow_zero, pow_zero]
    · rw [gYS, if_neg he]
  · push Not at h
    obtain ⟨e, he, hae⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [gYS, if_pos he, zero_pow hae])

lemma thetaC_monomial (c : PVar p 3 →₀ ℕ) :
    thetaC p (monomial c 1) = if ∀ z, c (Sum.inr z) = 0 then ∏ u, gR u ^ c (Sum.inl u) else 0 := by
  classical
  rw [thetaC, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs with h
  · rw [show (∏ z, (0 : GA p) ^ c (Sum.inr z)) = 1 from Finset.prod_eq_one fun z _ => by rw [h z, pow_zero],
      mul_one]
  · push Not at h
    obtain ⟨z, hz⟩ := h
    rw [show (∏ z, (0 : GA p) ^ c (Sum.inr z)) = 0 from Finset.prod_eq_zero (Finset.mem_univ z) (zero_pow hz),
      mul_zero]

lemma phaseTop_iff (c : PVar p 3 →₀ ℕ) :
    c = phaseTop p 3 ↔ (∀ z, c (Sum.inr z) = 0) ∧ ∀ u, c (Sum.inl u) = p - 1 := by
  constructor
  · rintro rfl; exact ⟨fun z => rfl, fun u => rfl⟩
  · rintro ⟨h1, h2⟩
    ext v
    rcases v with u | z
    · exact h2 u
    · exact h1 z

lemma gaTR_gYexp_thetaC (a : Fin 4 × Fin 4 →₀ ℕ) (q : CRing p 3) :
    gaTR ((∏ e, gY e ^ a e) * thetaC p q) = if ∀ e, p ∣ a e then q.coeff (phaseTop p 3) else 0 := by
  classical
  have hsum : (∏ e, gY e ^ a e) * thetaC p q =
      ∑ c ∈ q.support, (∏ e, gY e ^ a e) * thetaC p (monomial c (q.coeff c)) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]; exact Finset.mul_sum _ _ _
  rw [hsum]
  refine (map_sum gaTR _ _).trans ?_
  have hterm : ∀ c ∈ q.support, gaTR ((∏ e, gY e ^ a e) * thetaC p (monomial c (q.coeff c))) =
      if c = phaseTop p 3 ∧ ∀ e, p ∣ a e then q.coeff c else 0 := by
    intro c _
    have h1 : thetaC p (monomial c (q.coeff c)) =
        algebraMap (ZMod p) (GA p) (q.coeff c) * thetaC p (monomial c 1) := by
      rw [show monomial c (q.coeff c) = C (q.coeff c) * monomial c 1 by rw [C_mul_monomial, mul_one],
        map_mul (thetaC p), thetaC, aeval_C]
    rw [h1, mul_left_comm, ← Algebra.smul_def, map_smul, thetaC_monomial, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [gaTR_gY_gR, if_pos ⟨h2.2, ((phaseTop_iff c).mp h2.1).2⟩, mul_one]
    · rw [gaTR_gY_gR, if_neg, mul_zero]
      rintro ⟨ha, hc⟩
      exact h2 ⟨(phaseTop_iff c).mpr ⟨h1, hc⟩, ha⟩
    · exact absurd ((phaseTop_iff c).mp h2.1).1 h1
    · rw [mul_zero, map_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with ha
  · simp only [ha, implies_true, and_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · exact (notMem_support_iff.mp hs).symm
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    exact fun h => ha h.2

/-- `τ ℛ Θ_S` in coordinates: the sum of `[y^a r^b z^0] Φ` over `a ≡ 0 (mod p)` vanishing on `S`. -/
lemma gaTR_thetaS (S : Finset (Fin 4 × Fin 4)) (Φ : YRing p 3) :
    gaTR (thetaS S Φ) = ∑ a ∈ Φ.support,
      if (∀ e ∈ S, a e = 0) ∧ ∀ e, p ∣ a e then (Φ.coeff a).coeff (phaseTop p 3) else 0 := by
  classical
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [thetaS_monomial]
  split_ifs with h1 h2 h2
  · rw [gaTR_gYexp_thetaC, if_pos h2.2]
  · rw [gaTR_gYexp_thetaC, if_neg (fun h => h2 ⟨h1, h⟩)]
  · exact absurd h2.1 h1
  · rw [zero_mul, map_zero]

/-- **Lemma 6.2** (inclusion and exclusion over all positions). For `Φ` homogeneous of degree `16p` in the `y_e`,
`[∏_e y_e^p] [r^b z^0] Φ = ∑_S (-1)^|S| τ ℛ Θ_S(Φ)`. -/
theorem extraction (Φ : YRing p 3) (hΦ : Φ.IsHomogeneous (16 * p)) :
    (Φ.coeff (yTopExp p 3)).coeff (phaseTop p 3) =
      ∑ S ∈ (univ : Finset (Fin 4 × Fin 4)).powerset, (-1) ^ S.card * gaTR (thetaS S Φ) := by
  classical
  simp_rw [gaTR_thetaS, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ Φ.support, ∑ S ∈ (univ : Finset (Fin 4 × Fin 4)).powerset,
      (-1) ^ S.card * (if (∀ e ∈ S, a e = 0) ∧ ∀ e, p ∣ a e then (Φ.coeff a).coeff (phaseTop p 3) else 0) =
      if (∀ e, a e ≠ 0) ∧ ∀ e, p ∣ a e then (Φ.coeff a).coeff (phaseTop p 3) else 0 := by
    intro a _
    set Z := (univ : Finset (Fin 4 × Fin 4)).filter fun e => a e = 0
    have hsplit : ∀ S ∈ (univ : Finset (Fin 4 × Fin 4)).powerset,
        (-1 : ZMod p) ^ S.card * (if (∀ e ∈ S, a e = 0) ∧ ∀ e, p ∣ a e then (Φ.coeff a).coeff (phaseTop p 3)
          else 0) = if S ∈ Z.powerset then (-1) ^ S.card * (if ∀ e, p ∣ a e then
            (Φ.coeff a).coeff (phaseTop p 3) else 0) else 0 := by
      intro S _
      have : (∀ e ∈ S, a e = 0) ↔ S ∈ Z.powerset := by
        simp only [Finset.mem_powerset, Z]
        constructor
        · intro h e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h e he⟩
        · intro h e he; exact (Finset.mem_filter.mp (h he)).2
      by_cases hS : S ∈ Z.powerset
      · rw [if_pos hS]
        split_ifs <;> simp_all
      · rw [if_neg hS]
        split_ifs with h1
        · exact absurd (this.mp h1.1) hS
        · rw [mul_zero]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    have hfilt : (univ : Finset (Fin 4 × Fin 4)).powerset.filter (· ∈ Z.powerset) = Z.powerset := by
      ext S; simp
    rw [hfilt, ← Finset.sum_mul]
    have hpow := Finset.sum_powerset_neg_one_pow_card (x := Z)
    have hpow' : ∑ S ∈ Z.powerset, (-1 : ZMod p) ^ S.card = if Z = ∅ then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod p)) hpow
      push_cast at this
      exact this
    rw [hpow']
    have hZ : Z = ∅ ↔ ∀ e, a e ≠ 0 := by
      simp only [Z, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    by_cases h0 : ∀ e, a e ≠ 0
    · rw [if_pos (hZ.mpr h0), one_mul]
      by_cases hd : ∀ e, p ∣ a e
      · rw [if_pos hd, if_pos ⟨h0, hd⟩]
      · rw [if_neg hd, if_neg (fun h => hd h.2)]
    · rw [if_neg (fun h => h0 (hZ.mp h)), zero_mul, if_neg (fun h => h0 h.1)]
  rw [Finset.sum_congr rfl hinner]
  -- only `a = y^p` survives
  rw [Finset.sum_eq_single (yTopExp p 3)]
  · rw [if_pos ⟨fun e => by simp [yTopExp, hp.out.ne_zero], fun e => by simp [yTopExp]⟩]
  · intro a ha hne
    rw [if_neg]
    rintro ⟨h0, hd⟩
    apply hne
    have hdeg := hΦ (MvPolynomial.mem_support_iff.mp ha)
    have hge : ∀ e, p ≤ a e := fun e => Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 e)) (hd e)
    have hsum : ∑ e, a e = 16 * p := by
      rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    ext e
    simp only [yTopExp, Finsupp.coe_equivFunOnFinite_symm]
    by_contra hne'
    have hlt : p < a e := lt_of_le_of_ne (hge e) (Ne.symm hne')
    have : ∑ e', a e' > ∑ _e' : Fin 4 × Fin 4, p := by
      apply Finset.sum_lt_sum (fun e' _ => hge e') ⟨e, Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at this
    omega
  · intro h
    rw [notMem_support_iff.mp h]
    simp

end AlonTarsiFourP
