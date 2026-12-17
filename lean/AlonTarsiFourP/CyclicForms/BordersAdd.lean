/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceInfinitesimal
import AlonTarsiFourP.CyclicForms.TwistedCyclic

/-!
# Corollary 3.16 (a): the borders `dp + t`

**`H_add`**: for `d + t ≤ b`, `H_(dp+t) = X_0^t H_dp` in the truncated ring of the seed variables, with
`X_0 = ∑_j x_j`.

## Proof

* `B_dp_add`: `B_p(dp + t) = B_p(dp)`, since `g_j(dp + t) = g_j(dp)` for all `j`.
* `Gform_add`: `𝒢_(dp+t)(Y) = det(Y)^t 𝒢_dp(Y)` in the truncated ring: over `ℤ`,
  `[Y^E] det(Y)^(dp+t) = ∑_(T ≤ E) [Y^(E-T)] det(Y)^t [Y^T] det(Y)^(dp)`, and for a table `T` with entries `< p`
  the factor `p^B(dp)` divides `[Y^T] det(Y)^(dp)` (the factorial `T!` is prime to `p`).
* `PhiM_detY`: the map `Φ` of the proof of Lemma 3.1 sends `det Y` to `∑_e y_e`: the fixed monomials of `det Y`
  are the `p` translations, with sign `+1`.
* `Φ` commutes with the truncation and is multiplicative on rotation invariant polynomials, and it sends `𝒢_s` to
  `H_s` (`PhiM_rename_Gform`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX permExp sgn)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The values of `B` -/

section Bvalues

lemma g_dp_add {d j t : ℕ} (hdt : d + t ≤ p - 1) (_hj : 1 ≤ j) : g p j (d * p + t) = g p j (d * p) := by
  unfold g
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  simp only [Nat.add_sub_cancel] at hdt ⊢
  by_cases hjd : j ≤ d
  · obtain ⟨a, rfl⟩ : ∃ a, d = j + a := ⟨d - j, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h0 : (j' + 1) * q ≤ (j' + 1 + a) * (q + 1) := by nlinarith
    have h0' : (j' + 1) * q ≤ (j' + 1 + a) * (q + 1) + t := by omega
    have e1 : (j' + 1 + a) * (q + 1) + t - (j' + 1) * q + q = (j' + t) + (a + 1) * (q + 1) := by
      zify [h0']; ring
    have e2 : (j' + 1 + a) * (q + 1) - (j' + 1) * q + q = j' + (a + 1) * (q + 1) := by
      zify [h0]; ring
    rw [e1, e2, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (show j' + t < q + 1 by omega), Nat.div_eq_of_lt (show j' < q + 1 by omega)]
  · push Not at hjd
    have h1 : d * (q + 1) + t ≤ j * q := by nlinarith
    rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le (by omega)]

/-- `B_p(dp + t) = B_p(dp)` for `d + t ≤ b`. -/
lemma B_dp_add {d t : ℕ} (hdt : d + t ≤ p - 1) : B p p (d * p + t) = B p p (d * p) :=
  sum_congr rfl fun _ hj => g_dp_add hdt (mem_Icc.1 hj).1

end Bvalues

/-! ## `𝒢_(dp+t) = det(Y)^t 𝒢_dp` -/

section GformAdd

lemma coeff_Gform_of_not {s : ℕ} {E : Fin p × Fin p →₀ ℕ} (hE : E ∉ redExps p) : (Gform p s).coeff E = 0 := by
  classical
  rw [Gform, MvPolynomial.coeff_sum]
  refine sum_eq_zero fun N hN => ?_
  rw [MvPolynomial.coeff_C_mul, coeff_monomial, if_neg (fun h : N = E => hE (h ▸ hN)), mul_zero]

lemma isCoprime_pow_prod_factorial (k : ℕ) {N : Fin p × Fin p →₀ ℕ} (hN : N ∈ redExps p) :
    IsCoprime ((p : ℤ) ^ k) (∏ w, ((N w)! : ℤ)) := by
  have h : Nat.Coprime (p ^ k) (∏ w, (N w)!) := by
    refine Nat.Coprime.pow_left k (Nat.Coprime.prod_right fun w _ => ?_)
    refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hd => ?_
    have := (Nat.Prime.dvd_factorial hp.out).1 hd
    exact absurd (mem_redExps.1 hN w) (not_lt.2 this)
  have := Nat.isCoprime_iff_coprime.2 h
  simpa using this

lemma pow_B_dvd_coeff_detX (s : ℕ) {N : Fin p × Fin p →₀ ℕ} (hN : N ∈ redExps p) :
    (p : ℤ) ^ B p p s ∣ (detX p ^ s).coeff N := by
  have h := divided_detX_pow (p := p) s N
  exact (isCoprime_pow_prod_factorial _ hN).dvd_of_dvd_mul_left h

lemma redExps_of_le {E T : Fin p × Fin p →₀ ℕ} (hE : E ∈ redExps p) (hT : T ≤ E) : T ∈ redExps p :=
  mem_redExps.2 fun w => lt_of_le_of_lt (hT w) (mem_redExps.1 hE w)

/-- **`𝒢_(dp+t) = det(Y)^t 𝒢_dp`** in the truncated ring, for `d + t ≤ b`. -/
theorem Gform_add {d t : ℕ} (hdt : d + t ≤ p - 1) :
    Gform p (d * p + t) =
      trunc p (MvPolynomial.map (Int.castRingHom (ZMod p)) (detX p) ^ t * Gform p (d * p)) := by
  classical
  set B0 := B p p (d * p) with hB0
  have hpB : (p : ℤ) ^ B0 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  set k : (Fin p × Fin p →₀ ℕ) → ℤ := fun T => (detX p ^ (d * p)).coeff T / (p : ℤ) ^ B0 with hk
  have hkT : ∀ T ∈ redExps p, (detX p ^ (d * p)).coeff T = (p : ℤ) ^ B0 * k T := fun T hT =>
    (Int.mul_ediv_cancel' (pow_B_dvd_coeff_detX _ hT)).symm
  have hgT : ∀ T ∈ redExps p, gN p (d * p) T = ((∏ w, ((T w)! : ℤ)) * k T : ℤ) := fun T hT => by
    rw [gN, G_tabOf, hkT T hT, ← hB0, show (∏ w, ((T w)! : ℤ)) * ((p : ℤ) ^ B0 * k T) =
      (p : ℤ) ^ B0 * ((∏ w, ((T w)! : ℤ)) * k T) by ring, Int.mul_ediv_cancel_left _ hpB]
  have hkZ : ∀ T ∈ redExps p, ((k T : ℤ) : ZMod p) = gN p (d * p) T * (∏ w, ((T w)! : ZMod p))⁻¹ := by
    intro T hT
    rw [hgT T hT, Int.cast_mul, Int.cast_prod, mul_comm, ← mul_assoc]
    simp only [Int.cast_natCast]
    rw [inv_mul_cancel₀ (prod_factorial_ne_zero hT), one_mul]
  ext E
  rw [coeff_trunc]
  by_cases hE : IsReducedExp p E
  swap
  · rw [if_neg hE, coeff_Gform_of_not (fun h => hE (mem_redExps.1 h))]
  rw [if_pos hE]
  have hE' : E ∈ redExps p := mem_redExps.2 hE
  rw [coeff_Gform _ hE', MvPolynomial.coeff_mul]
  have hR : ∀ x ∈ antidiagonal E, (MvPolynomial.map (Int.castRingHom (ZMod p)) (detX p) ^ t).coeff x.1 *
      (Gform p (d * p)).coeff x.2 = (((detX p ^ t).coeff x.1 * k x.2 : ℤ) : ZMod p) := by
    intro x hx
    have hx2 : x.2 ∈ redExps p := redExps_of_le hE' (by
      rw [HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self)
    rw [← map_pow, MvPolynomial.coeff_map, coeff_Gform _ hx2, ← hkZ _ hx2, Int.cast_mul]
    rfl
  rw [sum_congr rfl hR, ← Int.cast_sum]
  have hcoef : (detX p ^ (d * p + t)).coeff E =
      (p : ℤ) ^ B0 * ∑ x ∈ antidiagonal E, (detX p ^ t).coeff x.1 * k x.2 := by
    rw [pow_add, mul_comm, MvPolynomial.coeff_mul, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ∈ redExps p := redExps_of_le hE' (by
      rw [HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self)
    rw [hkT _ hx2]; ring
  rw [gN, G_tabOf, hcoef, B_dp_add hdt, ← hB0, show (∏ w, ((E w)! : ℤ)) * ((p : ℤ) ^ B0 *
      ∑ x ∈ antidiagonal E, (detX p ^ t).coeff x.1 * k x.2) = (p : ℤ) ^ B0 * ((∏ w, ((E w)! : ℤ)) *
      ∑ x ∈ antidiagonal E, (detX p ^ t).coeff x.1 * k x.2) by ring, Int.mul_ediv_cancel_left _ hpB,
    Int.cast_mul, Int.cast_prod]
  simp only [Int.cast_natCast]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (prod_factorial_ne_zero hE'), one_mul]

end GformAdd

/-! ## `Φ(det Y) = ∑_e y_e` -/

section PhiDet

lemma detX_rot (g : Fin p) : rename (rotY g) (detX p) = detX p := by
  rw [detX, AlgHom.map_det]
  have : (rename (rotY g)).mapMatrix (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ) =
      (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).submatrix (Equiv.addRight g) (Equiv.addRight g) := by
    refine Matrix.ext fun i j => ?_
    simp [rotY]
  rw [this, Matrix.det_submatrix_equiv_self]

lemma invR_detY : InvR (rename Sum.inl (MvPolynomial.map (Int.castRingHom (ZMod p)) (detX p)) :
    MvPolynomial (Vt p) (ZMod p)) := fun g => by
  rw [← rename_inl_rotY, ← map_rename, detX_rot]

lemma permExp_addRight (c : Fin p) :
    Finsupp.mapDomain Sum.inl (permExp (Equiv.addRight c)) =
      unpsi (Finsupp.single (Sum.inl (-c)) 1 : Fin p ⊕ Unit →₀ ℕ) := by
  classical
  ext v
  rcases v with ⟨a, b⟩ | u
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, AlonTarsiConstants.permExp_apply]
    have hr : (unpsi (Finsupp.single (Sum.inl (-c)) 1 : Fin p ⊕ Unit →₀ ℕ)) (Sum.inl (a, b)) =
        (Finsupp.single (Sum.inl (-c)) 1 : Fin p ⊕ Unit →₀ ℕ) (Sum.inl (b - a)) := rfl
    have this : (b + c = a) ↔ (-c = b - a) := by
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [eq_sub_iff_add_eq] at h; rw [← h]; abel
    rw [hr, Finsupp.single_apply]
    by_cases h : b + c = a
    · rw [if_pos (show (Equiv.addRight c) b = a from h),
        if_pos (show (Sum.inl (-c) : Fin p ⊕ Unit) = Sum.inl (b - a) from congrArg _ (this.1 h))]
    · rw [if_neg (show ¬ (Equiv.addRight c) b = a from h),
        if_neg (fun h' => h (this.2 (Sum.inl_injective h')))]
  · rw [mapDomain_inl_apply_inr]
    simp [unpsi]

lemma exists_addRight_of_eq {σ : Equiv.Perm (Fin p)} {μ : Fin p ⊕ Unit →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl (permExp σ) = unpsi μ) : σ = Equiv.addRight (σ 0) := by
  have hval : ∀ a b : Fin p, (if σ b = a then 1 else 0 : ℕ) = μ (Sum.inl (b - a)) := fun a b => by
    have := congrArg (fun f : Vt p →₀ ℕ => f (Sum.inl (a, b))) h
    simp only [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, AlonTarsiConstants.permExp_apply] at this
    rw [this]; simp [unpsi]
  ext b
  have h1 := hval (σ b) b
  rw [if_pos rfl] at h1
  have h2 := hval (σ b - b) 0
  rw [show (0 : Fin p) - (σ b - b) = b - σ b by abel, ← h1] at h2
  have h3 : σ 0 = σ b - b := by
    by_contra hc; rw [if_neg hc] at h2; exact absurd h2 (by norm_num)
  simp only [Equiv.coe_addRight]
  rw [h3]; abel_nf

/-- **`Φ(det Y) = ∑_e y_e`** for odd `p`. -/
theorem PhiM_detY (hp2 : p ≠ 2) :
    PhiM (rename Sum.inl (MvPolynomial.map (Int.castRingHom (ZMod p)) (detX p))) =
      ∑ e : Fin p, (X (Sum.inl e) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  ext μ
  rw [coeff_PhiM, AlonTarsiConstants.detX_eq, map_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.map_monomial, rename_monomial, coeff_monomial, coeff_X']
  set f : Equiv.Perm (Fin p) → ZMod p := fun σ =>
    if Finsupp.mapDomain Sum.inl (permExp σ) = unpsi μ then (Int.castRingHom (ZMod p)) (sgn σ) else 0 with hf
  have hsub : ∑ σ : Equiv.Perm (Fin p), f σ = ∑ σ ∈ univ.image (fun c : Fin p => Equiv.addRight c), f σ := by
    refine (sum_subset (subset_univ _) fun σ _ hσ => ?_).symm
    rw [hf]; dsimp only
    rw [if_neg]
    intro h
    exact hσ (mem_image.2 ⟨σ 0, mem_univ _, (exists_addRight_of_eq h).symm⟩)
  rw [hsub, sum_image (fun a _ b _ hab => by
    have := congrArg (fun e : Equiv.Perm (Fin p) => e 0) hab
    simpa using this)]
  refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun c => ?_
  rw [hf]; dsimp only
  rw [permExp_addRight]
  simp only [sgn, sign_addRight_of_odd hodd, Units.val_one, map_one, Equiv.neg_apply]
  by_cases hc : Finsupp.single (Sum.inl (-c)) 1 = μ
  · rw [if_pos (by rw [hc]), if_pos hc]
  · rw [if_neg (fun h => hc (unpsi_injective h)), if_neg hc]

end PhiDet

/-! ## `Φ` and the truncation -/

section PhiTrunc

lemma isReducedExp_mapDomain_iff {α β : Type*} {f : α → β} (hf : Function.Injective f) (a : α →₀ ℕ) :
    IsReducedExp p (Finsupp.mapDomain f a) ↔ IsReducedExp p a := by
  classical
  constructor
  · intro h i; have := h (f i); rwa [Finsupp.mapDomain_apply_of_injective hf] at this
  · intro h y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hy; rw [Finsupp.mapDomain_apply_of_injective hf]; exact h i
    · rw [Finsupp.mapDomain_notin_range _ _ hy]; exact hp.out.pos

lemma rename_trunc {α β : Type*} {f : α → β} (hf : Function.Injective f) (F : MvPolynomial α (ZMod p)) :
    rename f (trunc p F) = trunc p (rename f F) := by
  classical
  ext N
  rw [coeff_trunc]
  by_cases h : ∃ a, Finsupp.mapDomain f a = N
  · obtain ⟨a, rfl⟩ := h
    rw [coeff_rename_mapDomain _ hf, coeff_rename_mapDomain _ hf, coeff_trunc, isReducedExp_mapDomain_iff hf]
  · push Not at h
    rw [coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (h u), coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (h u),
      ite_self]

lemma isReducedExp_unpsi_iff (μ : Fin p ⊕ Unit →₀ ℕ) : IsReducedExp p (unpsi μ) ↔ IsReducedExp p μ := by
  constructor
  · intro h v
    rcases v with e | u
    · have := h (Sum.inl (0, e)); simpa [unpsi] using this
    · have := h (Sum.inr u); simpa [unpsi] using this
  · intro h v
    rcases v with w | u
    · simpa [unpsi] using h (Sum.inl (w.2 - w.1))
    · simpa [unpsi] using h (Sum.inr u)

lemma PhiM_trunc (F : MvPolynomial (Vt p) (ZMod p)) : PhiM (trunc p F) = trunc p (PhiM F) := by
  classical
  ext μ
  rw [coeff_PhiM, coeff_trunc, coeff_trunc, coeff_PhiM, if_congr (isReducedExp_unpsi_iff μ) rfl rfl]

end PhiTrunc

/-! ## Corollary 3.16 (a) -/

/-- **Corollary 3.16 (a).** For `d + t ≤ b` and odd `p`, `H_(dp+t) = X_0^t H_dp` in the truncated ring of the seed
variables, `X_0 = ∑_j x_j`. -/
theorem H_add (hp2 : p ≠ 2) {d t : ℕ} (hdt : d + t ≤ p - 1) :
    H p (d * p + t) = trunc p ((∑ j : Fin p, (X j : MvPolynomial (Fin p) (ZMod p))) ^ t * H p (d * p)) := by
  apply rename_injective (Sum.inl : Fin p → Fin p ⊕ Unit) Sum.inl_injective
  rw [← PhiM_rename_Gform, Gform_add hdt, rename_trunc Sum.inl_injective, PhiM_trunc,
    map_mul (rename (Sum.inl : Fin p × Fin p → Vt p)), map_pow (rename (Sum.inl : Fin p × Fin p → Vt p)),
    PhiM_mul (invR_detY.pow t).invC (invR_rename_inl_Gform _).invC, PhiM_pow invR_detY, PhiM_detY hp2,
    PhiM_rename_Gform, rename_trunc Sum.inl_injective, map_mul (rename (Sum.inl : Fin p → Fin p ⊕ Unit)),
    map_pow (rename (Sum.inl : Fin p → Fin p ⊕ Unit)), map_sum]
  simp only [rename_X]

end AlonTarsiFourP
