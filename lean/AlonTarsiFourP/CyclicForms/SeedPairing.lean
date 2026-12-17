/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.KernelBasis

/-!
# The pairing of `𝒫_l(A)` on the seeds supported on `{0, ..., d}` (first part of Lemma 3.12)

On the seeds `x_0, ..., x_d` the moment series is `A(u) = ∑_j x_j E(ju)` with `E(u) = ∑_{k ≤ b} u^k/k!`, and
`A ≡ f(E(u))` modulo `u^p` for `f(z) = ∑_j x_j z^j`, since `E(u)^j ≡ E(ju)` (`Epoly_pow_coeff`). By Lemma 3.4 (c),
(b) and Lemma 3.5 with `z_i = E(u_i)` (`seedPairing`):
`(∏_i l_i) [x^(b𝟙)] φ 𝒫_l(A) = ∑_m Ψ_m ∏_i m_i^(b - l_i)/(b - l_i)!` with
`Ψ(z) = (-1)^q Δ(z) φ(h(z)) ∏_i z_i` and `∏_k (z_k - t) = ∑_r h_r(z) t^r`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The truncated exponential -/

section Exp

variable (p) in
/-- `E(u) = ∑_{k < p} u^k / k!`. -/
noncomputable def Epoly : Polynomial (ZMod p) :=
  ∑ k ∈ range p, Polynomial.C ((k ! : ZMod p)⁻¹) * Polynomial.X ^ k

lemma Epoly_coeff (n : ℕ) : (Epoly p).coeff n = if n < p then ((n ! : ℕ) : ZMod p)⁻¹ else 0 := by
  classical
  rw [Epoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single n (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd (mem_range.2 h) h'), if_pos rfl]
  · refine sum_eq_zero fun b hb => if_neg ?_
    intro h'
    exact h (h' ▸ mem_range.1 hb)

lemma binom_factorial_identity {n : ℕ} (hn : n < p) (j : ZMod p) :
    (j + 1) ^ n * ((n ! : ℕ) : ZMod p)⁻¹ =
      ∑ a ∈ range (n + 1), j ^ a * ((a ! : ℕ) : ZMod p)⁻¹ * (((n - a) ! : ℕ) : ZMod p)⁻¹ := by
  rw [add_pow, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
  have h1 := Nat.choose_mul_factorial_mul_factorial ha'
  have hf : ∀ k, k ≤ n → ((k ! : ℕ) : ZMod p) ≠ 0 := fun k hk => factorial_ne_zero_zmod (by omega)
  have h2 : ((n.choose a : ℕ) : ZMod p) = ((n ! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p)⁻¹ *
      (((n - a) ! : ℕ) : ZMod p)⁻¹ := by
    rw [← h1]; push_cast
    field_simp [hf a ha', hf (n - a) (by omega)]
  rw [one_pow, mul_one, h2]
  field_simp [hf n le_rfl]

lemma Epoly_pow_coeff (j : ℕ) {n : ℕ} (hn : n < p) :
    (Epoly p ^ j).coeff n = (j : ZMod p) ^ n * ((n ! : ℕ) : ZMod p)⁻¹ := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [if_neg (by omega), Nat.cast_zero, zero_pow (by omega), zero_mul]
  | succ j ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [binom_factorial_identity hn]
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [ih (by omega), Epoly_coeff, if_pos (by omega)]

lemma derivative_Epoly :
    Polynomial.derivative (Epoly p) = Epoly p - Polynomial.C ((((p - 1) ! : ℕ) : ZMod p)⁻¹) *
      Polynomial.X ^ (p - 1) := by
  have hp1 := hp.out.one_lt
  ext n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Epoly_coeff,
    Epoly_coeff]
  by_cases hn : n + 1 < p
  · rw [if_pos hn, if_pos (by omega), if_neg (by omega), sub_zero]
    have hf : (((n + 1) ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod hn
    rw [Nat.factorial_succ] at hf ⊢
    push_cast at hf ⊢
    have hf1 : ((n : ZMod p) + 1) ≠ 0 := left_ne_zero_of_mul hf
    field_simp
  · rw [if_neg hn]
    by_cases hn2 : n = p - 1
    · rw [if_pos hn2, if_pos (by omega), hn2]; ring
    · rw [if_neg hn2, if_neg (by omega)]; ring

end Exp

/-! ## The series `f(E(u))` and the seed moment series on `{0, ..., d}` -/

section Series

variable {d : ℕ}

variable (p d) in
/-- `E(u)` with coefficients in the polynomial ring of the seeds `x_0, ..., x_d`. -/
noncomputable def Ehat : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
  (Epoly p).map (algebraMap (ZMod p) (MvPolynomial (Fin (d + 1)) (ZMod p)))

variable (p d) in
/-- `f(E(u)) = ∑_j x_j E(u)^j`. -/
noncomputable def seedLift : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p)) := (liftSeries p d).comp (Ehat p d)

lemma seedLift_eq : seedLift p d = ∑ j : Fin (d + 1), Polynomial.C (X j) * Ehat p d ^ (j : ℕ) := by
  rw [seedLift, liftSeries, ← Polynomial.coe_compRingHom_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_compRingHom_apply, Polynomial.C_mul_comp, Polynomial.X_pow_comp]

lemma seedLift_coeff (n : ℕ) :
    (seedLift p d).coeff n = ∑ j : Fin (d + 1), C ((Epoly p ^ (j : ℕ)).coeff n) * X j := by
  rw [seedLift_eq, Polynomial.finset_sum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Ehat, ← Polynomial.map_pow, Polynomial.coeff_map, MvPolynomial.algebraMap_eq,
    mul_comm]

lemma seedLift_coeff_lt {n : ℕ} (hn : n < p) :
    (seedLift p d).coeff n = ∑ j : Fin (d + 1), C (((j : ℕ) : ZMod p) ^ n * ((n ! : ℕ) : ZMod p)⁻¹) * X j := by
  rw [seedLift_coeff]
  exact sum_congr rfl fun j _ => by rw [Epoly_pow_coeff _ hn]

lemma rho_momentY (hd : d + 1 ≤ p) (n : ℕ) :
    rho p d (momentY p n) = ∑ j : Fin (d + 1), C (((j : ℕ) : ZMod p) ^ n * ((n ! : ℕ) : ZMod p)⁻¹) * X j := by
  classical
  rw [momentY, momentX, map_mul, map_sum, mul_sum]
  have h : ∀ i : Fin p, rho p d (C (((i : ℕ) : ZMod p) ^ n) * X i) =
      if (i : ℕ) ≤ d then C (((i : ℕ) : ZMod p) ^ n) * rho p d (X i) else 0 := by
    intro i
    split_ifs with h1
    · rw [map_mul, rho, algHom_C, MvPolynomial.algebraMap_eq]
    · rw [map_mul, rho, aeval_X, dif_neg (by omega), mul_zero]
  simp only [h, mul_ite, mul_zero]
  rw [← sum_filter, filter_le_eq_map hd, sum_map]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.castLEEmb_apply, Fin.coe_castLE, rho, aeval_X, j.2, dif_pos, algHom_C,
    MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← map_mul, mul_comm (((n ! : ℕ) : ZMod p)⁻¹)]

variable (p d) in
/-- The seed moment series on the seeds supported on `{0, ..., d}`. -/
noncomputable def seedSeriesD : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
  (seedMomentSeries p).map (rho p d).toRingHom

lemma seedSeriesD_coeff (hd : d + 1 ≤ p) (n : ℕ) :
    (seedSeriesD p d).coeff n = if n < p then (seedLift p d).coeff n else 0 := by
  classical
  rw [seedSeriesD, Polynomial.coeff_map, seedMomentSeries, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single (⟨n, h⟩ : Fin p) (fun b _ hb => if_neg (fun h' => hb (Fin.ext h'.symm))) (by simp),
      if_pos rfl, seedLift_coeff_lt h]
    exact rho_momentY hd n
  · rw [sum_eq_zero, map_zero]
    intro b _
    rw [if_neg]
    intro h'
    exact h (h' ▸ b.2)

lemma mem_aug_of_linear (c : Fin (d + 1) → ZMod p) :
    mkT (Fin (d + 1)) p (∑ j : Fin (d + 1), C (c j) * X j) ∈ augIdeal (Fin (d + 1)) p := by
  rw [map_sum]
  exact Ideal.sum_mem _ fun j _ => by
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma seedLift_nilp : NilpHyp p (augIdeal (Fin (d + 1)) p) ((seedLift p d).map (mkT (Fin (d + 1)) p)) :=
  ⟨fun x hx => pow_eq_zero_of_mem_augIdeal hx, fun n => by
    rw [Polynomial.coeff_map, seedLift_coeff]; exact mem_aug_of_linear _⟩

lemma seedSeriesD_nilp (hd : d + 1 ≤ p) :
    NilpHyp p (augIdeal (Fin (d + 1)) p) ((seedSeriesD p d).map (mkT (Fin (d + 1)) p)) :=
  ⟨fun x hx => pow_eq_zero_of_mem_augIdeal hx, fun n => by
    rw [Polynomial.coeff_map, seedSeriesD_coeff hd]
    split_ifs
    · rw [seedLift_coeff]; exact mem_aug_of_linear _
    · rw [map_zero]; exact Ideal.zero_mem _⟩

/-- Lemma 3.4 (c): on the seeds supported on `{0, ..., d}`, `𝒫_l(A) = 𝒫_l(f(E(u)))`. -/
lemma Pprod_seedSeriesD (hd : d + 1 ≤ p) (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    Pprod p l ((seedSeriesD p d).map (mkT (Fin (d + 1)) p)) =
      Pprod p l ((seedLift p d).map (mkT (Fin (d + 1)) p)) := by
  refine nilpotentC p hp.out _ _ _ _ (seedSeriesD_nilp hd) seedLift_nilp (fun n hn => ?_) d l hl
  rw [Polynomial.coeff_map, Polynomial.coeff_map, seedSeriesD_coeff hd, if_pos hn]

end Series

/-! ## Evaluation at `z_i = E(u_i)` -/

section Eval

variable {d : ℕ}

variable (p) in
/-- `E(u_i)` in `𝔽_p[u]`. -/
noncomputable def Eu (i : Fin d) : MvPolynomial (Fin d) (ZMod p) := Polynomial.aeval (X i) (Epoly p)

variable (p) in
/-- `E'(u_i)` in `𝔽_p[u]`. -/
noncomputable def EDu (i : Fin d) : MvPolynomial (Fin d) (ZMod p) :=
  Polynomial.aeval (X i) (Polynomial.derivative (Epoly p))

lemma coeff_aeval_X_single {k : ℕ} (f : Polynomial (ZMod p)) (i : Fin k) (e : Fin k →₀ ℕ) :
    (Polynomial.aeval (X i : MvPolynomial (Fin k) (ZMod p)) f).coeff e =
      if ∀ t, t ≠ i → e t = 0 then f.coeff (e i) else 0 := by
  classical
  have h := coeff_prod_aeval_X (S := ZMod p) (fun t : Fin k => if t = i then f else 1) e
  have h1 : ∏ t : Fin k, Polynomial.aeval (X t : MvPolynomial (Fin k) (ZMod p)) (if t = i then f else 1) =
      Polynomial.aeval (X i : MvPolynomial (Fin k) (ZMod p)) f := by
    rw [prod_eq_single i (fun t _ ht => by rw [if_neg ht, map_one]) (by simp), if_pos rfl]
  rw [h1] at h
  rw [h, Fintype.prod_eq_mul_prod_compl i, if_pos rfl]
  split_ifs with he
  · rw [prod_eq_one, mul_one]
    intro t ht
    have ht' : t ≠ i := by simpa using ht
    rw [if_neg ht', he t ht', Polynomial.coeff_one_zero]
  · push Not at he
    obtain ⟨t, ht, het⟩ := he
    rw [prod_eq_zero (i := t) (by simpa using ht) (by rw [if_neg ht, Polynomial.coeff_one, if_neg het]),
      mul_zero]

lemma Eu_ne_zero (i : Fin d) : Eu p i ≠ 0 := by
  intro h
  have := congrArg (fun F : MvPolynomial (Fin d) (ZMod p) => F.coeff 0) h
  simp only [Eu, coeff_aeval_X_single, Finsupp.coe_zero, Pi.zero_apply, implies_true, if_true, Epoly_coeff,
    if_pos hp.out.pos, Nat.factorial_zero, Nat.cast_one, inv_one, MvPolynomial.coeff_zero] at this
  exact one_ne_zero this

lemma Eu_sub_ne_zero {i j : Fin d} (hij : i ≠ j) : Eu p j - Eu p i ≠ 0 := by
  classical
  intro h
  have := congrArg (fun F : MvPolynomial (Fin d) (ZMod p) => F.coeff (Finsupp.single j 1)) h
  simp only [MvPolynomial.coeff_sub, Eu, coeff_aeval_X_single, MvPolynomial.coeff_zero] at this
  rw [if_pos (fun t ht => Finsupp.single_eq_of_ne ht), if_neg (fun hh => by
    have := hh j (Ne.symm hij); simp at this), Finsupp.single_eq_same, Epoly_coeff, if_pos hp.out.one_lt,
    sub_zero] at this
  simp at this

lemma vdm_Eu_ne_zero : vdm (fun i : Fin d => Eu p i) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
    Eu_sub_ne_zero (ne_of_lt (Finset.mem_Ioi.1 hj))

lemma eval₂_Ehat (c : KU p d) :
    Polynomial.eval₂ (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) (C c) (Ehat p d) =
      C (Polynomial.aeval c (Epoly p)) := by
  rw [Ehat, Polynomial.eval₂_map, Polynomial.aeval_def]
  have : (MvPolynomial.map (algebraMap (ZMod p) (KU p d))).comp
      (algebraMap (ZMod p) (MvPolynomial (Fin (d + 1)) (ZMod p))) =
      (C : KU p d →+* MvPolynomial (Fin (d + 1)) (KU p d)).comp (algebraMap (ZMod p) (KU p d)) :=
    RingHom.ext_zmod _ _
  rw [this, ← Polynomial.hom_eval₂]

lemma eval₂_derivative_Ehat (c : KU p d) :
    Polynomial.eval₂ (MvPolynomial.map (algebraMap (ZMod p) (KU p d))) (C c) (Polynomial.derivative (Ehat p d)) =
      C (Polynomial.aeval c (Polynomial.derivative (Epoly p))) := by
  rw [Ehat, Polynomial.derivative_map, Polynomial.eval₂_map, Polynomial.aeval_def]
  have : (MvPolynomial.map (algebraMap (ZMod p) (KU p d))).comp
      (algebraMap (ZMod p) (MvPolynomial (Fin (d + 1)) (ZMod p))) =
      (C : KU p d →+* MvPolynomial (Fin (d + 1)) (KU p d)).comp (algebraMap (ZMod p) (KU p d)) :=
    RingHom.ext_zmod _ _
  rw [this, ← Polynomial.hom_eval₂]

variable (p d) in
/-- `∏_i 𝒩(u_i)` for `f(E(u))`. -/
noncomputable def seedProd : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
  ∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) (ZMod p)))
    (calN p (seedLift p d))

lemma zK_eq (i : Fin d) : Polynomial.aeval (cK (p := p) i) (Epoly p) =
    algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (Eu p i) := by
  rw [cK, Polynomial.aeval_algebraMap_apply]; rfl

lemma zDK_eq (i : Fin d) : Polynomial.aeval (cK (p := p) i) (Polynomial.derivative (Epoly p)) =
    algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (EDu p i) := by
  rw [cK, Polynomial.aeval_algebraMap_apply]; rfl

lemma psiK_seedProd :
    psiK (seedProd p d) = C (∏ i : Fin d, Polynomial.aeval (cK (p := p) i) (Polynomial.derivative (Epoly p))) *
      ∏ i : Fin d, (ellK (Polynomial.aeval (cK (p := p) i) (Epoly p)) ^ (p - 1) *
        ellDK (Polynomial.aeval (cK (p := p) i) (Epoly p))) := by
  rw [seedProd, map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [psiK_aeval, calN, Polynomial.eval₂_mul, Polynomial.eval₂_pow, seedLift, Polynomial.derivative_comp,
    Polynomial.eval₂_mul, Polynomial.eval₂_comp, Polynomial.eval₂_comp, eval₂_Ehat, eval₂_derivative_Ehat,
    eval₂_liftSeries, eval₂_derivative_liftSeries]
  ring

/-- The pairing on the lifted product for `f(E(u))`:
`λ_φ(∏_i 𝒩(u_i)) = ∏_i E'(u_i) (-1)^q Δ(E(u))^(p+1) φ(h(E(u)))`. -/
lemma lamY_seedProd (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) :
    lamY phi (seedProd p d) = (∏ i, EDu p i) * ((-1) ^ (d + 1).choose 2 *
      vdm (fun i : Fin d => Eu p i) ^ (p + 1) *
      aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => Eu p i)).coeff (r : ℕ)) phi) := by
  have : CharP (KU p d) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (KU p d)).injective p
  apply cK_injective
  rw [← coeff_top_psiK, psiK_seedProd, mul_left_comm, coeff_C_mul]
  have hz : ∀ i, Polynomial.aeval (cK (p := p) (d := d) i) (Epoly p) ≠ 0 := fun i => by
    rw [zK_eq, ← map_zero (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d))]
    exact cK_injective.ne (Eu_ne_zero i)
  have hvz : vdm (fun i => Polynomial.aeval (cK (p := p) (d := d) i) (Epoly p)) =
      algebraMap _ (KU p d) (vdm (fun i : Fin d => Eu p i)) := by
    rw [vdm_map]; simp only [zK_eq]
  have hv : vdm (fun i => Polynomial.aeval (cK (p := p) (d := d) i) (Epoly p)) ≠ 0 := by
    rw [hvz, ← map_zero (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d))]
    exact cK_injective.ne vdm_Eu_ne_zero
  rw [coeff_top_interp_closed _ hz hv hd (hphi.map _)]
  have hh : hPoly (fun i => Polynomial.aeval (cK (p := p) (d := d) i) (Epoly p)) =
      (hPoly (fun i : Fin d => Eu p i)).map (algebraMap _ (KU p d)) := by
    simp only [hPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, zK_eq]
  rw [hh, hvz, map_mul, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_prod]
  simp only [zDK_eq]
  congr 2
  rw [eval_map]
  have := comp_aeval_apply (R := ZMod p) (fun r : Fin (d + 1) =>
      (hPoly (fun i : Fin d => Eu p i)).coeff (r : ℕ))
    (IsScalarTower.toAlgHom (ZMod p) (MvPolynomial (Fin d) (ZMod p)) (KU p d)) phi
  simp only [IsScalarTower.coe_toAlgHom'] at this
  rw [this, aeval_def]
  simp only [Polynomial.coeff_map]

end Eval

/-! ## Polynomials whose monomials are high in some variable -/

section High

variable {k : ℕ}

/-- Every monomial of `A` has an exponent at least `N`. -/
def HighAt (N : ℕ) (A : MvPolynomial (Fin k) (ZMod p)) : Prop := ∀ m ∈ A.support, ∃ i, N ≤ m i

lemma HighAt.coeff_mul_eq_zero {N : ℕ} {A : MvPolynomial (Fin k) (ZMod p)} (hA : HighAt N A)
    (G : MvPolynomial (Fin k) (ZMod p)) {ν : Fin k →₀ ℕ} (hν : ∀ i, ν i < N) : (A * G).coeff ν = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  by_cases h : A.coeff x.1 = 0
  · rw [h, zero_mul]
  obtain ⟨i, hi⟩ := hA _ (MvPolynomial.mem_support_iff.2 h)
  have := congrArg (fun f : Fin k →₀ ℕ => f i) (mem_antidiagonal.1 hx)
  simp only [Finsupp.add_apply] at this
  have := hν i
  omega

lemma HighAt.mul {N : ℕ} {A : MvPolynomial (Fin k) (ZMod p)} (hA : HighAt N A) (G : MvPolynomial (Fin k) (ZMod p)) :
    HighAt N (G * A) := by
  classical
  intro m hm
  obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul G A hm)
  obtain ⟨i, hi⟩ := hA b hb
  exact ⟨i, by simp only [Finsupp.add_apply]; omega⟩

lemma HighAt.add {N : ℕ} {A B : MvPolynomial (Fin k) (ZMod p)} (hA : HighAt N A) (hB : HighAt N B) :
    HighAt N (A + B) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hA m h
  · exact hB m h

lemma HighAt.mono {N N' : ℕ} {A : MvPolynomial (Fin k) (ZMod p)} (hA : HighAt N A) (h : N' ≤ N) : HighAt N' A :=
  fun m hm => by obtain ⟨i, hi⟩ := hA m hm; exact ⟨i, by omega⟩

lemma highAt_zero (N : ℕ) : HighAt N (0 : MvPolynomial (Fin k) (ZMod p)) := fun m hm => by simp at hm

lemma highAt_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin k) (ZMod p))
    (h : ∀ i ∈ s, HighAt N (f i)) : HighAt N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact highAt_zero N
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma highAt_of_mem_span (N : ℕ) {A : MvPolynomial (Fin k) (ZMod p)}
    (hA : A ∈ Ideal.span (Set.range fun i : Fin k => (X i : MvPolynomial (Fin k) (ZMod p)) ^ N)) :
    HighAt N A := by
  classical
  refine Submodule.span_induction ?_ (highAt_zero N) (fun _ _ _ _ h1 h2 => h1.add h2) (fun r x _ hx => ?_) hA
  · rintro _ ⟨i, rfl⟩ m hm
    simp only at hm
    rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, mem_singleton] at hm
    exact ⟨i, by rw [hm, Finsupp.single_eq_same]⟩
  · rw [smul_eq_mul]; exact hx.mul r

lemma highAt_expand (F : MvPolynomial (Fin k) (ZMod p)) (hF : constantCoeff F = 0) :
    HighAt p (expand p F) := by
  classical
  conv => arg 2; rw [F.as_sum]
  rw [map_sum]
  refine highAt_sum _ _ fun m hm => ?_
  rw [expand_monomial]
  intro m' hm'
  rw [support_monomial, if_neg (MvPolynomial.mem_support_iff.1 hm), mem_singleton] at hm'
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff, ← constantCoeff_eq] at hm
    exact hm hF
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
  refine ⟨i, ?_⟩
  rw [hm', Finsupp.smul_apply, smul_eq_mul]
  have : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 hi
  nlinarith

lemma highAt_pow_sub_one (F : MvPolynomial (Fin k) (ZMod p)) (hF : constantCoeff F = 1) :
    HighAt p (F ^ p - 1) := by
  have h := highAt_expand (F - 1) (by rw [map_sub, hF, map_one, sub_self])
  rwa [map_sub, map_one, expand_zmod] at h

end High

/-! ## The quotient `Δ(E(u))/Δ(u)` -/

section Theta

variable {d : ℕ}

lemma X_sub_X_dvd_Eu (i j : Fin d) :
    (X j - X i : MvPolynomial (Fin d) (ZMod p)) ∣ Eu p j - Eu p i := by
  have := Polynomial.sub_dvd_eval_sub (X j : MvPolynomial (Fin d) (ZMod p)) (X i)
    ((Epoly p).map (algebraMap (ZMod p) (MvPolynomial (Fin d) (ZMod p))))
  simpa [Eu, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

variable (p) in
/-- The divided difference `(E(u_j) - E(u_i))/(u_j - u_i)`. -/
noncomputable def ddE (i j : Fin d) : MvPolynomial (Fin d) (ZMod p) := Classical.choose (X_sub_X_dvd_Eu (p := p) i j)

lemma ddE_spec (i j : Fin d) : Eu p j - Eu p i = (X j - X i) * ddE p i j :=
  Classical.choose_spec (X_sub_X_dvd_Eu (p := p) i j)

lemma constantCoeff_ddE {i j : Fin d} (hij : i ≠ j) : constantCoeff (ddE p i j) = 1 := by
  classical
  have h := congrArg (fun F : MvPolynomial (Fin d) (ZMod p) => F.coeff (Finsupp.single j 1)) (ddE_spec (p := p) i j)
  simp only [MvPolynomial.coeff_sub, sub_mul, Eu, coeff_aeval_X_single] at h
  rw [if_pos (fun t ht => Finsupp.single_eq_of_ne ht), if_neg (fun hh => by
    have := hh j (Ne.symm hij); simp at this), Finsupp.single_eq_same, Epoly_coeff, if_pos hp.out.one_lt,
    sub_zero, coeff_X_mul', coeff_X_mul', if_pos (by simp), if_neg (by simp [hij]), sub_zero,
    tsub_self] at h
  simp only [Nat.factorial_one, Nat.cast_one, inv_one] at h
  rw [constantCoeff_eq]
  exact h.symm

variable (p d) in
/-- `ϑ(u) = Δ(E(u))/Δ(u)`. -/
noncomputable def theta : MvPolynomial (Fin d) (ZMod p) := ∏ i : Fin d, ∏ j ∈ Ioi i, ddE p i j

lemma vdm_Eu_eq : vdm (fun i : Fin d => Eu p i) =
    vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) * theta p d := by
  rw [vdm, vdm, theta, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => ddE_spec i j

lemma constantCoeff_theta : constantCoeff (theta p d) = 1 := by
  rw [theta, map_prod]
  exact prod_eq_one fun i _ => by
    rw [map_prod]; exact prod_eq_one fun j hj => constantCoeff_ddE (ne_of_lt (Finset.mem_Ioi.1 hj))

end Theta

/-! ## The pairing on the seeds -/

section Main

variable {d : ℕ}

lemma map_seedProd :
    MvPolynomial.map (mkT (Fin (d + 1)) p) (seedProd p d) =
      ∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (TruncRing (Fin (d + 1)) p))
        (calN p ((seedLift p d).map (mkT (Fin (d + 1)) p))) := by
  rw [seedProd, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_aeval_X, ← calN_map]

/-- The coefficient of `u^ν`, `ν_i < p`, in `Ψ(E(u_1), ..., E(u_d))` is `∑_m Ψ_m ∏_i m_i^(ν_i)/ν_i!`. -/
lemma coeff_aeval_Eu (Ψ : MvPolynomial (Fin d) (ZMod p)) {ν : Fin d →₀ ℕ} (hν : ∀ i, ν i < p) :
    (aeval (fun i => Eu p i) Ψ).coeff ν =
      ∑ m ∈ Ψ.support, Ψ.coeff m * ∏ i, (((m i : ℕ) : ZMod p) ^ (ν i) * (((ν i) ! : ℕ) : ZMod p)⁻¹) := by
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  congr 1
  have : ∏ i, Eu p i ^ m i = ∏ i, Polynomial.aeval (X i : MvPolynomial (Fin d) (ZMod p)) (Epoly p ^ m i) := by
    simp only [Eu, map_pow]
  rw [this, coeff_prod_aeval_X]
  exact prod_congr rfl fun i _ => Epoly_pow_coeff _ (hν i)

variable (p d) in
/-- `Ψ(z) = (-1)^q Δ(z) φ(h(z)) ∏_i z_i`. -/
noncomputable def PsiPoly (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) : MvPolynomial (Fin d) (ZMod p) :=
  (-1) ^ (d + 1).choose 2 * vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
    aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ))
      phi * ∏ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod p))

lemma aeval_Eu_Psi (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    aeval (fun i => Eu p i) (PsiPoly p d phi) = (-1) ^ (d + 1).choose 2 * vdm (fun i : Fin d => Eu p i) *
      aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => Eu p i)).coeff (r : ℕ)) phi * ∏ i, Eu p i := by
  rw [PsiPoly, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_prod]
  simp only [aeval_X]
  have hv := vdm_map (aeval (fun i => Eu p i) : MvPolynomial (Fin d) (ZMod p) →ₐ[ZMod p] _).toRingHom
    (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at hv
  rw [hv, comp_aeval_apply]
  congr 2
  have hh : hPoly (fun i : Fin d => Eu p i) =
      (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).map
        (aeval (fun i => Eu p i) : MvPolynomial (Fin d) (ZMod p) →ₐ[ZMod p] _).toRingHom := by
    simp only [hPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  rw [hh]
  congr 1
  congr 1
  funext r
  rw [Polynomial.coeff_map]
  rfl

lemma prod_EDu_sub_mem :
    (∏ i, EDu p i) - ∏ i : Fin d, Eu p i ∈
      Ideal.span (Set.range fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)) ^ (p - 1)) := by
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Ideal.Quotient.eq, EDu, Eu, ← map_sub, derivative_Epoly, sub_sub_cancel_left, map_neg, map_mul,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- **Lemma 3.12**, first form: on the seeds supported on `{0, ..., d}`, for `1 ≤ l_i ≤ b` and `φ` homogeneous
of degree `b - d`, `(∏_i l_i) [x^(b𝟙)] φ 𝒫_l(A) = ∑_m Ψ_m ∏_i m_i^(b - l_i)/(b - l_i)!` with
`Ψ(z) = (-1)^q Δ(z) φ(h(z)) ∏_i z_i`. -/
theorem seedPairing (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    (∏ i, (l i : ZMod p)) * lam0 phi (Pprod p l ((seedSeriesD p d).map (mkT (Fin (d + 1)) p))) =
      ∑ m ∈ (PsiPoly p d phi).support, (PsiPoly p d phi).coeff m *
        ∏ i, (((m i : ℕ) : ZMod p) ^ (p - 1 - l i) * (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹) := by
  have hp1 := hp.out.one_lt
  rw [Pprod_seedSeriesD (by omega) l hl]
  obtain ⟨Q, hQ⟩ := (nilpotentA p hp.out _ _ _ (seedLift_nilp (p := p) (d := d)) d).1
  have hb := (nilpotentB p hp.out _ _ _ (seedLift_nilp (p := p) (d := d)) d).1 l Q hl hQ
  have hlam : lamU phi (∏ i : Fin d, Polynomial.aeval (X i : MvPolynomial (Fin d) (TruncRing (Fin (d + 1)) p))
      (calN p ((seedLift p d).map (mkT (Fin (d + 1)) p)))) =
      vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) ^ p * lamU phi Q := by
    rw [hQ, vandermonde_eq_map (p := p), ← map_pow, lamU_map_mul]
  rw [← map_seedProd, lamU_map_mkT, lamY_seedProd hd hphi] at hlam
  have hreg := ((isRegular_vdm_X (S := ZMod p) d).pow p).left
  set φh := aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => Eu p i)).coeff (r : ℕ)) phi with hφh
  have hQl : lamU phi Q = (∏ i, EDu p i) * ((-1) ^ (d + 1).choose 2 * theta p d ^ p *
      vdm (fun i : Fin d => Eu p i) * φh) := by
    apply hreg
    dsimp only
    rw [← hlam, vdm_Eu_eq]
    ring
  rw [← lam0_algebraMap_mul, ← hb, ← coeff_lamU, hQl]
  set ν : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i with hν
  have hνb : ∀ i, ν i < p - 1 := fun i => by
    simp only [hν, Finsupp.coe_equivFunOnFinite_symm]; have := hl i; omega
  have hsplit : (∏ i, EDu p i) * ((-1) ^ (d + 1).choose 2 * theta p d ^ p * vdm (fun i : Fin d => Eu p i) * φh) =
      aeval (fun i => Eu p i) (PsiPoly p d phi) +
        ((∏ i, EDu p i) - ∏ i, Eu p i) * ((-1) ^ (d + 1).choose 2 * theta p d ^ p *
          vdm (fun i : Fin d => Eu p i) * φh) +
        (theta p d ^ p - 1) * ((∏ i, Eu p i) * ((-1) ^ (d + 1).choose 2 * vdm (fun i : Fin d => Eu p i) * φh)) := by
    rw [aeval_Eu_Psi, ← hφh]; ring
  rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
    (highAt_of_mem_span _ prod_EDu_sub_mem).coeff_mul_eq_zero _ hνb,
    ((highAt_pow_sub_one _ constantCoeff_theta).mono (by omega)).coeff_mul_eq_zero _ hνb, add_zero, add_zero,
    coeff_aeval_Eu _ (fun i => by have := hνb i; omega)]
  rfl

end Main

end AlonTarsiFourP
