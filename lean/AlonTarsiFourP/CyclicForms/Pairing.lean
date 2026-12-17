/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeedPairing

/-!
# Lemma 3.12 (pairing lemma)

**Lemma 3.12** (`pairingLemma`): on the seeds supported on `{0, ..., d}`, for `1 ≤ l_i ≤ b` and `φ` homogeneous of
degree `b - d`,
`[x_0^b ⋯ x_d^b] φ(x) 𝒫_l(A) = (-1)^C(d,2) ∏_i (l_i - 1)! (L_(l_1) ⊗ ⋯ ⊗ L_(l_d))(Δ(t) φ(e(t)))`,
with `L_r(t^a) = (-1)^a/(a+1)^r` (`Lfun`; this is `0` for `p ∣ a + 1` since `0⁻¹ = 0` in `ZMod p`) and
`e(t) = (1, e_1(t), ..., e_d(t))`.

## Proof

`seedPairing` gives the left side times `∏ l_i` as `∑_m Ψ_m ∏_i m_i^(b-l_i)/(b-l_i)!` with
`Ψ(z) = (-1)^q Δ(z) φ(h(z)) ∏ z_i`. With `v_i = -1/z_i` one has `(-1)^q Ψ(z) = z^(b𝟙) G(v)` for
`G = Δ(t) φ(e(t))` (`Psi_eq_revB`, checked in `𝔽_p(z)`), so `Ψ_m = ± G_(b𝟙 - m)`, and
`(-1)^a (b - a)^(b-l)/(b-l)! = -l! L_l(t^a)` for `a ≤ b - 1` (`scalar_identity`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Degree bounds -/

section Low

variable {k : ℕ}

/-- Every exponent of every monomial of `A` is at most `N`. -/
def LowAt (N : ℕ) (A : MvPolynomial (Fin k) (ZMod p)) : Prop := ∀ m ∈ A.support, ∀ i, m i ≤ N

lemma LowAt.mul {N M : ℕ} {A B : MvPolynomial (Fin k) (ZMod p)} (hA : LowAt N A) (hB : LowAt M B) :
    LowAt (N + M) (A * B) := by
  classical
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hm)
  have := hA a ha i
  have := hB b hb i
  simp only [Finsupp.add_apply]; omega

lemma LowAt.add {N : ℕ} {A B : MvPolynomial (Fin k) (ZMod p)} (hA : LowAt N A) (hB : LowAt N B) :
    LowAt N (A + B) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hA m h
  · exact hB m h

lemma lowAt_zero (N : ℕ) : LowAt N (0 : MvPolynomial (Fin k) (ZMod p)) := fun m hm => by simp at hm

lemma lowAt_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin k) (ZMod p))
    (h : ∀ i ∈ s, LowAt N (f i)) : LowAt N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact lowAt_zero N
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma lowAt_C (c : ZMod p) : LowAt 0 (C c : MvPolynomial (Fin k) (ZMod p)) := by
  classical
  intro m hm i
  rw [support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [mem_singleton] at hm; rw [hm]; rfl

lemma LowAt.pow {N : ℕ} {A : MvPolynomial (Fin k) (ZMod p)} (hA : LowAt N A) (n : ℕ) : LowAt (N * n) (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← C_1]; exact lowAt_C 1
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hA

lemma LowAt.mono {N N' : ℕ} {A : MvPolynomial (Fin k) (ZMod p)} (hA : LowAt N A) (h : N ≤ N') : LowAt N' A :=
  fun m hm i => (hA m hm i).trans h

lemma lowAt_vdm : LowAt (k - 1) (vdm (fun i : Fin k => (X i : MvPolynomial (Fin k) (ZMod p)))) := by
  intro m hm i
  obtain ⟨σ, rfl⟩ := mem_support_vdm (R := ZMod p) hm
  rw [permExpo_apply, one_mul]
  have := (σ.symm i).2
  omega

lemma lowAt_esymm (r : ℕ) : LowAt 1 (esymm (Fin k) (ZMod p) r) := by
  classical
  rw [esymm_eq_sum_monomial]
  refine lowAt_sum _ _ fun t _ => ?_
  intro m hm i
  rw [support_monomial, if_neg one_ne_zero, mem_singleton] at hm
  rw [hm, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq']
  split_ifs <;> omega

lemma lowAt_aeval_esymm {d : ℕ} {phi : MvPolynomial (Fin (d + 1)) (ZMod p)} {n : ℕ} (hphi : phi.IsHomogeneous n) :
    LowAt n (aeval (fun r : Fin (d + 1) => esymm (Fin k) (ZMod p) (r : ℕ)) phi) := by
  classical
  conv => arg 2; rw [phi.as_sum]
  rw [map_sum]
  refine lowAt_sum _ _ fun a ha => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq]
  have hdeg : ∑ r, a r = n := by
    have := hphi (MvPolynomial.mem_support_iff.1 ha)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  have h1 : LowAt (∑ r : Fin (d + 1), a r) (∏ r : Fin (d + 1), esymm (Fin k) (ZMod p) (r : ℕ) ^ a r) := by
    have : ∀ s : Finset (Fin (d + 1)),
        LowAt (∑ r ∈ s, a r) (∏ r ∈ s, esymm (Fin k) (ZMod p) (r : ℕ) ^ a r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [prod_empty, sum_empty, ← C_1]; exact lowAt_C 1
      | insert x s hx ih =>
        rw [prod_insert hx, sum_insert hx]
        have := ((lowAt_esymm (k := k) (p := p) (x : ℕ)).pow (a x))
        rw [one_mul] at this
        exact this.mul ih
    exact this univ
  have := (lowAt_C (k := k) (phi.coeff a)).mul h1
  rwa [zero_add, hdeg] at this

end Low

/-! ## The reversal `z^B G(-1/z)` -/

section Rev

variable {d : ℕ}

/-- `v_i = -1/u_i` in `𝔽_p(u)`. -/
noncomputable def vK (i : Fin d) : KU p d := -(cK (p := p) i)⁻¹

lemma cK_ne_zero (i : Fin d) : cK (p := p) i ≠ 0 := by
  rw [cK, ← map_zero (algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d))]
  exact cK_injective.ne (X_ne_zero i)

/-- `rev_B G = ∑_a (-1)^|a| G_a z^(B - a)`. -/
noncomputable def revB (B : Fin d →₀ ℕ) (G : MvPolynomial (Fin d) (ZMod p)) : MvPolynomial (Fin d) (ZMod p) :=
  ∑ a ∈ G.support, monomial (B - a) ((-1) ^ (∑ i, a i) * G.coeff a)

lemma algebraMap_monomial (m : Fin d →₀ ℕ) (c : ZMod p) :
    algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (monomial m c) =
      algebraMap (ZMod p) (KU p d) c * ∏ i, cK (p := p) i ^ m i := by
  rw [show monomial m c = C c * monomial m 1 by rw [C_mul_monomial, mul_one], map_mul, algebraMap_monomial_one,
    Finsupp.prod_fintype _ _ (by simp)]
  congr 1

lemma algebraMap_revB (B : Fin d →₀ ℕ) (G : MvPolynomial (Fin d) (ZMod p)) (hG : ∀ a ∈ G.support, a ≤ B) :
    algebraMap _ (KU p d) (revB B G) = (∏ i, cK (p := p) i ^ B i) * aeval (fun i => vK (p := p) i) G := by
  conv_rhs => rw [G.as_sum]
  rw [revB, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [algebraMap_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  have hle := hG a ha
  have hpow : ∀ i, cK (p := p) i ^ (B - a) i = cK i ^ B i * ((cK i)⁻¹) ^ a i := fun i => by
    rw [Finsupp.tsub_apply, pow_sub₀ _ (cK_ne_zero i) (hle i), inv_pow]
  have hneg : ∀ i, vK (p := p) (d := d) i ^ a i = (-1) ^ a i * ((cK i)⁻¹) ^ a i := fun i => by
    rw [vK, neg_pow]
  rw [prod_congr rfl fun i _ => hpow i, prod_congr rfl fun i _ => hneg i, prod_mul_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum, map_mul, map_pow, map_neg, map_one]
  ring

lemma prod_pairs (f : Fin d → KU p d) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (f i * f j) = (∏ i, f i) ^ (d - 1) := by
  rw [← prod_pow]
  simp only [prod_mul_distrib, prod_const]
  rw [Finset.prod_comm' (t' := univ) (s' := fun j => Iio j) (h := fun i j => by
    simp only [mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio, and_true])]
  simp only [prod_const, ← prod_mul_distrib, ← pow_add]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.2
  omega

lemma vdm_vK : vdm (fun i : Fin d => vK (p := p) i) * (∏ i, cK (p := p) i) ^ (d - 1) =
    vdm (fun i : Fin d => cK (p := p) i) := by
  rw [← prod_pairs, vdm, vdm, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [vK]
  field_simp [cK_ne_zero (p := p) i, cK_ne_zero (p := p) j]
  ring

lemma aeval_vK_esymm {r : ℕ} (hr : r ≤ d) :
    aeval (fun i => vK (p := p) i) (esymm (Fin d) (ZMod p) r) * ∏ i, cK (p := p) i =
      algebraMap _ (KU p d) ((hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff r) := by
  classical
  rw [hPoly_X_coeff hr, map_mul, map_pow, map_neg, map_one, esymm, esymm, map_sum, map_sum, sum_mul]
  have hsign : ((-1 : KU p d)) ^ (d + (d - r)) = (-1) ^ r := by
    rw [show d + (d - r) = r + 2 * (d - r) by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign, mul_sum]
  refine Finset.sum_nbij' (fun t => tᶜ) (fun t => tᶜ) ?_ ?_ (fun t _ => compl_compl t) (fun t _ => compl_compl t) ?_
  · intro t ht
    simp only [mem_powersetCard, subset_univ, true_and] at ht ⊢
    rw [card_compl, Fintype.card_fin, ht]
  · intro t ht
    simp only [mem_powersetCard, subset_univ, true_and] at ht ⊢
    rw [card_compl, Fintype.card_fin, ht]; omega
  · intro t ht
    have htc : t.card = r := (mem_powersetCard.1 ht).2
    rw [map_prod, map_prod]
    simp only [aeval_X, map_X, vK]
    rw [← prod_mul_prod_compl t (fun i => cK (p := p) i), ← mul_assoc, prod_neg, htc]
    have : (∏ i ∈ t, (cK (p := p) i)⁻¹) * ∏ i ∈ t, cK (p := p) i = 1 := by
      rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => inv_mul_cancel₀ (cK_ne_zero i)
    rw [mul_assoc, mul_assoc, ← mul_assoc (∏ x ∈ t, (cK (p := p) x)⁻¹), this, one_mul]
    rfl

end Rev

/-! ## `Ψ` as a reversal of `Δ(t) φ(e(t))` -/

section PsiRev

variable {d : ℕ}

variable (p d) in
/-- `G(t) = Δ(t) φ(1, e_1(t), ..., e_d(t))`. -/
noncomputable def Gpoly (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) : MvPolynomial (Fin d) (ZMod p) :=
  vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
    aeval (fun r : Fin (d + 1) => esymm (Fin d) (ZMod p) (r : ℕ)) phi

lemma lowAt_Gpoly (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) : LowAt (p - 2) (Gpoly p d phi) := by
  have := lowAt_vdm.mul (lowAt_aeval_esymm (k := d) hphi)
  exact this.mono (by omega)

/-- The constant exponent `b𝟙`. -/
noncomputable def bExp (p d : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p - 1

lemma algebraMap_aeval_hPoly (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    algebraMap _ (KU p d) (aeval (fun r : Fin (d + 1) =>
      (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)) phi) =
    eval (fun r : Fin (d + 1) => algebraMap _ (KU p d)
      ((hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)))
      (MvPolynomial.map (algebraMap (ZMod p) (KU p d)) phi) := by
  rw [eval_map]
  have := comp_aeval_apply (R := ZMod p) (fun r : Fin (d + 1) =>
      (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ))
    (IsScalarTower.toAlgHom (ZMod p) (MvPolynomial (Fin d) (ZMod p)) (KU p d)) phi
  simp only [IsScalarTower.coe_toAlgHom'] at this
  rw [this, aeval_def]

/-- `(-1)^q Ψ(z) = z^(b𝟙) G(-1/z)`. -/
lemma Psi_eq_revB (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) :
    (-1) ^ (d + 1).choose 2 * PsiPoly p d phi = revB (bExp p d) (Gpoly p d phi) := by
  have hp1 := hp.out.one_lt
  have hle : ∀ a ∈ (Gpoly p d phi).support, a ≤ bExp p d := fun a ha i => by
    have := lowAt_Gpoly hd1 hd hphi a ha i
    simp only [bExp, Finsupp.coe_equivFunOnFinite_symm]; omega
  apply cK_injective
  rw [algebraMap_revB _ _ hle]
  set P := ∏ i, cK (p := p) (d := d) i with hP
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun i _ => cK_ne_zero i
  have hesymm : ∀ r : Fin (d + 1), aeval (fun i => vK (p := p) i) (esymm (Fin d) (ZMod p) (r : ℕ)) =
      algebraMap _ (KU p d) ((hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)) *
        P⁻¹ := fun r => by
    rw [← aeval_vK_esymm (Nat.lt_succ_iff.1 r.2), ← hP, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
  have hv : vdm (fun i : Fin d => vK (p := p) i) = vdm (fun i : Fin d => cK (p := p) i) * (P ^ (d - 1))⁻¹ := by
    rw [← vdm_vK, ← hP, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hP0), mul_one]
  have hvc : vdm (fun i => cK (p := p) (d := d) i) =
      algebraMap _ (KU p d) (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))) := by
    rw [vdm_map]; rfl
  rw [Gpoly, map_mul (aeval fun i => vK (p := p) i), comp_aeval_apply]
  rw [show (∏ i, cK (p := p) (d := d) i ^ (bExp p d) i) = P ^ (p - 1) by
    rw [hP, ← prod_pow]; rfl]
  have hφ : aeval (fun r : Fin (d + 1) => aeval (fun i => vK (p := p) i) (esymm (Fin d) (ZMod p) (r : ℕ))) phi =
      (P⁻¹) ^ (p - 1 - d) * algebraMap _ (KU p d) (aeval (fun r : Fin (d + 1) =>
        (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ)) phi) := by
    simp only [hesymm]
    rw [algebraMap_aeval_hPoly, ← eval_scale_homogeneous (hphi.map _), aeval_def, eval₂_eq_eval_map]
  have hvK : (aeval (fun i => vK (p := p) i)) (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))) =
      vdm (fun i : Fin d => vK (p := p) i) := by
    rw [← AlgHom.coe_toRingHom, vdm_map]; simp
  rw [hvK, hφ, hv, PsiPoly]
  simp only [map_mul, map_pow, map_neg, map_one, map_prod]
  rw [← hvc]
  rw [show (∏ i, algebraMap (MvPolynomial (Fin d) (ZMod p)) (KU p d) (X i)) = P from rfl]
  rw [show P ^ (p - 1) = P ^ (d - 1) * P ^ (p - 1 - d) * P by
    rw [← pow_add, ← pow_succ]; congr 1; omega]
  field_simp
  have h2 : ((-1 : KU p d) ^ (d + 1).choose 2) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h2, one_mul, one_div, inv_pow, mul_assoc _ (P ^ (p - 1 - d)), mul_inv_cancel₀ (pow_ne_zero _ hP0),
    mul_one]

end PsiRev

/-! ## The functionals -/

section Functionals

variable {d : ℕ}

/-- `L_r(t^a) = (-1)^a/(a+1)^r` (zero if `p ∣ a + 1`). -/
noncomputable def Lfun (p : ℕ) (r a : ℕ) : ZMod p := (-1) ^ a * (((a + 1 : ℕ) : ZMod p)⁻¹) ^ r

/-- `(L_(l_1) ⊗ ⋯ ⊗ L_(l_d))(G)`, with `L_(l_i)` acting on `t_i`. -/
noncomputable def Ltensor (p : ℕ) (l : Fin d → ℕ) (G : MvPolynomial (Fin d) (ZMod p)) : ZMod p :=
  ∑ a ∈ G.support, G.coeff a * ∏ i, Lfun p (l i) (a i)

/-- The functional `Ψ ↦ ∑_m Ψ_m w(m)`. -/
noncomputable def Jw (w : (Fin d →₀ ℕ) → ZMod p) (Ψ : MvPolynomial (Fin d) (ZMod p)) : ZMod p :=
  ∑ m ∈ Ψ.support, Ψ.coeff m * w m

lemma Jw_eq_of_subset (w : (Fin d →₀ ℕ) → ZMod p) (Ψ : MvPolynomial (Fin d) (ZMod p))
    {S : Finset (Fin d →₀ ℕ)} (hS : Ψ.support ⊆ S) : Jw w Ψ = ∑ m ∈ S, Ψ.coeff m * w m := by
  refine sum_subset hS fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

lemma Jw_C_mul (w : (Fin d →₀ ℕ) → ZMod p) (c : ZMod p) (Ψ : MvPolynomial (Fin d) (ZMod p)) :
    Jw w (C c * Ψ) = c * Jw w Ψ := by
  classical
  rw [Jw_eq_of_subset w _ (show (C c * Ψ).support ⊆ Ψ.support from fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hm
    exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hm)), Jw, mul_sum]
  exact sum_congr rfl fun m _ => by rw [coeff_C_mul, mul_assoc]

lemma Jw_revB (w : (Fin d →₀ ℕ) → ZMod p) (B : Fin d →₀ ℕ) (G : MvPolynomial (Fin d) (ZMod p)) :
    Jw w (revB B G) = ∑ a ∈ G.support, (-1) ^ (∑ i, a i) * G.coeff a * w (B - a) := by
  classical
  have hcoeff : ∀ m, (revB B G).coeff m =
      ∑ a ∈ G.support, if B - a = m then (-1) ^ (∑ i, a i) * G.coeff a else 0 := fun m => by
    rw [revB, MvPolynomial.coeff_sum]
    exact sum_congr rfl fun a _ => coeff_monomial _ _ _
  have hS : (revB B G).support ⊆ G.support.image fun a => B - a := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    obtain ⟨a, ha, h⟩ := exists_ne_zero_of_sum_ne_zero hm
    rw [mem_image]
    refine ⟨a, ha, ?_⟩
    by_contra hne
    exact h (if_neg hne)
  rw [Jw_eq_of_subset w _ hS]
  simp only [hcoeff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_ite_eq]
  rw [if_pos (mem_image_of_mem _ ha)]

lemma factorial_sub_identity {l : ℕ} (hl : l ≤ p - 1) :
    (((p - 1 - l) ! : ℕ) : ZMod p) * ((l ! : ℕ) : ZMod p) * (-1) ^ l = -1 := by
  induction l with
  | zero => simp [ZMod.wilsons_lemma]
  | succ l ih =>
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, p - 1 - (l + 1) = m := ⟨_, rfl⟩
    have h1 : p - 1 - l = m + 1 := by omega
    rw [h1, Nat.factorial_succ] at ih
    rw [hm, Nat.factorial_succ]
    have h2 : ((m + 1 : ℕ) : ZMod p) = -((l + 1 : ℕ) : ZMod p) := by
      rw [show m + 1 = p - (l + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [Nat.cast_mul, h2] at ih
    push_cast at ih ⊢
    linear_combination ih

/-- `(-1)^a (b - a)^(b-l)/(b-l)! = -l! L_l(t^a)` for `a ≤ b - 1` and `1 ≤ l ≤ b`. -/
lemma scalar_identity {l a : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ p - 1) (ha : a ≤ p - 2) :
    (-1) ^ a * ((p - 1 - a : ℕ) : ZMod p) ^ (p - 1 - l) * (((p - 1 - l) ! : ℕ) : ZMod p)⁻¹ =
      -(((l ! : ℕ) : ZMod p) * Lfun p l a) := by
  have hp1 := hp.out.one_lt
  have hb : ((p - 1 - a : ℕ) : ZMod p) = -((a + 1 : ℕ) : ZMod p) := by
    rw [show p - 1 - a = p - (a + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have ha1 : ((a + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have hferm : ((a + 1 : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha1
  have hm1 : ((-1 : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 one_ne_zero)
  have hfac := factorial_sub_identity (p := p) hl
  have hsplit : p - 1 = (p - 1 - l) + l := by omega
  rw [hsplit, pow_add] at hferm hm1
  have key : ((a + 1 : ℕ) : ZMod p) ^ (p - 1 - l) = (((a + 1 : ℕ) : ZMod p)⁻¹) ^ l := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hferm
  have hsq : ((-1 : ZMod p)) ^ l * (-1) ^ l = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key2 : ((-1 : ZMod p)) ^ (p - 1 - l) = (-1) ^ l := by
    calc ((-1 : ZMod p)) ^ (p - 1 - l) = (-1) ^ (p - 1 - l) * ((-1) ^ l * (-1) ^ l) := by rw [hsq, mul_one]
      _ = ((-1) ^ (p - 1 - l) * (-1) ^ l) * (-1) ^ l := by ring
      _ = (-1) ^ l := by rw [hm1, one_mul]
  have hinv : (((p - 1 - l) ! : ℕ) : ZMod p)⁻¹ = -(((l ! : ℕ) : ZMod p) * (-1) ^ l) := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hfac
  rw [hb, neg_pow (((a + 1 : ℕ) : ZMod p)), key, key2, hinv, Lfun]
  linear_combination (-(-1 : ZMod p) ^ a * (((a + 1 : ℕ) : ZMod p)⁻¹) ^ l * ((l ! : ℕ) : ZMod p)) * hsq

end Functionals

/-! ## Lemma 3.12 -/

section Lemma

variable {d : ℕ}

/-- **Lemma 3.12.** On the seeds supported on `{0, ..., d}`, for `1 ≤ l_i ≤ b` and `φ` homogeneous of degree
`b - d`: `[x^(b𝟙)] φ 𝒫_l(A) = (-1)^C(d,2) ∏_i (l_i - 1)! (L_(l_1) ⊗ ⋯ ⊗ L_(l_d))(Δ(t) φ(e(t)))`. -/
theorem pairingLemma (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {phi : MvPolynomial (Fin (d + 1)) (ZMod p)}
    (hphi : phi.IsHomogeneous (p - 1 - d)) (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    lam0 phi (Pprod p l ((seedSeriesD p d).map (mkT (Fin (d + 1)) p))) =
      (-1) ^ d.choose 2 * (∏ i, (((l i - 1) ! : ℕ) : ZMod p)) * Ltensor p l (Gpoly p d phi) := by
  have hp1 := hp.out.one_lt
  have h := seedPairing hd hphi l hl
  set w : (Fin d →₀ ℕ) → ZMod p := fun m =>
    ∏ i, (((m i : ℕ) : ZMod p) ^ (p - 1 - l i) * (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹) with hw
  change _ = Jw w (PsiPoly p d phi) at h
  have hsq : ((-1 : ZMod p) ^ (d + 1).choose 2) * (-1) ^ (d + 1).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hPsi : PsiPoly p d phi = C ((-1) ^ (d + 1).choose 2) * revB (bExp p d) (Gpoly p d phi) := by
    rw [← Psi_eq_revB hd1 hd hphi, ← mul_assoc, map_pow, map_neg, map_one, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
  rw [hPsi, Jw_C_mul, Jw_revB] at h
  have hterm : ∀ a ∈ (Gpoly p d phi).support, (-1) ^ (∑ i, a i) * (Gpoly p d phi).coeff a * w (bExp p d - a) =
      ((-1) ^ d * ∏ i, (((l i) ! : ℕ) : ZMod p)) * ((Gpoly p d phi).coeff a * ∏ i, Lfun p (l i) (a i)) := by
    intro a ha
    have hlow := lowAt_Gpoly hd1 hd hphi a ha
    have hi : ∀ i, (-1) ^ a i * (((p - 1 - a i : ℕ) : ZMod p) ^ (p - 1 - l i) *
        (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹) = -((((l i) ! : ℕ) : ZMod p) * Lfun p (l i) (a i)) := fun i => by
      rw [← mul_assoc]; exact scalar_identity (hl i).1 (hl i).2 (hlow i)
    have hw' : w (bExp p d - a) = ∏ i, (((p - 1 - a i : ℕ) : ZMod p) ^ (p - 1 - l i) *
        (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹) := by
      rw [hw]; rfl
    have hprod : (∏ i, (-1 : ZMod p) ^ a i) * ∏ i, (((p - 1 - a i : ℕ) : ZMod p) ^ (p - 1 - l i) *
        (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹) = ∏ i, -((((l i) ! : ℕ) : ZMod p) * Lfun p (l i) (a i)) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => hi i
    rw [hw', ← prod_pow_eq_pow_sum]
    calc (∏ i, (-1 : ZMod p) ^ a i) * (Gpoly p d phi).coeff a * ∏ i, (((p - 1 - a i : ℕ) : ZMod p) ^ (p - 1 - l i) *
          (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹)
        = (Gpoly p d phi).coeff a * ((∏ i, (-1 : ZMod p) ^ a i) * ∏ i, (((p - 1 - a i : ℕ) : ZMod p) ^ (p - 1 - l i) *
          (((p - 1 - l i) ! : ℕ) : ZMod p)⁻¹)) := by ring
      _ = (Gpoly p d phi).coeff a * ∏ i, -((((l i) ! : ℕ) : ZMod p) * Lfun p (l i) (a i)) := by rw [hprod]
      _ = _ := by rw [prod_neg, card_univ, Fintype.card_fin, prod_mul_distrib]; ring
  rw [sum_congr rfl hterm, ← mul_sum] at h
  have hfac : ∏ i, (((l i) ! : ℕ) : ZMod p) = (∏ i, (l i : ZMod p)) * ∏ i, (((l i - 1) ! : ℕ) : ZMod p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : l i = (l i - 1) + 1 := by have := (hl i).1; omega
    conv_lhs => rw [this, Nat.factorial_succ]
    push_cast
    rw [show ((l i - 1 : ℕ) : ZMod p) + 1 = (l i : ZMod p) by
      rw [← Nat.cast_succ]; exact congrArg Nat.cast this.symm]
  have hne : (∏ i, (l i : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => natCast_ne_zero_of_lt (hl i).1 (by have := (hl i).2; omega)
  apply mul_left_cancel₀ hne
  rw [h, hfac, Ltensor]
  have hsign : ((-1 : ZMod p) ^ (d + 1).choose 2) * (-1) ^ d = (-1) ^ d.choose 2 := by
    rw [← pow_add, choose_succ_two, add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← hsign]
  ring

end Lemma

end AlonTarsiFourP
