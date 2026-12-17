/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Support
import AlonTarsiFourP.WeightedCoefficients.TopCoefficient
import AlonTarsiFourP.CyclicForms.Product

/-!
# Top coefficients on a support of `d + 1` positions

Let `S ⊂ 𝔽_p` have `d + 1` elements and let `Q` be a polynomial in the moment variables `Y_0, ..., Y_b` all of whose
monomials have weight at most `q b`, `q = binom(d+1, 2)`. Then the coefficient of `∏_(j ∈ S) x_j^b` in the restriction
of `Q(Y(x))` to the seeds supported on `S` is the coefficient of `Y_0^b Y_1^b ⋯ Y_d^b` in `Q`
(`coeff_restrict_top`).

## Proof

On the seeds supported on `S` the moments `Y_0, ..., Y_d` are coordinates `z`, `x_S = M z` with an invertible
matrix `M`, and `Y_i = ∑_k A_ik z_k` for `i > d` (`Phi`, from the proof of Corollary 3.3). By Lemma 2.5 the top
coefficient in `x_S` is `det(M)^b = 1` times the top coefficient in `z` (`coeff_Mback_top`). In `z` the top monomial
has weight `q b`; a monomial `Y^α` with some `α_i > 0`, `i > d`, becomes a sum of monomials of weight less than
the weight of `α` (`wtB_Phi_monomial`), and a monomial supported on `0, ..., d` stays a monomial
(`Phi_monomial_supp`). So only `Y_0^b ⋯ Y_d^b` contributes (`Phi_coeff_top`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Weight bounds -/

section WtB

variable {σ : Type*} (w : σ → ℕ)

/-- All monomials of `F` have weight at most `N` for the weight function `w`. -/
def WtB (N : ℕ) (F : MvPolynomial σ (ZMod p)) : Prop := ∀ γ ∈ F.support, Finsupp.weight w γ ≤ N

variable {w}

lemma WtB.mono {N N' : ℕ} {F : MvPolynomial σ (ZMod p)} (h : WtB w N F) (hN : N ≤ N') : WtB w N' F :=
  fun γ hγ => (h γ hγ).trans hN

lemma WtB.add {N : ℕ} {F G : MvPolynomial σ (ZMod p)} (hF : WtB w N F) (hG : WtB w N G) : WtB w N (F + G) :=
  fun γ hγ => by
    classical
    rcases Finset.mem_union.1 (support_add hγ) with h | h
    · exact hF γ h
    · exact hG γ h

lemma wtB_zero (N : ℕ) : WtB w N (0 : MvPolynomial σ (ZMod p)) := fun γ hγ => by simp at hγ

lemma WtB.sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ (ZMod p)) {N : ℕ}
    (h : ∀ i ∈ s, WtB w N (F i)) : WtB w N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wtB_zero (w := w) N
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma WtB.mul {N N' : ℕ} {F G : MvPolynomial σ (ZMod p)} (hF : WtB w N F) (hG : WtB w N' G) :
    WtB w (N + N') (F * G) := fun γ hγ => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul F G hγ)
  rw [map_add]; exact add_le_add (hF a ha) (hG b hb)

lemma wtB_one : WtB w 0 (1 : MvPolynomial σ (ZMod p)) := fun γ hγ => by
  classical
  have := MvPolynomial.mem_support_iff.1 hγ
  rw [MvPolynomial.coeff_one] at this
  split_ifs at this with h
  · rw [← h, map_zero]
  · exact absurd rfl this

lemma wtB_C (c : ZMod p) : WtB w 0 (C c : MvPolynomial σ (ZMod p)) := fun γ hγ => by
  classical
  have := MvPolynomial.mem_support_iff.1 hγ
  rw [MvPolynomial.coeff_C] at this
  split_ifs at this with h
  · rw [← h, map_zero]
  · exact absurd rfl this

lemma wtB_X (i : σ) : WtB w (w i) (X i : MvPolynomial σ (ZMod p)) := fun γ hγ => by
  classical
  have := MvPolynomial.mem_support_iff.1 hγ
  rw [coeff_X'] at this
  split_ifs at this with h
  · rw [← h, Finsupp.weight_single, one_smul]
  · exact absurd rfl this

lemma WtB.pow {N : ℕ} {F : MvPolynomial σ (ZMod p)} (h : WtB w N F) (n : ℕ) : WtB w (n * N) (F ^ n) := by
  induction n with
  | zero => simpa using wtB_one (w := w)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul h

lemma WtB.prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ (ZMod p)) (N : ι → ℕ)
    (h : ∀ i ∈ s, WtB w (N i) (F i)) : WtB w (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wtB_one (w := w)
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

end WtB

/-! ## The coordinates on `S` -/

section Coord

variable {d : ℕ} {S : Finset (Fin p)} (hS : S.card = d + 1)

/-- The exponent of `∏_(j ∈ S) x_j^b`. -/
noncomputable def topS (S : Finset (Fin p)) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j ∈ S then p - 1 else 0

/-- The exponent of `Y_0^b ⋯ Y_d^b`. -/
noncomputable def topM (p d : ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) ≤ d then p - 1 else 0

include hS

/-- `z_m ↦ Y_m(x) = ∑_k M_(mk) x_(s_k)`, the moments `Y_0, ..., Y_d` on the seeds supported on `S`. -/
noncomputable def Mback : MvPolynomial (Fin (d + 1)) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin p) (ZMod p) :=
  aeval fun m => ∑ k, C (Mmat hS m k) * X (sEnum hS k)

lemma Mback_eq (F : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    Mback hS F = rename (sEnum hS) (linSubst (Mmat hS) F) := by
  have : Mback hS = (rename (sEnum hS)).comp (linSubst (Mmat hS)) := by
    refine MvPolynomial.algHom_ext fun m => ?_
    rw [AlgHom.comp_apply, linSubst_X, Mback, aeval_X, map_sum]
    simp only [map_mul, rename_C, rename_X]
  rw [this, AlgHom.comp_apply]

lemma topS_eq : topS S = Finsupp.mapDomain (sEnum hS) (topExpo (Fin (d + 1)) p) := by
  classical
  ext j
  by_cases hj : j ∈ S
  · have : j ∈ Set.range (sEnum hS) := by rw [sEnum, Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨k, rfl⟩ := this
    rw [Finsupp.mapDomain_apply_of_injective (sEnum_injective hS), topExpo_apply]
    simp [topS, hj]
  · have : j ∉ Set.range (sEnum hS) := by rw [sEnum, Finset.range_orderEmbOfFin]; exact hj
    rw [Finsupp.mapDomain_notin_range _ _ this]
    simp [topS, hj]

/-- The top coefficient on `S` is the top coefficient in the moment coordinates. -/
lemma coeff_Mback_top (hd : d + 1 ≤ p) (F : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    (Mback hS F).coeff (topS S) = F.coeff (topExpo (Fin (d + 1)) p) := by
  rw [Mback_eq, topS_eq hS, coeff_rename_mapDomain _ (sEnum_injective hS), coeff_top_linSubst,
    ZMod.pow_card_sub_one_eq_one (det_Mmat_ne_zero hS hd), one_mul]

lemma restrict_ofMoments (hd : d + 1 ≤ p) (Q : MvPolynomial (Fin p) (ZMod p)) :
    restrictSeeds p S (ofMoments p Q) = Mback hS (Phi hS Q) := by
  classical
  have : (restrictSeeds p S).comp (ofMoments p) = (Mback hS).comp (Phi hS) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Phi_X, ofMoments, aeval_X, momentY_eq, map_sum, map_sum]
    simp only [map_mul, restrictSeeds, aeval_X, algHom_C, MvPolynomial.algebraMap_eq, Mback, mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_S_eq hS]
    simp only [mul_sum, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, ← map_sum]
    congr 2
    have hAM : Amat hS * Mmat hS = Matrix.of fun (i : Fin p) (k : Fin (d + 1)) =>
        ((i : ℕ)! : ZMod p)⁻¹ * (((sEnum hS k : ℕ) : ZMod p)) ^ (i : ℕ) := by
      rw [Amat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_Mmat_ne_zero hS hd)),
        Matrix.mul_one]
    have := congrFun (congrFun hAM i) k
    rw [Matrix.mul_apply] at this
    rw [this]; rfl
  rw [← AlgHom.comp_apply, this, AlgHom.comp_apply]

/-! ## The weight argument -/

omit hS in
lemma prod_split (hd : d + 1 ≤ p) {M : Type*} [CommMonoid M] (f : Fin p → M) :
    ∏ i : Fin p, f i = (∏ k : Fin (d + 1), f (Fin.castLE hd k)) *
      ∏ i ∈ univ.filter (fun i : Fin p => ¬ (i : ℕ) ≤ d), f i := by
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin p => (i : ℕ) ≤ d), filter_le_eq_map hd, prod_map]
  rfl

lemma Phi_monomial_supp (hd : d + 1 ≤ p) (α : Fin p →₀ ℕ) (hα : ∀ i : Fin p, d < (i : ℕ) → α i = 0)
    (c : ZMod p) :
    Phi hS (monomial α c) =
      monomial (Finsupp.equivFunOnFinite.symm fun k : Fin (d + 1) => α (Fin.castLE hd k)) c := by
  rw [Phi_monomial, prod_split hd]
  rw [prod_eq_one (s := univ.filter _) fun i hi => by
    rw [hα i (by have := (mem_filter.1 hi).2; omega), pow_zero], mul_one]
  simp only [Phi_X_castLE hS hd]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- The weight of `z_k` is `k`. -/
def zwt (d : ℕ) : Fin (d + 1) → ℕ := fun k => (k : ℕ)

omit hS in
/-- The bound for the weight of `Y_i` on `S`. -/
def wb (d : ℕ) (i : Fin p) : ℕ := if (i : ℕ) ≤ d then i else d

lemma wtB_Phi_X (hd : d + 1 ≤ p) (i : Fin p) : WtB (zwt d) (wb d i) (Phi hS (X i)) := by
  by_cases hi : (i : ℕ) ≤ d
  · have : i = Fin.castLE hd ⟨i, by omega⟩ := Fin.ext rfl
    rw [this, Phi_X_castLE hS hd]
    have h := wtB_X (p := p) (w := zwt d) (⟨i, by omega⟩ : Fin (d + 1))
    simpa [wb, hi, zwt] using h
  · rw [Phi_X]
    refine WtB.sum _ _ fun m _ => ?_
    have h := (wtB_C (p := p) (w := zwt d) (Amat hS i m)).mul (wtB_X (p := p) (w := zwt d) m)
    refine h.mono ?_
    simp only [wb, hi, if_false, zwt, zero_add]
    omega

lemma wtB_Phi_monomial (hd : d + 1 ≤ p) (α : Fin p →₀ ℕ) (c : ZMod p) :
    WtB (zwt d) (∑ i, α i * wb d i) (Phi hS (monomial α c)) := by
  rw [Phi_monomial]
  have h := (wtB_C (p := p) (w := zwt d) c).mul
    (WtB.prod univ (fun i => Phi hS (X i) ^ α i) (fun i => α i * wb d i)
      fun i _ => (wtB_Phi_X hS hd i).pow (α i))
  simpa using h

omit hS hp in
lemma weight_top_z (d : ℕ) :
    Finsupp.weight (zwt d) (topExpo (Fin (d + 1)) p) = (d + 1).choose 2 * (p - 1) := by
  rw [Finsupp.weight_eq_sum]
  simp only [topExpo_apply, smul_eq_mul, zwt]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => k) (d + 1), sum_range_id, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

/-- **The weight argument.** If all monomials of `Q` have weight at most `q b`, the top coefficient of `Φ(Q)` is
the coefficient of `Y_0^b ⋯ Y_d^b` in `Q`. -/
lemma Phi_coeff_top (hd : d + 1 ≤ p) {Q : MvPolynomial (Fin p) (ZMod p)}
    (hQ : ∀ α ∈ Q.support, weight α ≤ (d + 1).choose 2 * (p - 1)) :
    (Phi hS Q).coeff (topExpo (Fin (d + 1)) p) = Q.coeff (topM p d) := by
  classical
  have htopM : ∀ i : Fin p, d < (i : ℕ) → topM p d i = 0 := fun i hi => by
    simp [topM, show ¬ (i : ℕ) ≤ d by omega]
  have hmono : ∀ α ∈ Q.support, (Phi hS (monomial α (Q.coeff α))).coeff (topExpo (Fin (d + 1)) p) =
      if α = topM p d then Q.coeff α else 0 := by
    intro α hα
    by_cases hsupp : ∀ i : Fin p, d < (i : ℕ) → α i = 0
    · rw [Phi_monomial_supp hS hd α hsupp, coeff_monomial]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · ext i
        by_cases hi : (i : ℕ) ≤ d
        · have := congrArg (fun f : Fin (d + 1) →₀ ℕ => f ⟨i, by omega⟩) h
          simp only [Finsupp.coe_equivFunOnFinite_symm, topExpo_apply] at this
          rw [show Fin.castLE hd ⟨i, by omega⟩ = i from Fin.ext rfl] at this
          simp [topM, hi, this]
        · rw [hsupp i (by omega), htopM i (by omega)]
      · ext k
        simp only [Finsupp.coe_equivFunOnFinite_symm, topExpo_apply, h]
        simp [topM, show (k : ℕ) ≤ d by omega]
    · push Not at hsupp
      obtain ⟨i0, hi0, hα0⟩ := hsupp
      rw [if_neg (fun h : α = topM p d => hα0 (by rw [h]; exact htopM i0 hi0))]
      by_contra hne
      have h1 := wtB_Phi_monomial hS hd α (Q.coeff α) _ (MvPolynomial.mem_support_iff.2 hne)
      rw [weight_top_z] at h1
      have h2 : ∑ i, α i * wb d i < weight α := by
        rw [weight]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, mem_univ _, ?_⟩
        · have : wb d i ≤ (i : ℕ) := by simp only [wb]; split_ifs <;> omega
          rw [mul_comm (i : ℕ)]; exact Nat.mul_le_mul_left _ this
        · rw [mul_comm]
          have : wb d i0 < (i0 : ℕ) := by simp only [wb]; split_ifs <;> omega
          exact Nat.mul_lt_mul_of_pos_right this (Nat.pos_of_ne_zero hα0)
      have h3 := hQ α hα
      omega
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, sum_congr rfl hmono, sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

/-- **Top coefficients on `S`.** If all monomials of the moment polynomial `Q` have weight at most `q b`,
`q = binom(d+1, 2)`, then the coefficient of `∏_(j ∈ S) x_j^b` in `Q(Y(x))` restricted to the seeds supported on `S`
is the coefficient of `Y_0^b ⋯ Y_d^b` in `Q`. -/
theorem coeff_restrict_top (hd : d + 1 ≤ p) {Q : MvPolynomial (Fin p) (ZMod p)}
    (hQ : ∀ α ∈ Q.support, weight α ≤ (d + 1).choose 2 * (p - 1)) :
    (restrictSeeds p S (ofMoments p Q)).coeff (topS S) = Q.coeff (topM p d) := by
  rw [restrict_ofMoments hS hd, coeff_Mback_top hS hd, Phi_coeff_top hS hd hQ]

end Coord

/-! ## The truncation ideal -/

lemma restrictSeeds_truncIdeal (S : Finset (Fin p)) :
    ∀ F ∈ truncIdeal (Fin p) (ZMod p) p, restrictSeeds p S F ∈ truncIdeal (Fin p) (ZMod p) p := by
  intro F hF
  have : Ideal.map (restrictSeeds p S) (truncIdeal (Fin p) (ZMod p) p) ≤ truncIdeal (Fin p) (ZMod p) p := by
    rw [truncIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [map_pow, restrictSeeds, aeval_X]
    split_ifs
    · exact Ideal.subset_span ⟨j, rfl⟩
    · rw [zero_pow hp.out.ne_zero]; exact Ideal.zero_mem _
  exact this (Ideal.mem_map_of_mem _ hF)

lemma isReducedExp_topS (S : Finset (Fin p)) : IsReducedExp p (topS S) := fun j => by
  have := hp.out.pos
  simp only [topS, Finsupp.coe_equivFunOnFinite_symm]
  split_ifs <;> omega

/-- The top coefficient on `S` only depends on the class in the truncated ring. -/
lemma coeff_restrict_top_congr (S : Finset (Fin p)) {F G : MvPolynomial (Fin p) (ZMod p)}
    (h : F - G ∈ truncIdeal (Fin p) (ZMod p) p) :
    (restrictSeeds p S F).coeff (topS S) = (restrictSeeds p S G).coeff (topS S) := by
  have h1 := restrictSeeds_truncIdeal S _ h
  rw [mem_truncIdeal_iff, map_sub] at h1
  have h2 := congrArg (fun H : MvPolynomial (Fin p) (ZMod p) => H.coeff (topS S)) h1
  simp only [MvPolynomial.coeff_sub, coeff_trunc, if_pos (isReducedExp_topS S), MvPolynomial.coeff_zero] at h2
  exact sub_eq_zero.1 h2

end AlonTarsiFourP
