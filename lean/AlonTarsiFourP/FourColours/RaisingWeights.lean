/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Residue.TrivialSeeds
import AlonTarsiFourP.CyclicForms.RaisingPower

/-!
# Weights of `R` and `T` (preparation of Theorem 6.7)

* `WtLE N F`: all monomials of `F` (in the moment variables) have weight at most `N`.
* `wtLE_mkDerivation`: a derivation whose values raise weights by at most `δ` does so on all polynomials.
* `wtLE_raising`, `wtLE_opT`: `R` raises weights by `1`, `T` changes them by `1 - b`.
* `wtLE_rt_iterate_sub`: for `G` homogeneous of weight `w` and `n ≥ 1`, `(R + T)^n G - R^n G` has weights at most
  `w + n - b` (the words containing a letter `T`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The weight `Y_i ↦ i` with values in `ℤ`. -/
def zw (p : ℕ) : Fin p → ℤ := fun i => (i : ℤ)

/-- All monomials of `F` have weight at most `N`. -/
def WtLE (N : ℤ) (F : MvPolynomial (Fin p) (ZMod p)) : Prop := ∀ m ∈ F.support, Finsupp.weight (zw p) m ≤ N

lemma WtLE.mono {N N' : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) (hN : N ≤ N') : WtLE N' F :=
  fun m hm => (h m hm).trans hN

lemma WtLE.add {N : ℤ} {F G : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) (hG : WtLE N G) : WtLE N (F + G) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hF m h
  · exact hG m h

lemma WtLE.sub {N : ℤ} {F G : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) (hG : WtLE N G) : WtLE N (F - G) := by
  rw [sub_eq_add_neg]
  refine hF.add fun m hm => hG m ?_
  rwa [MvPolynomial.support_neg] at hm

lemma WtLE.zero (N : ℤ) : WtLE N (0 : MvPolynomial (Fin p) (ZMod p)) := by intro m hm; simp at hm

lemma WtLE.sum {N : ℤ} {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin p) (ZMod p))
    (h : ∀ i ∈ s, WtLE N (F i)) : WtLE N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtLE.zero N
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WtLE.mul {N N' : ℤ} {F G : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) (hG : WtLE N' G) :
    WtLE (N + N') (F * G) := by
  classical
  intro m hm
  obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F G hm)
  rw [map_add]
  exact add_le_add (hF a ha) (hG c hc)

lemma WtLE.trunc {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) : WtLE N (trunc p F) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_trunc] at hm
  split_ifs at hm with hr
  · exact h m (MvPolynomial.mem_support_iff.mpr hm)
  · exact absurd rfl hm

lemma wtLE_monomial (m : Fin p →₀ ℕ) (c : ZMod p) : WtLE (Finsupp.weight (zw p) m) (monomial m c) := by
  classical
  intro m' hm'
  rw [MvPolynomial.support_monomial] at hm'
  split_ifs at hm' with h
  · simp at hm'
  · rw [Finset.mem_singleton.mp hm']

/-- A derivation whose values raise weights by at most `δ` raises the weights of every polynomial by at most `δ`. -/
lemma wtLE_mkDerivation (f : Fin p → MvPolynomial (Fin p) (ZMod p)) (δ : ℤ)
    (hf : ∀ i, WtLE (zw p i + δ) (f i)) {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) :
    WtLE (N + δ) (mkDerivation (ZMod p) f F) := by
  classical
  conv => arg 2; rw [F.as_sum]
  rw [map_sum]
  refine WtLE.sum _ _ fun μ hμ => ?_
  rw [MvPolynomial.mkDerivation_monomial, Finsupp.sum, MvPolynomial.smul_eq_C_mul]
  have hC : WtLE 0 (C (F.coeff μ) : MvPolynomial (Fin p) (ZMod p)) := by
    have := wtLE_monomial (p := p) 0 (F.coeff μ)
    simpa using this
  have := hC.mul (WtLE.sum (N := N + δ) μ.support
    (fun i => monomial (μ - Finsupp.single i 1) (μ i : ZMod p) • f i) fun i hi => ?_)
  · simpa using this
  rw [smul_eq_mul]
  have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hi))
  have hw : Finsupp.weight (zw p) (μ - Finsupp.single i 1) + zw p i = Finsupp.weight (zw p) μ := by
    have hs : Finsupp.weight (zw p) (Finsupp.single i 1) = zw p i := by rw [Finsupp.weight_single, one_smul]
    rw [← hs, ← map_add, tsub_add_cancel_of_le hle]
  have h1 := (wtLE_monomial (p := p) (μ - Finsupp.single i 1) (μ i : ZMod p)).mul (hf i)
  refine h1.mono ?_
  have := hF μ hμ
  linarith

/-- `R` raises weights by `1`. -/
lemma wtLE_raising {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) : WtLE (N + 1) (raising p F) := by
  refine wtLE_mkDerivation _ 1 (fun i => ?_) hF
  split_ifs with h
  · rw [X, C_mul_monomial, mul_one]
    refine (wtLE_monomial _ _).mono ?_
    simp [Finsupp.weight_single, zw]
  · exact WtLE.zero _

/-- `T` changes weights by `1 - b`. -/
lemma wtLE_opT {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) :
    WtLE (N + (1 - ((p : ℤ) - 1))) (opT p F) := by
  refine wtLE_mkDerivation _ _ (fun i => ?_) hF
  split_ifs with h
  · rw [X, C_mul_monomial, mul_one]
    refine (wtLE_monomial _ _).mono ?_
    have hi : (i : ℤ) = (p : ℤ) - 1 := by have := h.1; omega
    simp [Finsupp.weight_single, zw, hi]
  · exact WtLE.zero _

/-- The words of `(R + T)^n` containing a letter `T`: `(R + T)^n G - R^n G` has weights at most `w + n - b`. -/
lemma wtLE_rt_iterate_sub {w : ℤ} {G : MvPolynomial (Fin p) (ZMod p)} (hG : WtLE w G) :
    ∀ n : ℕ, 1 ≤ n → WtLE (w + (n : ℤ) - ((p : ℤ) - 1))
      ((⇑(raising p + opT p))^[n] G - (⇑(raising p))^[n] G) := by
  have hR : ∀ n : ℕ, WtLE (w + n) ((⇑(raising p))^[n] G) := by
    intro n
    induction n with
    | zero => simpa using hG
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := wtLE_raising ih
      push_cast
      simpa [add_assoc] using this
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Function.iterate_one, Derivation.add_apply, add_sub_cancel_left]
    have := wtLE_opT hG
    refine this.mono ?_
    push_cast; linarith
  | succ n hn ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have key : (raising p + opT p) ((⇑(raising p + opT p))^[n] G) - raising p ((⇑(raising p))^[n] G) =
        (raising p + opT p) ((⇑(raising p + opT p))^[n] G - (⇑(raising p))^[n] G) +
          opT p ((⇑(raising p))^[n] G) := by
      simp only [map_sub, Derivation.add_apply]
      ring
    rw [key]
    have hp1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.out.two_le; omega
    refine WtLE.add ?_ ?_
    · rw [Derivation.add_apply]
      refine WtLE.add ((wtLE_raising ih).mono ?_) ((wtLE_opT ih).mono ?_)
      · push_cast; linarith
      · push_cast; linarith
    · refine (wtLE_opT (hR n)).mono ?_
      push_cast; linarith

section Assembly

/-- The operator `R + T` on the moment polynomials. -/
noncomputable abbrev RT (p : ℕ) : Derivation (ZMod p) (MvPolynomial (Fin p) (ZMod p)) (MvPolynomial (Fin p) (ZMod p)) :=
  raising p + opT p

/-- The statement that `(R + T)^p = R + T` (Section 3.8: in the seed coordinates `R + T` is the derivation
`∑_j j x_j ∂_(x_j)`, which multiplies `x^m` by the index moment `μ(m) ∈ 𝔽_p`). A statement of Section 3. -/
def RTFrobeniusStatement (p : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin p) (ZMod p), (⇑(RT p))^[p] F = RT p F

/-- The identity `π_0 Π = -9 Π + G'` with `G' ∈ 𝒦_4` of weights below `10b`, where `π_0 = 1 - (R + T)^b` and
`Π = 𝒫_(1,2,3,4)(A)` (from the proof of Corollary 3.20 with `d = 4`, `a = 0`; Section 3). -/
def PiZeroStatement (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ G' ∈ kernelSpace p 4, WtLE (10 * ((p : ℤ) - 1) - 1) G' ∧
    basisForm p (topIndex 4) - trunc p ((⇑(RT p))^[p - 1] (basisForm p (topIndex 4))) =
      C (-9) * basisForm p (topIndex 4) + G'

/-- The value of **Proposition 6.6** at a basis form of weight `9b`, written with the binomial determinant of
equation (3.5): `ℱ_(𝒫_l) = c_p det(binom(l_i - 1, j - 1))/24` (the paper's `Δ(l)/288 c_p`, since this determinant is
`Δ(l)/12`). -/
def Prop66Statement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ l ∈ basisIndex p 4, ∑ i, l i = (p - 1) + 10 →
    (phaseF p 3 (basisForm p l)).coeff 0 =
      cp p * (Matrix.of fun i j : Fin 4 => (((l i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det * (24 : ZMod p)⁻¹

lemma trunc_iterate_trunc (n : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    trunc p ((⇑(RT p))^[n] (trunc p F)) = trunc p ((⇑(RT p))^[n] F) := by
  induction n generalizing F with
  | zero => simp [trunc_trunc]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← trunc_derivation_trunc, ih,
      trunc_derivation_trunc]

lemma trunc_iterate_mem {G : MvPolynomial (Fin p) (ZMod p)} (hG : G ∈ kernelSpace p 4) (n : ℕ) :
    trunc p ((⇑(RT p))^[n] G) ∈ kernelSpace p 4 := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id]
    rw [trunc_eq_self_of_isReduced (mem_kernelSpace_iff.mp hG).2.1]
    exact hG
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← trunc_derivation_trunc, Derivation.add_apply, map_add]
    exact Submodule.add_mem _ (stable 4 _ ih).1 (stable 4 _ ih).2

/-- The constant `v(G) = ℱ_G` (constant term). -/
noncomputable def vF (G : MvPolynomial (Fin p) (ZMod p)) : ZMod p := (phaseF p 3 G).coeff 0

/-- `ℱ` vanishes on `(R + T)^n 𝒦_4`, `n ≥ 1` (Lemma 5.1 and Proposition 5.2). -/
lemma vF_iterate (hbasis : KernelBasisStatement p 4) {G : MvPolynomial (Fin p) (ZMod p)}
    (hG : G ∈ kernelSpace p 4) (n : ℕ) : vF (trunc p ((⇑(RT p))^[n + 1] G)) = 0 := by
  rw [vF, phaseF_trunc (k := 3) (by norm_num), Function.iterate_succ_apply', RT, ← calE_phaseF,
    ← phaseF_trunc (k := 3) (by norm_num), phaseF_const hbasis (trunc_iterate_mem hG n)]
  rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  rfl


lemma zw_weight_eq (m : Fin p →₀ ℕ) : Finsupp.weight (zw p) m = ((Finsupp.weight (momWeight p) m : ℕ) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  push_cast
  simp [zw, momWeight]

lemma wtLE_of_hom {F : MvPolynomial (Fin p) (ZMod p)} {w : ℕ} (h : IsWeightedHomogeneous (momWeight p) F w) :
    WtLE (w : ℤ) F := by
  intro m hm
  rw [zw_weight_eq, h (MvPolynomial.mem_support_iff.mp hm)]

lemma topExp_apply (i : Fin p) :
    topExp p 4 i = if (i : ℕ) = 0 then 4 else if (i : ℕ) ≤ 4 then p - 1 else 0 := rfl

lemma weight_topExp (hp5 : 5 ≤ p) : Finsupp.weight (momWeight p) (topExp p 4) = 10 * (p - 1) := by
  rw [Finsupp.weight_eq_sum]
  simp only [topExp_apply, smul_eq_mul, momWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i = 0 then 4 else if i ≤ 4 then p - 1 else 0) * i) p]
  rw [show p = 5 + (p - 5) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range (p - 5)) (fun i _ => by simp; omega)]
  simp [Finset.sum_range_succ]
  omega

lemma coeff_topExp_eq_zero (hp5 : 5 ≤ p) {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F)
    (hN : N < 10 * ((p : ℤ) - 1)) : F.coeff (topExp p 4) = 0 := by
  by_contra hne
  have := h _ (MvPolynomial.mem_support_iff.mpr hne)
  rw [zw_weight_eq, weight_topExp hp5] at this
  push_cast [show 1 ≤ p by omega] at this
  linarith

lemma topExp_reduced (hp5 : 5 ≤ p) : IsReducedExp p (topExp p 4) := by
  intro i
  rw [topExp_apply]
  split_ifs <;> omega

/-- `R` raises the weight of homogeneous polynomials by exactly one. -/
lemma raising_iterate_hom {F : MvPolynomial (Fin p) (ZMod p)} {w : ℕ}
    (hF : IsWeightedHomogeneous (momWeight p) F w) (n : ℕ) :
    IsWeightedHomogeneous (momWeight p) ((⇑(raising p))^[n] F) (w + n) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    refine isWeightedHomogeneous_mkDerivation (momWeight p) _ 1 (fun i => ?_) ih
    split_ifs with h
    · rw [X, C_mul_monomial, mul_one]
      exact isWeightedHomogeneous_monomial _ _ _ (by simp [Finsupp.weight_single, momWeight])
    · exact isWeightedHomogeneous_zero _ _ _


/-- `L(G) = [Y_0^4 Y_1^b ⋯ Y_4^b] π_0 G`, `π_0 = 1 - (R + T)^b`. -/
noncomputable def LF (G : MvPolynomial (Fin p) (ZMod p)) : ZMod p :=
  (G - trunc p ((⇑(RT p))^[p - 1] G)).coeff (topExp p 4)

lemma basisForm_mem (hbasis : KernelBasisStatement p 4) {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) :
    basisForm p l ∈ kernelSpace p 4 := by
  rw [← hbasis.2]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

lemma basisIndex_facts {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) :
    (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) ∧ l 0 < l 1 ∧ l 1 < l 2 ∧ l 2 < l 3 := by
  rw [basisIndex, Finset.mem_filter, Fintype.mem_piFinset] at hl
  exact ⟨fun i => Finset.mem_Icc.mp (hl.1 i), hl.2 (by decide), hl.2 (by decide), hl.2 (by decide)⟩

lemma basisForm_hom_weight {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) :
    IsWeightedHomogeneous (momWeight p) (basisForm p l) (10 * p - ∑ i, l i) := by
  obtain ⟨hle, -, -, -⟩ := basisIndex_facts hl
  have hlt : ∀ i : Fin 4, l i < ((i : ℕ) + 1) * p := by
    intro i
    have := hle i
    calc l i < p := by omega
      _ ≤ ((i : ℕ) + 1) * p := Nat.le_mul_of_pos_left _ (by omega)
  have h := basisForm_isWeightedHomogeneous (p := p) l hlt
  have he : ∑ i : Fin 4, (((i : ℕ) + 1) * p - l i) = 10 * p - ∑ i, l i := by
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]
    omega
  rwa [he] at h

lemma top_mem_basisIndex (hp7 : 7 ≤ p) : topIndex 4 ∈ basisIndex p 4 := by
  rw [basisIndex, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => Finset.mem_Icc.mpr ⟨by simp [topIndex], by simp [topIndex]; omega⟩, ?_⟩
  intro i j hij
  simp only [topIndex]
  exact Nat.add_lt_add_right hij 1

lemma eq_top_of_sum {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) (hs : ∑ i, l i = 10) : l = topIndex 4 := by
  obtain ⟨hle, h01, h12, h23⟩ := basisIndex_facts hl
  rw [Fin.sum_univ_four] at hs
  have h0 := (hle 0).1
  funext i
  fin_cases i <;> simp [topIndex] <;> omega

/-- `L` on a basis form other than `Π`: `det(binom(l_i - 1, j))/24` at weight `9b`, `0` otherwise. -/
lemma LF_basisForm (hp7 : 7 ≤ p) (htop : TopCoeffStatement p 4) {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) (hne : l ≠ topIndex 4) :
    LF (basisForm p l) = if ∑ i, l i = (p - 1) + 10 then
      (Matrix.of fun i j : Fin 4 => (((l i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det * (24 : ZMod p)⁻¹ else 0 := by
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hle, h01, h12, h23⟩ := basisIndex_facts hl
  have hs10 : 10 < ∑ i, l i := by
    have hge : 10 ≤ ∑ i, l i := by rw [Fin.sum_univ_four]; have := (hle 0).1; omega
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exact absurd (eq_top_of_sum hl h.symm) hne
  have hsle : ∑ i, l i ≤ 4 * (p - 1) := by rw [Fin.sum_univ_four]; have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega
  have hhom := basisForm_hom_weight hl
  set w := 10 * p - ∑ i, l i with hw
  have hw10 : (w : ℤ) < 10 * ((p : ℤ) - 1) := by
    have : w < 10 * (p - 1) := by omega
    zify [show 1 ≤ p by omega] at this
    exact this
  have htopF : (basisForm p l).coeff (topExp p 4) = 0 := coeff_topExp_eq_zero hp5 (wtLE_of_hom hhom) hw10
  have hsub := wtLE_rt_iterate_sub (wtLE_of_hom hhom) (p - 1) (by omega)
  have htopsub : ((⇑(RT p))^[p - 1] (basisForm p l) - (⇑(raising p))^[p - 1] (basisForm p l)).coeff (topExp p 4) =
      0 := by
    refine coeff_topExp_eq_zero hp5 hsub ?_
    push_cast [show 1 ≤ p by omega]
    push_cast [show 1 ≤ p by omega] at hw10
    linarith
  rw [LF, MvPolynomial.coeff_sub, coeff_trunc, if_pos (topExp_reduced hp5), htopF, zero_sub]
  have hsplit : ((⇑(RT p))^[p - 1] (basisForm p l)).coeff (topExp p 4) =
      ((⇑(raising p))^[p - 1] (basisForm p l)).coeff (topExp p 4) := by
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub, htopsub]
  rw [hsplit]
  split_ifs with h9
  · -- weight `9b`: equation (3.5)
    have hR := raisingPower (p := p) (by omega) (d := 4) (by omega) l (p - 1) hle
      (by rw [h9]; simp [Nat.choose]; omega) (by omega)
    have hRc := congr_arg (fun F => F.coeff (topExp p 4)) hR
    simp only [coeff_trunc, if_pos (topExp_reduced hp5)] at hRc
    rw [hRc, coeff_C_mul, htop]
    have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
    have heven : Even (p - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    rw [heven.neg_one_pow, ZMod.wilsons_lemma]
    have h24 : ((4 ! : ℕ) : ZMod p) = 24 := by norm_num [Nat.factorial]
    rw [h24]
    ring
  · have hhomR := raising_iterate_hom hhom (p - 1)
    have hne' : w + (p - 1) ≠ 10 * (p - 1) := by omega
    rw [hhomR.coeff_eq_zero, neg_zero]
    rw [weight_topExp hp5]
    exact Ne.symm hne'


/-- `ℱ = c_p L` on the basis forms other than `Π` (Proposition 5.2, Lemma 4.7 and Proposition 6.6). -/
lemma vF_basisForm (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4)
    (h66 : Prop66Statement p) {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4) (hne : l ≠ topIndex 4) :
    vF (basisForm p l) = cp p * LF (basisForm p l) := by
  rw [LF_basisForm hp7 htop hl hne]
  split_ifs with h9
  · rw [vF, h66 l hl h9]; ring
  · rw [mul_zero, vF]
    by_contra hv
    have hconst := phaseF_const hbasis (basisForm_mem hbasis hl)
    have h0 : (0 : Fin 4 × Fin 4 × Fin p →₀ ℕ) ∈ (phaseF p 3 (basisForm p l)).support :=
      MvPolynomial.mem_support_iff.mpr hv
    have hhom := basisForm_hom_weight hl
    have hG : ∀ α ∈ (basisForm p l).support, weight α = 10 * p - ∑ i, l i := by
      intro α hα
      rw [weight_eq_finsuppWeight]
      exact hhom (MvPolynomial.mem_support_iff.mp hα)
    obtain ⟨m, hm, hw, -⟩ := phase_weights hG h0
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hw
    obtain ⟨hle, h01, h12, h23⟩ := basisIndex_facts hl
    have hs10 : 10 < ∑ i, l i := by
      have hge : 10 ≤ ∑ i, l i := by rw [Fin.sum_univ_four]; have := (hle 0).1; omega
      rcases lt_or_eq_of_le hge with h | h
      · exact h
      · exact absurd (eq_top_of_sum hl h.symm) hne
    have hsle : ∑ i, l i ≤ 4 * (p - 1) := by
      rw [Fin.sum_univ_four]; have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega
    have hm9 : 9 ≤ m := by simpa using hm
    have hm10 : m < 10 := by
      by_contra h
      have : 10 * (p - 1) ≤ m * (p - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hm' : m = 9 := by omega
    subst hm'
    exact h9 (by omega)

/-- `L` as a linear map. -/
noncomputable def LLin : MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] ZMod p :=
  (MvPolynomial.lcoeff (ZMod p) (topExp p 4)) ∘ₗ
    (LinearMap.id - (trunc p) ∘ₗ ((RT p).toLinearMap ^ (p - 1)))

lemma LLin_apply (G : MvPolynomial (Fin p) (ZMod p)) : LLin G = LF G := by
  simp [LLin, LF, Module.End.pow_apply]

/-- `G ↦ ℱ_G` (constant term) as a linear map. -/
noncomputable def vLin : MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] ZMod p :=
  (MvPolynomial.lcoeff (ZMod p) 0) ∘ₗ phaseFLin p 3

lemma vLin_apply (G : MvPolynomial (Fin p) (ZMod p)) : vLin G = vF G := rfl

lemma natCast_ne_zero_of_lt_p {n : ℕ} (hn : 0 < n) (hlt : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hn h) (by omega)

/-- **Theorem 6.7** at the top form: `ℱ_Π = -(3/8) c_p`, from Theorem 3.6, Corollary 3.7, `(R + T)^p = R + T`, the
identity `π_0 Π = -9 Π + G'` (Section 3) and Proposition 6.6. -/
theorem phaseTop_of (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) (htop : TopCoeffStatement p 4)
    (hfrob : RTFrobeniusStatement p) (hpi : PiZeroStatement p) (h66 : Prop66Statement p) :
    phaseF p 3 (basisForm p (topIndex 4)) = C (-3 * (8 : ZMod p)⁻¹ * cp p) := by
  classical
  have hp5 : 5 ≤ p := by omega
  set Pt := basisForm p (topIndex 4) with hPt
  have hPtmem : Pt ∈ kernelSpace p 4 := basisForm_mem hbasis (top_mem_basisIndex hp7)
  have htopPt : Pt.coeff (topExp p 4) = (24 : ZMod p)⁻¹ := by
    rw [htop]; norm_num [Nat.factorial]
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt_p (p := p) (n := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt_p (p := p) (n := 3) (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt_p (p := p) (n := 5) (by norm_num) (by omega)
  have h24 : (24 : ZMod p) ≠ 0 := by
    rw [show (24 : ZMod p) = 2 ^ 3 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  set Θ : MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] ZMod p := vLin - (cp p) • LLin with hΘ
  have hΘapply : ∀ G, Θ G = vF G - cp p * LF G := by
    intro G; simp [hΘ, vLin_apply, LLin_apply]
  obtain ⟨G', hG'mem, hG'wt, hpiEq⟩ := hpi
  -- Step 1: `Θ(G') = 0`
  have hG'top : G'.coeff (topExp p 4) = 0 := coeff_topExp_eq_zero hp5 hG'wt (by linarith)
  have hΘG' : Θ G' = 0 := by
    have hmem := hG'mem
    rw [← hbasis.2, show basisForm p '' (basisIndex p 4 : Set (Fin 4 → ℕ)) =
      ((basisIndex p 4).image (basisForm p) : Set _) by rw [Finset.coe_image], Submodule.mem_span_finset] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    have hΘF : ∀ F ∈ (basisIndex p 4).image (basisForm p), F ≠ Pt → Θ F = 0 ∧ F.coeff (topExp p 4) = 0 := by
      intro F hF hFne
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hF
      have hne : l ≠ topIndex 4 := fun h => hFne (by rw [h])
      refine ⟨by rw [hΘapply, vF_basisForm hp7 hbasis htop h66 hl hne, sub_self], ?_⟩
      have hhom := basisForm_hom_weight hl
      refine hhom.coeff_eq_zero _ ?_
      rw [weight_topExp hp5]
      obtain ⟨hle, h01, h12, h23⟩ := basisIndex_facts hl
      have hge : 10 ≤ ∑ i, l i := by rw [Fin.sum_univ_four]; have := (hle 0).1; omega
      have hs : ∑ i, l i ≠ 10 := fun h => hne (eq_top_of_sum hl h)
      omega
    have hPtimg : Pt ∈ (basisIndex p 4).image (basisForm p) :=
      Finset.mem_image.mpr ⟨_, top_mem_basisIndex hp7, rfl⟩
    have hcoef := congr_arg (fun F => F.coeff (topExp p 4)) hc
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hcoef
    rw [Finset.sum_eq_single Pt (fun F hF hFne => by rw [(hΘF F hF hFne).2, mul_zero])
      (fun h => absurd hPtimg h), htopPt, hG'top] at hcoef
    have hcPt : c Pt = 0 := by
      rcases mul_eq_zero.mp hcoef with h | h
      · exact h
      · exact absurd h (inv_ne_zero h24)
    rw [← hc, map_sum]
    refine Finset.sum_eq_zero fun F hF => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hFPt : F = Pt
    · rw [hFPt, hcPt, zero_mul]
    · rw [(hΘF F hF hFPt).1, mul_zero]
  -- Step 2: `Θ(trunc ((R+T)^b Pt)) = 0`
  have hb1 : p - 1 = (p - 2) + 1 := by omega
  have hΘD : Θ (trunc p ((⇑(RT p))^[p - 1] Pt)) = 0 := by
    rw [hΘapply]
    have hv : vF (trunc p ((⇑(RT p))^[p - 1] Pt)) = 0 := by
      rw [hb1]; exact vF_iterate hbasis hPtmem (p - 2)
    have hL : LF (trunc p ((⇑(RT p))^[p - 1] Pt)) = 0 := by
      rw [LF, trunc_iterate_trunc, ← Function.iterate_add_apply]
      have h2b : (⇑(RT p))^[p - 1 + (p - 1)] Pt = (⇑(RT p))^[p - 1] Pt := by
        rw [show p - 1 + (p - 1) = (p - 2) + p by omega, Function.iterate_add_apply, hfrob, hb1,
          Function.iterate_succ_apply]
      rw [h2b, sub_self]
      rfl
    rw [hv, hL, mul_zero, sub_zero]
  -- Step 3: `10 Θ(Pt) = 0`
  have hPtsplit : Pt = (C (-9) * Pt + G') + trunc p ((⇑(RT p))^[p - 1] Pt) := by
    rw [← hpiEq]; ring
  have hΘPt : Θ Pt = 0 := by
    have h := congr_arg Θ hPtsplit
    rw [map_add, map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, hΘG', hΘD, add_zero, add_zero, smul_eq_mul] at h
    have h10 : (10 : ZMod p) * Θ Pt = 0 := by linear_combination h
    have h10ne : (10 : ZMod p) ≠ 0 := by
      rw [show (10 : ZMod p) = 2 * 5 by norm_num]
      exact mul_ne_zero h2 h5
    exact (mul_eq_zero.mp h10).resolve_left h10ne
  -- Step 4: the value
  have hLPt : LF Pt = -9 * (24 : ZMod p)⁻¹ := by
    rw [LF, hpiEq, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, htopPt, hG'top, add_zero]
  have hvPt : vF Pt = cp p * (-9 * (24 : ZMod p)⁻¹) := by
    rw [← hLPt]; have := hΘapply Pt; rw [hΘPt] at this; linear_combination -this
  rw [phaseF_const hbasis hPtmem]
  congr 1
  rw [show (phaseF p 3 Pt).coeff 0 = vF Pt from rfl, hvPt]
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  field_simp
  ring

end Assembly

end AlonTarsiFourP
