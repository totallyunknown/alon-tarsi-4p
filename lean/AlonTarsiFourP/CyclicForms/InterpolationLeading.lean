/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.TopCoefficientBasis
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Leading terms of `Δ(u) φ(h(u))`

For the proof of Theorem 3.6 the pairings `[u^(b - l)] Δ(u) φ(h(u))` of Lemma 3.4 (b) and Lemma 3.5 are made
triangular in the lexicographic order of the exponents (the variable `u_0` is the largest). With
`h_r = (-1)^r e_(d-r)` (`hPoly_X_coeff`), a monomial `φ = Y^a` gives `±` a product of elementary symmetric
polynomials, whose leading exponent is known from Mathlib (`supDegree_esymmAlgHomMonomial`), and
`Δ(u)` has the leading exponent `(d-1, d-2, ..., 0)` (`supDegree_vdm`).

* `supDegree_vdm`, `leadingCoeff_vdm`: the leading term of `Δ(u)`.
* `hPoly_X_coeff`: `[t^r] ∏_k (u_k - t) = ± e_(d-r)(u)`.
* `supDegree_T`, `leadingCoeff_T_ne_zero`: the leading term of `Δ(u) ∏_r h_r(u)^(a_r)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AddMonoidAlgebra
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Delta

variable {d : ℕ}

/-- The exponent `(d-1, d-2, ..., 0)`. -/
noncomputable def deltaExp (d : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t => d - 1 - t

@[simp] lemma deltaExp_apply (t : Fin d) : deltaExp d t = d - 1 - t := rfl

lemma permExpo_le_delta (σ : Equiv.Perm (Fin d)) : toLex (permExpo 1 σ) ≤ toLex (deltaExp d) := by
  classical
  by_cases h : permExpo 1 σ = deltaExp d
  · rw [h]
  refine le_of_lt ?_
  have hS : (univ.filter fun t : Fin d => permExpo 1 σ t ≠ deltaExp d t).Nonempty := by
    by_contra hS
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hS
    exact h (Finsupp.ext fun t => by simpa using hS (mem_univ t))
  set i := (univ.filter fun t : Fin d => permExpo 1 σ t ≠ deltaExp d t).min' hS with hi
  have hi_mem := (univ.filter fun t : Fin d => permExpo 1 σ t ≠ deltaExp d t).min'_mem hS
  rw [← hi, mem_filter] at hi_mem
  have hbefore : ∀ j : Fin d, j < i → permExpo 1 σ j = deltaExp d j := by
    intro j hj
    by_contra hne
    have := (univ.filter fun t : Fin d => permExpo 1 σ t ≠ deltaExp d t).min'_le j (mem_filter.2 ⟨mem_univ _, hne⟩)
    rw [← hi] at this
    exact absurd hj (not_lt.2 this)
  rw [Finsupp.Lex.lt_iff]
  refine ⟨i, fun j hj => hbefore j hj, ?_⟩
  change permExpo 1 σ i < deltaExp d i
  have hne := hi_mem.2
  rw [permExpo_apply, one_mul, deltaExp_apply] at hne ⊢
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  exfalso
  have hlt : (σ.symm i : ℕ) < d := (σ.symm i).2
  set j : Fin d := ⟨d - 1 - (σ.symm i : ℕ), by omega⟩ with hj
  have hji : j < i := by rw [Fin.lt_def, hj]; simp only; omega
  have := hbefore j hji
  rw [permExpo_apply, one_mul, deltaExp_apply, hj] at this
  simp only at this
  have h2 : (σ.symm j : ℕ) = σ.symm i := by rw [this]; omega
  have := σ.symm.injective (Fin.ext h2)
  rw [this] at hji
  exact lt_irrefl _ hji

variable {R : Type*} [CommRing R] [Nontrivial R]

lemma mem_support_vdm {e : Fin d →₀ ℕ}
    (he : e ∈ (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).support) :
    ∃ σ : Equiv.Perm (Fin d), permExpo 1 σ = e := by
  classical
  rw [MvPolynomial.mem_support_iff, vdm_X_eq_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨σ, ?_⟩
  by_contra hne
  apply hσ
  have hcoe : (Equiv.Perm.sign σ : MvPolynomial (Fin d) R) = C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) := by simp
  rw [hcoe, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg hne, mul_zero]

lemma coeff_vdm_delta :
    (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).coeff (deltaExp d) = (-1) ^ d.choose 2 :=
  coeff_vdm_X_rev d

lemma supDegree_vdm :
    (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).supDegree toLex = toLex (deltaExp d) := by
  apply supDegree_eq_of_max
  · exact ⟨_, rfl⟩
  · rw [Function.leftInverse_invFun toLex.injective, Finsupp.mem_support_iff]
    change (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).coeff (deltaExp d) ≠ 0
    rw [coeff_vdm_delta]
    exact ((isUnit_one.neg).pow _).ne_zero
  · intro e he
    obtain ⟨σ, rfl⟩ := mem_support_vdm (R := R) he
    exact permExpo_le_delta σ

lemma leadingCoeff_vdm :
    (vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).leadingCoeff toLex = (-1) ^ d.choose 2 := by
  rw [leadingCoeff, supDegree_vdm, Function.leftInverse_invFun toLex.injective]
  exact coeff_vdm_delta

end Delta

/-! ## The coefficients of `h` and the monomials in them -/

section HCoeff

variable {d : ℕ} {R : Type*} [CommRing R]

lemma hPoly_X_coeff {r : ℕ} (hr : r ≤ d) :
    (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).coeff r =
      (-1) ^ (d + (d - r)) * esymm (Fin d) R (d - r) := by
  classical
  have h1 : hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) R)) =
      Polynomial.C ((-1) ^ d) * ((univ.val.map fun k : Fin d => (X k : MvPolynomial (Fin d) R)).map
        fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, hPoly, map_pow, map_neg, map_one]
    rw [show ((-1 : Polynomial (MvPolynomial (Fin d) R)) ^ d) = ∏ _k : Fin d, (-1) by
      rw [prod_const, card_univ, Fintype.card_fin], ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp only [Function.comp_apply]
    ring
  have hcard : Multiset.card (univ.val.map fun k : Fin d => (X k : MvPolynomial (Fin d) R)) = d := by
    rw [Multiset.card_map, ← Finset.card_def, card_univ, Fintype.card_fin]
  rw [h1, Polynomial.coeff_C_mul, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hr), hcard,
    esymm_eq_multiset_esymm, pow_add, mul_assoc]

/-- The exponents of `e_1, ..., e_d` in `∏_r h_r^(a_r)`: `t_i = a_(d-1-i)`. -/
noncomputable def tOf (a : Fin (d + 1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d => a (Fin.castSucc (Fin.rev i))

lemma esymmAlgHomMonomial_eq (t : Fin d →₀ ℕ) :
    esymmAlgHomMonomial (Fin d) t (1 : R) = ∏ i : Fin d, esymm (Fin d) R ((i : ℕ) + 1) ^ t i := by
  rw [esymmAlgHomMonomial, esymmAlgHom_apply, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]

lemma aeval_hPoly_monomial (a : Fin (d + 1) →₀ ℕ) :
    aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) R))).coeff (r : ℕ))
        (monomial a (1 : R)) =
      C ((-1) ^ (∑ r : Fin (d + 1), (d + (d - r)) * a r)) * esymmAlgHomMonomial (Fin d) (tOf a) (1 : R) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [hPoly_X_coeff (Nat.lt_succ_iff.1 (Fin.is_lt _)), mul_pow, prod_mul_distrib, ← pow_mul,
    prod_pow_eq_pow_sum, esymmAlgHomMonomial_eq]
  rw [map_pow, map_neg, map_one]
  congr 1
  rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.sub_self, esymm_zero, one_pow, mul_one]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Fin.coe_castSucc, Fin.val_rev, tOf, Finsupp.coe_equivFunOnFinite_symm,
    Fin.rev_rev]
  congr 2
  omega

end HCoeff

/-! ## The leading term of `Δ(u) ∏_r h_r^(a_r)` -/

section Leading

variable {d : ℕ}

/-- `T_a = Δ(u) ∏_r h_r(u)^(a_r)`. -/
noncomputable def Tpoly (a : Fin (d + 1) →₀ ℕ) : MvPolynomial (Fin d) (ZMod p) :=
  vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
    aeval (fun r : Fin (d + 1) => (hPoly (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p)))).coeff (r : ℕ))
      (monomial a (1 : ZMod p))

/-- The leading exponent of `T_a`: `μ_j = d - 1 - j + ∑_(i ≥ j) t_i`. -/
noncomputable def muExp (a : Fin (d + 1) →₀ ℕ) : Fin d →₀ ℕ :=
  deltaExp d + Finsupp.equivFunOnFinite.symm (Fin.accumulate d d (tOf a))

lemma supDegree_esymmM (t : Fin d →₀ ℕ) :
    (esymmAlgHomMonomial (Fin d) t (1 : ZMod p)).supDegree toLex =
      toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate d d t)) := by
  have h := supDegree_esymmAlgHomMonomial (R := ZMod p) (m := d) (r := 1) one_ne_zero t le_rfl
  rw [← toLex_ofLex ((esymmAlgHomMonomial (Fin d) t (1 : ZMod p)).supDegree toLex)]
  congr 1
  ext j
  exact congrFun h j

lemma Tpoly_eq (a : Fin (d + 1) →₀ ℕ) :
    Tpoly (p := p) a = vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) *
      (C ((-1) ^ (∑ r : Fin (d + 1), (d + (d - r)) * a r)) * esymmAlgHomMonomial (Fin d) (tOf a) (1 : ZMod p)) := by
  rw [Tpoly, aeval_hPoly_monomial]

lemma esymmM_ne_zero (t : Fin d →₀ ℕ) : esymmAlgHomMonomial (Fin d) t (1 : ZMod p) ≠ 0 := by
  rw [Ne, ← leadingCoeff_eq_zero toLex.injective, leadingCoeff_esymmAlgHomMonomial _ le_rfl]
  exact one_ne_zero

lemma leadingCoeff_CM (ε : ZMod p) (t : Fin d →₀ ℕ) :
    (C ε * esymmAlgHomMonomial (Fin d) t (1 : ZMod p)).leadingCoeff toLex = ε := by
  rw [leadingCoeff_mul toLex.injective toLex_add, leadingCoeff_toLex_C,
    leadingCoeff_esymmAlgHomMonomial _ le_rfl, mul_one]

lemma supDegree_T (a : Fin (d + 1) →₀ ℕ) : (Tpoly (p := p) a).supDegree toLex = toLex (muExp a) := by
  have hε : ((-1 : ZMod p) ^ (∑ r : Fin (d + 1), (d + (d - r)) * a r)) ≠ 0 :=
    ((isUnit_one.neg).pow _).ne_zero
  have hv : vdm (fun i : Fin d => (X i : MvPolynomial (Fin d) (ZMod p))) ≠ 0 :=
    (isRegular_vdm_X (S := ZMod p) d).ne_zero
  have hM : C ((-1) ^ (∑ r : Fin (d + 1), (d + (d - r)) * a r)) * esymmAlgHomMonomial (Fin d) (tOf a) (1 : ZMod p)
      ≠ 0 := by
    rw [Ne, ← leadingCoeff_eq_zero toLex.injective, leadingCoeff_CM]; exact hε
  rw [Tpoly_eq, supDegree_mul toLex.injective toLex_add ?_ hv hM, supDegree_vdm,
    supDegree_mul toLex.injective toLex_add ?_ (by simpa using hε) (esymmM_ne_zero _), supDegree_toLex_C,
    supDegree_esymmM, zero_add, muExp, toLex_add]
  · rw [leadingCoeff_toLex_C, leadingCoeff_esymmAlgHomMonomial _ le_rfl, mul_one]; exact hε
  · rw [leadingCoeff_vdm, leadingCoeff_CM]
    exact mul_ne_zero ((isUnit_one.neg).pow _).ne_zero hε

lemma coeff_T_muExp_ne_zero (a : Fin (d + 1) →₀ ℕ) : (Tpoly (p := p) a).coeff (muExp a) ≠ 0 := by
  have hε : ((-1 : ZMod p) ^ (∑ r : Fin (d + 1), (d + (d - r)) * a r)) ≠ 0 :=
    ((isUnit_one.neg).pow _).ne_zero
  have hlc : (Tpoly (p := p) a).leadingCoeff toLex ≠ 0 := by
    rw [Tpoly_eq, leadingCoeff_mul toLex.injective toLex_add, leadingCoeff_vdm, leadingCoeff_CM]
    exact mul_ne_zero ((isUnit_one.neg).pow _).ne_zero hε
  rwa [leadingCoeff, supDegree_T, Function.leftInverse_invFun toLex.injective] at hlc

lemma coeff_T_eq_zero_of_lt (a : Fin (d + 1) →₀ ℕ) {ν : Fin d →₀ ℕ} (h : toLex (muExp a) < toLex ν) :
    (Tpoly (p := p) a).coeff ν = 0 := by
  refine coeff_eq_zero_of_not_le_supDegree (D := toLex) ?_
  rw [supDegree_T]
  exact not_le.2 h

end Leading

/-! ## The index vectors -/

section Index

variable {d : ℕ}

lemma mem_basisIndex {l : Fin d → ℕ} :
    l ∈ basisIndex p d ↔ (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) ∧ StrictMono l := by
  simp [basisIndex, Fintype.mem_piFinset]

lemma strictMono_add_le {l : Fin d → ℕ} (hl : StrictMono l) :
    ∀ (k : ℕ) (i j : Fin d), (j : ℕ) = i + k → l i + k ≤ l j := by
  intro k
  induction k with
  | zero => intro i j h; rw [add_zero, show i = j from Fin.ext (by omega)]
  | succ k ih =>
    intro i j h
    have hk : (i : ℕ) + k < d := by omega
    have h1 := ih i ⟨i + k, hk⟩ rfl
    have h2 : l ⟨i + k, hk⟩ < l j := hl (by rw [Fin.lt_def]; simp only; omega)
    omega

lemma basisIndex_bounds {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) (j : Fin d) :
    (j : ℕ) + 1 ≤ l j ∧ l j + (d - 1 - j) ≤ p - 1 := by
  rw [mem_basisIndex] at hl
  have h0 : 0 < d := Fin.pos j
  have a1 := strictMono_add_le hl.2 j ⟨0, h0⟩ j (by simp)
  have a2 := strictMono_add_le hl.2 (d - 1 - j) j ⟨d - 1, by omega⟩ (by simp only; omega)
  have b1 := (hl.1 ⟨0, h0⟩).1
  have b2 := (hl.1 ⟨d - 1, by omega⟩).2
  constructor <;> omega

/-- The exponent `b - l` of Lemma 3.4 (b). -/
noncomputable def nuExp (p : ℕ) (l : Fin d → ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => p - 1 - l j

/-- `s_j = (b - l_j) - (d - 1 - j)`. -/
def sOf (p : ℕ) (l : Fin d → ℕ) : Fin d → ℕ := fun j => (p - 1 - l j) - (d - 1 - j)

lemma sOf_antitone {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) : Antitone (sOf p l) := by
  intro i j hij
  have hm := (mem_basisIndex.1 hl).2
  have := strictMono_add_le hm ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := hij; omega)
  have hb := basisIndex_bounds hl j
  have hb' := basisIndex_bounds hl i
  have : (i : ℕ) ≤ j := hij
  simp only [sOf]
  omega

/-- The exponents of `e_1, ..., e_d` belonging to `l`. -/
noncomputable def tL (p : ℕ) (l : Fin d → ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.invAccumulate d d (sOf p l))

/-- The exponent `a(l)` of the test form `φ = Y^a(l)`. -/
noncomputable def aOf (p : ℕ) (l : Fin d → ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r =>
    if h : (r : ℕ) < d then tL p l (Fin.rev ⟨r, h⟩) else (p - 1 - d) - ∑ i : Fin d, tL p l i

lemma tOf_aOf (l : Fin d → ℕ) : tOf (aOf p l) = tL p l := by
  ext i
  simp only [tOf, aOf, Finsupp.coe_equivFunOnFinite_symm, Fin.coe_castSucc, Fin.val_rev]
  rw [dif_pos (by omega)]
  congr 1
  ext; simp only [Fin.val_rev]; omega

lemma accumulate_tL {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) :
    Fin.accumulate d d (tL p l) = sOf p l := by
  rw [tL, Finsupp.coe_equivFunOnFinite_symm]
  exact Fin.accumulate_invAccumulate le_rfl (sOf_antitone hl)

lemma muExp_aOf {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) : muExp (aOf p l) = nuExp p l := by
  ext j
  rw [muExp, tOf_aOf, accumulate_tL hl, Finsupp.add_apply, deltaExp_apply]
  simp only [Finsupp.coe_equivFunOnFinite_symm, nuExp, sOf]
  have := basisIndex_bounds hl j
  omega

lemma sum_tL {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) (hd : 0 < d) :
    ∑ i : Fin d, tL p l i = sOf p l ⟨0, hd⟩ := by
  rw [← accumulate_tL hl, Fin.accumulate_apply]
  refine (sum_congr ?_ fun _ _ => rfl).symm
  ext i; simp

lemma degree_aOf {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) (hd : 0 < d) :
    ∑ r : Fin (d + 1), aOf p l r = p - 1 - d := by
  rw [Fin.sum_univ_castSucc]
  simp only [aOf, Finsupp.coe_equivFunOnFinite_symm, Fin.coe_castSucc, Fin.val_last, lt_irrefl, dif_neg,
    not_false_eq_true, Fin.is_lt, dif_pos]
  have h1 : ∑ i : Fin d, tL p l (Fin.rev ⟨(Fin.castSucc i : ℕ), by simp⟩) = ∑ i : Fin d, tL p l i := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply]
    congr 1
  simp only [Fin.coe_castSucc] at h1
  rw [h1, sum_tL hl hd]
  have := basisIndex_bounds hl ⟨0, hd⟩
  simp only [sOf]
  omega

lemma isHomogeneous_aOf {l : Fin d → ℕ} (hl : l ∈ basisIndex p d) (hd : 0 < d) :
    (monomial (aOf p l) (1 : ZMod p)).IsHomogeneous (p - 1 - d) := by
  refine isHomogeneous_monomial _ ?_
  rw [Finsupp.degree, ← degree_aOf hl hd]
  exact Finset.sum_subset (subset_univ _) fun r _ hr => by simpa using hr

end Index

/-! ## Every test exponent comes from an index vector -/

section Cover

variable {d : ℕ}

lemma accumulate_antitone (t : Fin d → ℕ) : Antitone (Fin.accumulate d d t) := by
  intro i j hij
  simp only [Fin.accumulate_apply]
  refine sum_le_sum_of_subset fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact le_trans (Fin.le_def.1 hij) hx

lemma accumulate_le_sum (t : Fin d → ℕ) (j : Fin d) : Fin.accumulate d d t j ≤ ∑ i, t i := by
  rw [Fin.accumulate_apply]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma invAccumulate_accumulate (t : Fin d → ℕ) : Fin.invAccumulate d d (Fin.accumulate d d t) = t :=
  Fin.accumulate_injective le_rfl (Fin.accumulate_invAccumulate le_rfl (accumulate_antitone t))

lemma sum_tOf (a : Fin (d + 1) →₀ ℕ) : ∑ i : Fin d, tOf a i = ∑ r : Fin d, a (Fin.castSucc r) := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp [tOf]

/-- Every exponent `a` of degree `b - d` is `a(l)` for an index vector `l`. -/
lemma exists_aOf (hd : 0 < d) (hdp : d ≤ p - 1) (a : Fin (d + 1) →₀ ℕ) (ha : ∑ r : Fin (d + 1), a r = p - 1 - d) :
    ∃ l ∈ basisIndex p d, aOf p l = a := by
  have hp1 := hp.out.one_lt
  set t := tOf a with ht
  set s := Fin.accumulate d d t with hs
  have hsum : ∑ i : Fin d, t i + a (Fin.last d) = p - 1 - d := by
    rw [ht, sum_tOf, ← ha, Fin.sum_univ_castSucc]
  have hsle : ∀ j, s j ≤ p - 1 - d := fun j => by
    have := accumulate_le_sum t j; rw [← hs] at this; omega
  refine ⟨fun j => p - 1 - (s j + (d - 1 - j)), ?_, ?_⟩
  · rw [mem_basisIndex]
    refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · have := hsle i; have := i.2; omega
    · omega
    · have h1 : s j ≤ s i := accumulate_antitone t (le_of_lt hij)
      have h2 : (i : ℕ) < j := hij
      have := hsle i
      have := j.2
      simp only
      omega
  · have hsOf : sOf p (fun j => p - 1 - (s j + (d - 1 - j))) = s := by
      funext j
      simp only [sOf]
      have := hsle j; have := j.2
      omega
    have htL : tL p (fun j => p - 1 - (s j + (d - 1 - j))) = t := by
      rw [tL, hsOf, hs, invAccumulate_accumulate]
      ext i; rfl
    ext r
    simp only [aOf, Finsupp.coe_equivFunOnFinite_symm, htL]
    split_ifs with hr
    · simp only [ht, tOf, Finsupp.coe_equivFunOnFinite_symm, Fin.rev_rev]
      rfl
    · have hr' : r = Fin.last d := Fin.ext (by have := r.2; simp only [Fin.val_last]; omega)
      rw [hr']
      omega

end Cover

end AlonTarsiFourP
