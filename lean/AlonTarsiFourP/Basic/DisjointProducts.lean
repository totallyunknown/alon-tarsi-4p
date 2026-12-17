/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.RowIdentity

/-!
# Coefficients of products in disjoint sets of variables

For polynomials `Q_i` in the variables `(i, c)`, `c ∈ I`, of the row `i`, the coefficient of a monomial in
`∏_i Q_i` is the product of the coefficients of its rows (`coeff_prod_rename`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {σ R : Type*} [CommRing R]

lemma coeff_mul_disjoint [DecidableEq σ] (P Q : MvPolynomial σ R) (S : Set σ) [DecidablePred (· ∈ S)]
    (hP : ∀ m ∈ P.support, ∀ v, v ∉ S → m v = 0) (hQ : ∀ m ∈ Q.support, ∀ v, v ∈ S → m v = 0)
    (m : σ →₀ ℕ) : (P * Q).coeff m = P.coeff (m.filter (· ∈ S)) * Q.coeff (m.filter (· ∉ S)) := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (m.filter (· ∈ S), m.filter (· ∉ S))]
  · intro ab hab hne
    by_contra hz
    have ha : ab.1 ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hz)
    have hb : ab.2 ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hz)
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    apply hne
    ext v <;> simp only [Finsupp.filter_apply]
    · by_cases hv : v ∈ S
      · rw [if_pos hv, ← hsum, Finsupp.add_apply, hQ _ hb v hv, add_zero]
      · rw [if_neg hv, hP _ ha v hv]
    · by_cases hv : v ∈ S
      · rw [if_neg (not_not.mpr hv), hQ _ hb v hv]
      · rw [if_pos hv, ← hsum, Finsupp.add_apply, hP _ ha v hv, zero_add]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finsupp.filter_add_filter_not m _)) h

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

/-- The row `i` of an exponent vector on `[k] × I`. -/
noncomputable def rowExp (m : Fin k × I →₀ ℕ) (i : Fin k) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => m (i, c)

lemma support_rename_row (i : Fin k) (Q : MvPolynomial I R) :
    ∀ m ∈ (rename (Prod.mk i) Q).support, ∀ v : Fin k × I, v.1 ≠ i → m v = 0 := by
  classical
  intro m hm v hv
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨c, rfl⟩
  exact hv rfl

/-- **Coefficients of row products.** -/
theorem coeff_prod_rename (s : Finset (Fin k)) (Q : Fin k → MvPolynomial I R) (m : Fin k × I →₀ ℕ) :
    (∏ i ∈ s, rename (Prod.mk i) (Q i)).coeff m =
      if ∀ v : Fin k × I, v.1 ∉ s → m v = 0 then ∏ i ∈ s, (Q i).coeff (rowExp m i) else 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, coeff_one, Finset.notMem_empty, not_false_eq_true, true_implies]
    by_cases h : m = 0
    · rw [if_pos h.symm, if_pos (fun v => by rw [h]; rfl)]
    · rw [if_neg (Ne.symm h), if_neg]
      intro h'; apply h; ext v; exact h' v
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hrest : ∀ m' ∈ (∏ i ∈ s, rename (Prod.mk i) (Q i)).support, ∀ v : Fin k × I, v ∈ {v : Fin k × I | v.1 = a} →
        m' v = 0 := by
      intro m' hm' v hv
      rw [MvPolynomial.mem_support_iff, ih] at hm'
      split_ifs at hm' with hc
      · exact hc v (by rw [hv]; exact ha)
      · exact absurd rfl hm'
    rw [coeff_mul_disjoint _ _ {v : Fin k × I | v.1 = a} (fun m' hm' v hv => support_rename_row a (Q a) m' hm' v hv)
      hrest, ih]
    have hfa : m.filter (· ∈ {v : Fin k × I | v.1 = a}) = (rowExp m a).mapDomain (Prod.mk a) := by
      ext ⟨i, c⟩
      rw [Finsupp.filter_apply]
      by_cases hi : i = a
      · subst hi
        rw [if_pos (show (i, c) ∈ {v : Fin k × I | v.1 = i} from rfl),
          Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective i)]
        rfl
      · rw [if_neg (show (i, c) ∉ {v : Fin k × I | v.1 = a} from hi), Finsupp.mapDomain_of_notMem_range]
        rintro ⟨c', hc'⟩
        exact hi (congrArg Prod.fst hc').symm
    rw [hfa, coeff_rename_mapDomain _ (Prod.mk_right_injective a)]
    have hrow : ∀ i ∈ s, rowExp (m.filter (· ∉ {v : Fin k × I | v.1 = a})) i = rowExp m i := by
      intro i hi
      ext c
      simp only [rowExp, Finsupp.coe_equivFunOnFinite_symm, Finsupp.filter_apply, Set.mem_setOf_eq]
      rw [if_pos (fun h : i = a => ha (by rw [← h]; exact hi))]
    rw [Finset.prod_congr rfl fun i hi => by rw [hrow i hi], Finset.prod_insert ha]
    have hcond : (∀ v : Fin k × I, v.1 ∉ s → (m.filter (· ∉ {v : Fin k × I | v.1 = a})) v = 0) ↔
        ∀ v : Fin k × I, v.1 ∉ insert a s → m v = 0 := by
      constructor
      · intro h v hv
        have := h v (fun h' => hv (Finset.mem_insert_of_mem h'))
        rwa [Finsupp.filter_apply, if_pos (show v ∉ {v : Fin k × I | v.1 = a} from fun h' => hv (by
          have h'' : v.1 = a := h'
          rw [h'']; exact Finset.mem_insert_self a s))] at this
      · intro h v hv
        rw [Finsupp.filter_apply]
        split_ifs with h1
        · rfl
        · exact h v (by rw [Finset.mem_insert]; push Not; exact ⟨h1, hv⟩)
    by_cases hc : ∀ v : Fin k × I, v.1 ∉ insert a s → m v = 0
    · rw [if_pos (hcond.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]

end AlonTarsiFourP
