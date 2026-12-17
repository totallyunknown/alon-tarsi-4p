/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.PhiInertOrbits

/-!
# `Φ` of a product of linear forms in a block row

For inert polynomials `c_x`, `x = (u, e) ∈ κ × ℤ/p` (`GPhi_prod_linear`):
`Φ(∏_a ∑_x Y_(a,(u,a+e)) c_x) = ∑_x y_x c_x^p`. Only the constant choices of `x` give monomials fixed by the
rotation.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Decomp

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The `α`-part of an exponent on `α ⊕ β`. -/
noncomputable def partL (N : α ⊕ β →₀ ℕ) : α →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => N (Sum.inl a)

/-- The `β`-part of an exponent on `α ⊕ β`. -/
noncomputable def partR (N : α ⊕ β →₀ ℕ) : β →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b => N (Sum.inr b)

@[simp] lemma partL_apply (N : α ⊕ β →₀ ℕ) (a : α) : partL N a = N (Sum.inl a) := rfl
@[simp] lemma partR_apply (N : α ⊕ β →₀ ℕ) (b : β) : partR N b = N (Sum.inr b) := rfl

lemma decomp_sum (N : α ⊕ β →₀ ℕ) :
    N = Finsupp.mapDomain Sum.inl (partL N) + Finsupp.mapDomain Sum.inr (partR N) := by
  ext v
  rcases v with a | b
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_apply_inl]
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, mapDomain_inl_apply_inr]

lemma coeff_rename_inl_mul_inr' {R : Type*} [CommSemiring R] (F : MvPolynomial α R) (Q : MvPolynomial β R)
    (N : α ⊕ β →₀ ℕ) :
    (rename Sum.inl F * rename Sum.inr Q).coeff N = F.coeff (partL N) * Q.coeff (partR N) := by
  conv_lhs => rw [decomp_sum N]
  exact coeff_rename_inl_mul_inr F Q _ _

end Decomp

section Linear

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma prod_X_eq_monomial {τ : Type*} [DecidableEq τ] (f : Fin p → τ) :
    (∏ a : Fin p, (X (f a) : MvPolynomial τ (ZMod p))) = monomial (∑ a, Finsupp.single (f a) 1) 1 := by
  rw [monomial_sum_one]; rfl

/-- **`Φ` of a product of linear forms**: `Φ(∏_a ∑_x Y_(a,(u,a+e)) c_x) = ∑_x y_x c_x^p`. -/
theorem GPhi_prod_linear (c : κ × Fin p → MvPolynomial ι (ZMod p)) :
    GPhi (∏ a : Fin p, ∑ x : κ × Fin p,
        (X (Sum.inl (a, (x.1, a + x.2))) : MvPolynomial (GV p κ ι) (ZMod p)) * rename Sum.inr (c x)) =
      ∑ x : κ × Fin p, X (Sum.inl x) * rename Sum.inr (c x ^ p) := by
  classical
  rw [Fintype.prod_sum]
  have hterm : ∀ ch : Fin p → κ × Fin p,
      (∏ a : Fin p, (X (Sum.inl (a, ((ch a).1, a + (ch a).2))) : MvPolynomial (GV p κ ι) (ZMod p)) *
        rename Sum.inr (c (ch a))) =
      rename Sum.inl (monomial (∑ a, Finsupp.single (a, ((ch a).1, a + (ch a).2)) 1) 1) *
        rename Sum.inr (∏ a, c (ch a)) := by
    intro ch
    rw [prod_mul_distrib, ← prod_X_eq_monomial, map_prod, map_prod]
    simp only [rename_X]
  simp only [hterm]
  ext μ
  rw [coeff_GPhi, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [coeff_rename_inl_mul_inr', coeff_monomial]
  -- the right side
  have hR : ∀ x : κ × Fin p, (X (Sum.inl x) * rename Sum.inr (c x ^ p) : MvPolynomial (GT p κ ι) (ZMod p)).coeff μ =
      if Finsupp.single x 1 = partL μ then (c x ^ p).coeff (partR μ) else 0 := by
    intro x
    rw [show (X (Sum.inl x) : MvPolynomial (GT p κ ι) (ZMod p)) = rename Sum.inl (monomial (Finsupp.single x 1) 1) by
      rw [rename_monomial, Finsupp.mapDomain_single]; rfl, coeff_rename_inl_mul_inr', coeff_monomial]
    split_ifs <;> simp
  simp only [hR]
  -- the left side: only constant choices contribute
  have hparts : ∀ (a : Fin p) (x : κ × Fin p), (partL (Gunpsi μ)) (a, x) = μ (Sum.inl (x.1, x.2 - a)) := by
    intro a x; rfl
  have hconst : ∀ ch : Fin p → κ × Fin p, (∑ a, Finsupp.single (a, ((ch a).1, a + (ch a).2)) 1 = partL (Gunpsi μ)) →
      ∀ a b, ch a = ch b := by
    intro ch h a b
    have hb : μ (Sum.inl (ch b)) = 1 := by
      have := congrArg (fun f : Fin p × (κ × Fin p) →₀ ℕ => f (b, ((ch b).1, b + (ch b).2))) h
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hparts, add_sub_cancel_left] at this
      rw [sum_eq_single b (fun a' _ ha' => if_neg (fun h' => ha' (Prod.mk.inj h').1))
        (by simp), if_pos rfl] at this
      exact this.symm
    have := congrArg (fun f : Fin p × (κ × Fin p) →₀ ℕ => f (a, ((ch b).1, a + (ch b).2))) h
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hparts, add_sub_cancel_left, hb] at this
    rw [sum_eq_single a (fun a' _ ha' => if_neg (fun h' => ha' (Prod.mk.inj h').1)) (by simp)] at this
    by_cases h1 : (a, ((ch a).1, a + (ch a).2)) = (a, ((ch b).1, a + (ch b).2))
    · have h2 := (Prod.mk.inj h1).2
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      exact Prod.ext h3 (add_left_cancel h4)
    · rw [if_neg h1] at this
      exact absurd this zero_ne_one
  have hcond : ∀ y0 : κ × Fin p, (∑ a, Finsupp.single (a, ((fun _ : Fin p => y0) a).1,
      a + ((fun _ : Fin p => y0) a).2) 1 = partL (Gunpsi μ)) ↔ Finsupp.single y0 1 = partL μ := by
    intro y0
    constructor
    · intro h
      ext x
      have := congrArg (fun f : Fin p × (κ × Fin p) →₀ ℕ => f (0, (x.1, x.2))) h
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hparts, sub_zero] at this
      rw [sum_eq_single 0 (fun a' _ ha' => if_neg (fun h' => ha' (Prod.mk.inj h').1)) (by simp)] at this
      rw [partL_apply, ← this, Finsupp.single_apply]
      simp only [zero_add, Prod.mk.injEq, true_and]
      by_cases hx : y0 = x
      · rw [if_pos hx, if_pos ⟨by rw [hx], by rw [hx]⟩]
      · rw [if_neg hx, if_neg (fun h' => hx (Prod.ext h'.1 h'.2))]
    · intro h
      ext ⟨a, x⟩
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hparts]
      rw [sum_eq_single a (fun a' _ ha' => if_neg (fun h' => ha' (Prod.mk.inj h').1)) (by simp)]
      have := congrArg (fun f : κ × Fin p →₀ ℕ => f (x.1, x.2 - a)) h
      simp only [partL_apply, Finsupp.single_apply] at this
      rw [← this]
      simp only [Prod.mk.injEq, true_and]
      by_cases hx : (y0.1, a + y0.2) = x
      · rw [if_pos hx, if_pos (by rw [← hx]; ext <;> simp)]
      · rw [if_neg hx, if_neg]
        intro h'
        apply hx
        rw [h']; ext <;> simp
  have hpartR : partR (Gunpsi μ) = partR μ := by ext j; rfl
  rw [← sum_subset (subset_univ (univ.image fun y0 : κ × Fin p => fun _ : Fin p => y0))]
  · rw [sum_image (fun a _ b _ h => by
      have := congrFun h 0; exact this)]
    refine sum_congr rfl fun y0 _ => ?_
    simp only [hpartR, prod_const, card_univ, Fintype.card_fin]
    rw [ite_mul, one_mul, zero_mul]
    exact if_congr (hcond y0) rfl rfl
  · intro ch _ hch
    rw [ite_mul, one_mul, zero_mul, if_neg]
    intro h
    apply hch
    rw [mem_image]
    exact ⟨ch 0, mem_univ _, funext fun a => (hconst ch h a 0).symm⟩

end Linear

end AlonTarsiFourP
