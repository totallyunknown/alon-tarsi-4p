/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.TruncatedRing

/-!
# The raising operator on the forms `𝒫_l(A)`

Over the truncated moment ring, with `A` the moment series and `R` the raising operator (`raisingT`):

* `raisingT_Pprod`: `R 𝒫_l = ∑_i (1 - l_i) 𝒫_(l - e_i)` (Lemma 3.4 (d) with `j = 0`, since `R A = A'`).
* `Pprod_eq_zero_of_eq`: `𝒫_l = 0` if two entries of `l` agree (alternation, `p` odd).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The raising operator `R` on the truncated moment ring. -/
noncomputable def raisingT : Derivation (ZMod p) (TruncRing (Fin p) p) (TruncRing (Fin p) p) :=
  descend (raising p)

/-- A derivation mapping the generators of an ideal into it maps the ideal into itself. -/
lemma derivation_mem_span {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (s : Set A) (hs : ∀ x ∈ s, D x ∈ Ideal.span s) : ∀ x ∈ Ideal.span s, D x ∈ Ideal.span s := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · exact hs
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  · intro r a ha hDa
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hDa) (Ideal.mul_mem_right _ _ ha)

lemma raisingT_augIdeal : ∀ x ∈ augIdeal (Fin p) p, raisingT p x ∈ augIdeal (Fin p) p := by
  refine derivation_mem_span _ _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  rw [raisingT, descend_mkT, raising_X]
  split_ifs
  · rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · rw [map_zero]; exact Ideal.zero_mem _

lemma raisingT_coeff (n : ℕ) (hn : n < p) :
    raisingT p ((momentSeriesT p).coeff n) =
      (Polynomial.X ^ 0 * Polynomial.derivative (momentSeriesT p)).coeff n := by
  rw [pow_zero, one_mul, Polynomial.coeff_derivative, momentSeriesT_coeff, momentSeriesT_coeff, dif_pos hn,
    raisingT, descend_mkT, raising_X]
  simp only
  by_cases h : n + 1 < p
  · rw [dif_pos h, dif_pos h, map_mul,
      show (C (((n + 1 : ℕ) : ZMod p)) : MvPolynomial (Fin p) (ZMod p)) = ((n + 1 : ℕ) : MvPolynomial _ _) from
        map_natCast C _, map_natCast]
    push_cast; ring
  · rw [dif_neg h, dif_neg h, map_zero, zero_mul]

/-- `R 𝒫_l = ∑_i (1 - l_i) 𝒫_(l - e_i)` for `1 ≤ l_i ≤ b`. -/
lemma raisingT_Pprod {d : ℕ} (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    raisingT p (Pprod p l (momentSeriesT p)) =
      ∑ i : Fin d, algebraMap (ZMod p) (TruncRing (Fin p) p) ((1 : ZMod p) - (l i : ZMod p)) *
        Pprod p (Function.update l i (l i - 1)) (momentSeriesT p) := by
  classical
  rw [nilpotentD p hp.out _ (augIdeal (Fin p) p) (momentSeriesT p) momentSeriesT_nilp (raisingT p) 0
    raisingT_augIdeal raisingT_coeff d l hl]
  refine sum_congr rfl fun i _ => ?_
  have hle : l i ≤ ((i : ℕ) + 1) * p :=
    le_trans (hl i).2 (le_trans (Nat.sub_le p 1) (Nat.le_mul_of_pos_left p (Nat.succ_pos _)))
  have hidx : ((i : ℕ) + 1) * p - l i + 1 - 0 = ((i : ℕ) + 1) * p - (l i - 1) := by
    have := (hl i).1; omega
  rw [hidx]
  have hcast : ((((i : ℕ) + 1) * p - (l i - 1) : ℕ) : TruncRing (Fin p) p) =
      algebraMap (ZMod p) _ ((1 : ZMod p) - (l i : ZMod p)) := by
    rw [← map_natCast (algebraMap (ZMod p) (TruncRing (Fin p) p))]
    congr 1
    rw [Nat.cast_sub (le_trans (Nat.sub_le _ _) hle), Nat.cast_sub (hl i).1]
    push_cast; rw [ZMod.natCast_self]; ring
  rw [hcast, Pprod, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self]
  have hprod : ∏ i' ∈ univ.erase i, P p (((i' : ℕ) + 1) * p - Function.update l i (l i - 1) i') (momentSeriesT p) =
      ∏ i' ∈ univ.erase i, P p (((i' : ℕ) + 1) * p - l i') (momentSeriesT p) :=
    prod_congr rfl fun i' hi' => by rw [Function.update_of_ne (ne_of_mem_erase hi')]
  rw [hprod]
  ring

/-- `𝒫_l = 0` if two entries of `l` agree (`p` odd). -/
lemma Pprod_eq_zero_of_eq {S : Type} [CommRing S] [Algebra (ZMod p) S] {I : Ideal S} {A : Polynomial S}
    (hIA : NilpHyp p I A) (hp2 : p ≠ 2) {d : ℕ} (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1)
    {a b : Fin d} (hab : a ≠ b) (heq : l a = l b) : Pprod p l A = 0 := by
  have h := ((nilpotentB p hp.out S I A hIA d).2.1) l (Equiv.swap a b) hl
  have hl' : l ∘ Equiv.swap a b = l := by
    funext i
    show l (Equiv.swap a b i) = l i
    by_cases hia : i = a
    · subst hia; rw [Equiv.swap_apply_left, heq]
    · by_cases hib : i = b
      · subst hib; rw [Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [hl', Equiv.Perm.sign_swap hab] at h
  have h2 : (2 : S) * Pprod p l A = 0 := by
    rw [Units.val_neg, Units.val_one, neg_one_zsmul] at h
    linear_combination h
  have hu : IsUnit (2 : S) := by
    rw [show (2 : S) = algebraMap (ZMod p) S 2 from (map_ofNat (algebraMap (ZMod p) S) 2).symm]
    refine IsUnit.map _ (isUnit_iff_ne_zero.2 ?_)
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
    exact hp2 this
  exact (hu.mul_right_eq_zero).1 h2

end AlonTarsiFourP
