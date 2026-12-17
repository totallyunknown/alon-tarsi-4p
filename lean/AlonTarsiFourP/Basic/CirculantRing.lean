/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The ring of circulant matrices

For a commutative ring `S`, the `p × p` circulant matrices (`M_(r+1, c+1) = M_(r, c)`) form a commutative subring
`circSub S` of the matrices; it is the group ring `S[C_p]` in the regular representation. `CircA p S` carries the
induced commutative ring structure.

* `circ_apply_eq`: `M_(r, c) = M_(0, c - r)`.
* `circOf v`: the circulant matrix of a seed `v`, `C(v)_(r, c) = v_(c - r)`.
-/

namespace AlonTarsiFourP

open Finset Matrix
open Fin.NatCast

variable (p : ℕ) [NeZero p] (S : Type*) [CommRing S]

/-- The circulant matrices. -/
def circSub : Subring (Matrix (Fin p) (Fin p) S) where
  carrier := {M | ∀ r c, M (r + 1) (c + 1) = M r c}
  mul_mem' {M N} hM hN r c := by
    simp only [Set.mem_setOf_eq] at hM hN
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun t => ?_).symm
    simp only [Equiv.coe_addRight, hM, hN]
  one_mem' r c := by
    simp only [Matrix.one_apply, add_left_inj]
  add_mem' {M N} hM hN r c := by
    simp only [Set.mem_setOf_eq] at hM hN
    simp [hM, hN]
  zero_mem' r c := rfl
  neg_mem' {M} hM r c := by
    simp only [Set.mem_setOf_eq] at hM
    simp [hM]

variable {p S}

lemma circ_add_nat {M : Matrix (Fin p) (Fin p) S} (hM : M ∈ circSub p S) (r c : Fin p) (n : ℕ) :
    M (r + (n : Fin p)) (c + (n : Fin p)) = M r c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact (hM _ _).trans ih

lemma circ_apply_eq {M : Matrix (Fin p) (Fin p) S} (hM : M ∈ circSub p S) (r c : Fin p) : M r c = M 0 (c - r) := by
  have := circ_add_nat hM 0 (c - r) (r : ℕ)
  rw [Fin.cast_val_eq_self, zero_add, sub_add_cancel] at this
  exact this

lemma circ_mul_comm {M N : Matrix (Fin p) (Fin p) S} (hM : M ∈ circSub p S) (hN : N ∈ circSub p S) :
    M * N = N * M := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv ((Equiv.neg (Fin p)).trans (Equiv.addRight (r + c))) _ _ fun t => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [circ_apply_eq hM r t, circ_apply_eq hN t c, circ_apply_eq hN r (-t + (r + c)),
    circ_apply_eq hM (-t + (r + c)) c, mul_comm]
  congr 2 <;> abel

variable (p S) in
/-- The commutative ring of circulant matrices. -/
abbrev CircA := ↥(circSub p S)

instance : CommRing (CircA p S) :=
  { (inferInstance : Ring (CircA p S)) with
    mul_comm := fun a b => Subtype.ext (circ_mul_comm a.2 b.2) }

/-- The circulant matrix of a seed. -/
def circOf (v : Fin p → S) : CircA p S :=
  ⟨Matrix.of fun r c => v (c - r), fun r c => by simp⟩

@[simp] lemma circOf_apply (v : Fin p → S) (r c : Fin p) : (circOf v).1 r c = v (c - r) := rfl

end AlonTarsiFourP
