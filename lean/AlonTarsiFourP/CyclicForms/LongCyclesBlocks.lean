/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.WindingsPhi

/-!
# Long cycles as block circulants (Cor. 3.9)

* `cycT n m`: the cyclic `n × n` table with the entry `m_j` at `(i, i + j)`, `0 ≤ j < p`.
* `phiE : ℤ/c × ℤ/p ≃ ℤ/(pc)`, `(i, a) ↦ i + c a`. In these coordinates `cycT (pc) m` is the block circulant table
  `M(m')` with `m'_(i,i')(k) = m_(st(i,i',k))`, `st(i,i',k) = (i' + c k) - i ∈ ℤ/(pc)` (`cycT_submatrix`).
* `st_eq_iff`: for `j < p ≤ c`, `st(i,i',k) = j` iff `i' = i + j` in `ℤ/c` and `k = ⌊(i+j)/c⌋`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- A seed extended by zeros to `ℕ`. -/
def mN (m : Fin p → ℕ) (k : ℕ) : ℕ := if h : k < p then m ⟨k, h⟩ else 0

/-- The cyclic table `C_n(m)` with the entries `m_j` at `(i, i + j)`. -/
def cycT (n : ℕ) (m : Fin p → ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j => mN m (j - i).val

lemma cycT_p (m : Fin p → ℕ) : cycT p m = circ m := by
  ext i j
  simp [cycT, circ, mN, (j - i).isLt]

variable {c : ℕ} [NeZero c]

/-- The coordinates `(i, a) ↦ i + c a`. -/
def phiE : Fin c × Fin p ≃ Fin (p * c) := (Equiv.prodComm _ _).trans finProdFinEquiv

lemma phiE_val (x : Fin c × Fin p) : (phiE x).val = x.1.val + c * x.2.val := by
  simp [phiE, finProdFinEquiv]

lemma phiE_lt (x : Fin c × Fin p) : x.1.val + c * x.2.val < p * c := by
  rw [← phiE_val]; exact (phiE x).isLt

/-- The step `st(i,i',k)`. -/
def stc (i i' : Fin c) (k : Fin p) : ℕ := (phiE (i', k) - phiE (i, 0)).val

lemma phiE_sub (i i' : Fin c) (a a' : Fin p) :
    phiE (i', a') - phiE (i, a) = phiE (i', a' - a) - phiE (i, 0) := by
  rw [sub_eq_sub_iff_add_eq_add]
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, phiE_val, phiE_val, phiE_val, phiE_val]
  simp only [Fin.val_zero, mul_zero, add_zero]
  have ha := a.isLt
  have hsub : (a' - a).val = (p - a.val + a'.val) % p := by rw [Fin.sub_def]
  rw [hsub]
  have h1 : c * ((p - a.val + a'.val) % p) = c * (p - a.val + a'.val) % (p * c) := by
    rw [mul_comm p c, Nat.mul_mod_mul_left]
  have e : c * (p - a.val + a'.val) + c * a.val = p * c + c * a'.val := by
    rw [← mul_add, mul_comm p c, ← mul_add]; congr 1; omega
  have e2 : ((c * (p - a.val + a'.val) : ℕ) : ZMod (p * c)) = ((c * a'.val : ℕ) : ZMod (p * c)) -
      ((c * a.val : ℕ) : ZMod (p * c)) := by
    have := congrArg (Nat.cast : ℕ → ZMod (p * c)) e
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at this
    exact eq_sub_of_add_eq this
  rw [h1, ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add, ZMod.natCast_mod]
  rw [e2]
  ring

/-- The block seeds of the long cycle. -/
def mBlk (m : Fin p → ℕ) : Fin c → Fin c → Fin p → ℕ := fun i i' k => mN m (stc i i' k)

lemma cycT_submatrix (m : Fin p → ℕ) :
    (cycT (p * c) m).submatrix phiE phiE = blockT (mBlk (c := c) m) := by
  ext x y
  simp only [Matrix.submatrix_apply, cycT, blockT, mBlk, stc]
  rw [← phiE_sub]

lemma stc_eq_iff (hpc : p ≤ c) (i i' : Fin c) (k : Fin p) (j : ℕ) (hj : j < p) :
    stc i i' k = j ↔ i'.val = (i.val + j) % c ∧ k.val = (i.val + j) / c := by
  have hi := i.isLt
  have hi' := i'.isLt
  have hk := k.isLt
  have hc := NeZero.pos c
  have hlt : i.val + j < p * c := by nlinarith [hp.out.two_le]
  rw [stc, Fin.sub_def]
  simp only [phiE_val, Fin.val_zero, mul_zero, add_zero]
  constructor
  · intro h
    have hlt' := phiE_lt (i', k)
    simp only at hlt'
    have h2 : i'.val + c * k.val = i.val + j := by
      by_cases hle : i.val ≤ i'.val + c * k.val
      · rw [show p * c - i.val + (i'.val + c * k.val) = (i'.val + c * k.val - i.val) + p * c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    constructor
    · rw [← h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
    · rw [← h2, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hi', zero_add]
  · rintro ⟨h1, h2⟩
    have h3 : i'.val + c * k.val = i.val + j := by
      rw [h1, h2]; exact Nat.mod_add_div _ _
    rw [h3, show p * c - i.val + (i.val + j) = j + p * c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by
      nlinarith [hp.out.two_le])]

end AlonTarsiFourP
