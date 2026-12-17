/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocks

/-!
# The twisted cyclic matrix `Z_n(t)` (Cor. 3.9, Prop. 3.10)

`Zt n w` is the `n × n` matrix over `ℤ[x][t]` with the entry `x_(i,j) t^(⌊(i+j)/n⌋)` at `(i, i + j)`, `0 ≤ j ≤ w < n`,
and zeros elsewhere. Its determinant `det Z_n(t) = ∑_w z_w t^w` collects the permutations by winding.

* `det_Zt_rename_shift`: `det Z_n(t)` is invariant under the shift `x_(i,j) ↦ x_(i+1,j)` of the row index; the shifted
  matrix is conjugate to `Z_n(t)` by the diagonal matrix `diag(t^[i = n-1])`.
* `sign_addRight_of_odd`: a translation of `ℤ/n`, `n` odd, is an even permutation.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section Sign

variable {n : ℕ} [NeZero n]

lemma addRight_pow_apply (x : Fin n) (k : ℕ) (i : Fin n) : ((Equiv.addRight x) ^ k) i = i + k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, succ_nsmul]
    exact add_assoc _ _ _

/-- A translation of `ℤ/n`, `n` odd, is an even permutation. -/
lemma sign_addRight_of_odd (hn : Odd n) (x : Fin n) : Equiv.Perm.sign (Equiv.addRight x) = 1 := by
  have h1 : (Equiv.addRight x) ^ n = 1 := by
    ext i
    rw [addRight_pow_apply, Equiv.Perm.one_apply]
    have := card_nsmul_eq_zero (G := Fin n) (x := x)
    rw [Fintype.card_fin] at this
    rw [this, add_zero]
  have h2 : Equiv.Perm.sign (Equiv.addRight x) ^ n = 1 := by rw [← map_pow, h1, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight x)) with h | h
  · exact h
  · rw [h, hn.neg_one_pow] at h2
    exact absurd h2 (by decide)

end Sign

section Twist

variable (n w : ℕ) [NeZero n]

/-- The ring of the variables `x_(i,j)`. -/
abbrev RX := MvPolynomial (Fin n × Fin (w + 1)) ℤ

variable {n w}

/-- The step `j` as an element of `ℤ/n`. -/
def stp (j : Fin (w + 1)) : Fin n := ⟨j.val % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The winding `⌊(i+j)/n⌋ ∈ {0, 1}` of the step `j` from `i`. -/
def wrapN (i : Fin n) (j : Fin (w + 1)) : ℕ := if n ≤ i.val + j.val then 1 else 0

variable (n w)

/-- The twisted cyclic matrix `Z_n(t)`. -/
noncomputable def Zt : Matrix (Fin n) (Fin n) (Polynomial (RX n w)) := fun r c =>
  ∑ j : Fin (w + 1), if c = r + stp j then Polynomial.C (X (r, j)) * Polynomial.X ^ wrapN r j else 0

variable {n w}

/-- The shift of the row index. -/
def shV (v : Fin n × Fin (w + 1)) : Fin n × Fin (w + 1) := (v.1 + 1, v.2)

/-- `[i = n - 1]`. -/
def lastI (i : Fin n) : ℕ := if i.val = n - 1 then 1 else 0

lemma val_stp (hw : w < n) (j : Fin (w + 1)) : (stp (n := n) j).val = j.val := by
  simp only [stp]
  exact Nat.mod_eq_of_lt (by omega)

/-- The winding identity `⌊(i+j)/n⌋ + [i+j = n-1] = [i = n-1] + ⌊(i+1+j)/n⌋`. -/
lemma wrapN_shift (hw : w < n) (i : Fin n) (j : Fin (w + 1)) :
    wrapN i j + lastI (i + stp j) = lastI i + wrapN (i + 1) j := by
  have hi := i.isLt
  have hj := j.isLt
  have hpos := NeZero.pos n
  have hs : (i + stp j).val = (i.val + j.val) % n := by rw [Fin.val_add, val_stp hw]
  have h1 : (i + 1).val = (i.val + 1) % n := by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [wrapN, lastI, hs, h1]
  by_cases hin : i.val = n - 1
  · have e1 : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
    rw [e1]
    by_cases hj0 : j.val = 0
    · rw [hj0, add_zero, Nat.mod_eq_of_lt hi]
      split_ifs <;> omega
    · have e2 : (i.val + j.val) % n = j.val - 1 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [e2]
      split_ifs <;> omega
  · have e1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    by_cases hij : i.val + j.val < n
    · rw [Nat.mod_eq_of_lt hij]
      split_ifs <;> omega
    · have e2 : (i.val + j.val) % n = i.val + j.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e2]
      split_ifs <;> omega

lemma sum_lastI : ∑ i : Fin n, lastI i = 1 := by
  rw [Fintype.sum_eq_single ⟨n - 1, by have := NeZero.pos n; omega⟩]
  · simp [lastI]
  · intro i hi
    simp only [lastI]
    rw [if_neg]
    intro h
    exact hi (Fin.ext h)

/-- **Invariance of `det Z_n(t)`** under the shift of the row index. -/
theorem det_Zt_rename_shift (hw : w < n) :
    Polynomial.map (rename (shV (n := n) (w := w)) : RX n w →ₐ[ℤ] RX n w).toRingHom (Zt n w).det =
      (Zt n w).det := by
  classical
  set f : Polynomial (RX n w) →+* Polynomial (RX n w) := Polynomial.mapRingHom (rename shV).toRingHom with hf
  set Dg : Matrix (Fin n) (Fin n) (Polynomial (RX n w)) :=
    Matrix.diagonal fun i => Polynomial.X ^ lastI i with hDg
  set Zsh := (Zt n w).submatrix (Equiv.addRight (1 : Fin n)) (Equiv.addRight (1 : Fin n)) with hZsh
  have hconj : f.mapMatrix (Zt n w) * Dg = Dg * Zsh := by
    refine Matrix.ext fun r c => ?_
    rw [hDg, Matrix.mul_diagonal, Matrix.diagonal_mul, hZsh, Matrix.submatrix_apply]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Zt, map_sum, Equiv.coe_addRight, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hc : c = r + stp j
    · have hc' : c + 1 = r + 1 + stp j := by rw [hc]; abel
      simp only [hc', if_true, if_pos hc]
      simp only [hf, map_mul, map_pow, AlgHom.toRingHom_eq_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_C, Polynomial.map_X, RingHom.coe_coe, rename_X, shV]
      rw [hc, mul_assoc, ← pow_add, mul_left_comm, ← pow_add, wrapN_shift hw, add_comm (lastI r)]
    · have hc' : ¬ (c + 1 = r + 1 + stp j) := fun h => hc (by
        have := congrArg (fun x => x - 1) h
        simp only [add_sub_cancel_right] at this
        rw [this]; abel)
      simp only [hc', if_false, if_neg hc, map_zero, zero_mul, mul_zero]
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, hZsh, Matrix.det_submatrix_equiv_self, hDg, Matrix.det_diagonal,
    prod_pow_eq_pow_sum, sum_lastI, pow_one, ← RingHom.map_det] at hdet
  have hX : (Polynomial.X : Polynomial (RX n w)) ≠ 0 := Polynomial.X_ne_zero
  rw [mul_comm] at hdet
  exact mul_left_cancel₀ hX hdet

end Twist

end AlonTarsiFourP
