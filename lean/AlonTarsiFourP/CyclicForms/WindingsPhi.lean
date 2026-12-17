/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.PhiShift

/-!
# `Φ` of the windings of `det Z_n(t)`

`zN k = [t^k] det Z_n(t) mod p` is shift invariant, and `Φ(zN k) = x_k` for `k ≤ w`, `0` otherwise (`PhiN_zN`), for
`n` odd and `w < n`. Hence, for `n = p^r`, `Φ(F(z)) = F(x)` for every polynomial `F` (`PhiN_aeval_zN`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n w : ℕ} [NeZero n]

lemma val_nsmul_one (k : ℕ) : (k • (1 : Fin n)).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod]

lemma nsmul_one_val (g : Fin n) : g.val • (1 : Fin n) = g := Fin.ext (by rw [val_nsmul_one, Nat.mod_eq_of_lt g.isLt])

lemma shN_succ (a : Fin n) : shN (J := Fin (w + 1)) (a + 1) = shV ∘ shN a := by
  funext v; simp [shN, shV, add_assoc]

lemma shN_zero : shN (J := Fin (w + 1)) (0 : Fin n) = id := by
  funext v; simp [shN]

/-- The winding `z_k = [t^k] det Z_n(t)` modulo `p`. -/
noncomputable def zN (n w : ℕ) [NeZero n] (p : ℕ) (k : ℕ) : MvPolynomial (Fin n × Fin (w + 1)) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (((Zt n w).det).coeff k)

lemma rename_shV_coeff_det (hw : w < n) (k : ℕ) :
    rename (shV (n := n) (w := w)) (((Zt n w).det).coeff k) = ((Zt n w).det).coeff k := by
  have := congrArg (fun P => P.coeff k) (det_Zt_rename_shift (n := n) (w := w) hw)
  simp only [Polynomial.coeff_map] at this
  exact this

lemma rename_shN_zN (hw : w < n) (k : ℕ) (g : Fin n) : rename (shN g) (zN n w p k) = zN n w p k := by
  rw [← nsmul_one_val g]
  induction g.val with
  | zero => rw [zero_nsmul, shN_zero, rename_id]; rfl
  | succ j ih =>
    rw [succ_nsmul, shN_succ, ← rename_rename, ih, zN, ← map_rename, rename_shV_coeff_det hw]

/-- **`Φ(z_k) = x_k`.** -/
theorem PhiN_zN (hw : w < n) (hn : Odd n) (k : ℕ) :
    PhiN (zN n w p k) = if h : k < w + 1 then X ⟨k, h⟩ else 0 := by
  classical
  ext a
  rw [coeff_PhiN, zN, coeff_map]
  by_cases ha : ∃ j, a = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := ha
    rw [show unpsiN (n := n) (Finsupp.single j 1) = unpsiT (Finsupp.single j 1) from rfl,
      coeff_det_Zt_single hw hn]
    split_ifs with h1 h2 h2
    · have hj : (⟨k, h2⟩ : Fin (w + 1)) = j := Fin.ext h1
      rw [hj, coeff_X]; simp
    · exact absurd (h1 ▸ j.isLt) h2
    · rw [coeff_X', if_neg (fun h => h1 (by
        have := Finsupp.single_left_injective one_ne_zero h
        rw [← this])), map_zero]
    · simp
  · push Not at ha
    rw [show unpsiN (n := n) a = unpsiT a from rfl, coeff_det_Zt_unpsiT_eq_zero (fun j h => ha j h), map_zero]
    split_ifs
    · rw [coeff_X', if_neg (fun h => ha _ h.symm)]
    · simp

/-- **`Φ(F(z)) = F(x)`** for `n = p^r` odd. -/
theorem PhiN_aeval_zN {r : ℕ} (hn : n = p ^ r) (hw : w < n) (hodd : Odd n) (F : MvPolynomial (Fin p) (ZMod p)) :
    PhiN (aeval (fun d : Fin p => zN n w p d.val) F) =
      aeval (fun d : Fin p => if h : d.val < w + 1 then (X ⟨d.val, h⟩ : MvPolynomial (Fin (w + 1)) (ZMod p))
        else 0) F := by
  rw [PhiN_aeval hn _ (fun d g => rename_shN_zN hw _ g)]
  rw [show (fun i : Fin p => PhiN (zN n w p i.val)) = _ from funext fun d => PhiN_zN hw hodd d.val]

end AlonTarsiFourP
