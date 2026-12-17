/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormReductionIdentity

/-!
# The `p`-fold covering `Z_(pn)(T)` (Prop. 3.10)

With the indices `I = i + n a` (`i ∈ ℤ/n`, `a ∈ ℤ/p`) and periodic variables `x_(I,j) = x_(i,j)`, the twisted cyclic
matrix `Z_(pn)(T)` is the block matrix `(Mrep(Z_n(u)_(i,i')))`, so by Silvester's theorem
`det Z_(pn)(T) = det Mrep(det Z_n(u)) = ∑_j Ψ_j(z) T^j` with `det Z_n(u) = ∑_w z_w u^w` (`rename_coeff_det_Zt_pn`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n d : ℕ} [NeZero n]

lemma add_mul_eq_iff {x y u v : ℕ} (hx : x < n) (hy : y < n) : x + n * u = y + n * v ↔ x = y ∧ u = v := by
  constructor
  · intro h
    have hn := NeZero.pos n
    have h1 := congrArg (· % n) h
    have h2 := congrArg (· / n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma val_stp_any {m w : ℕ} [NeZero m] (hw : w < m) (k : Fin (w + 1)) : (stp (n := m) k).val = k.val := val_stp hw k

/-- **The entries of the covering.** -/
lemma covering_entry {S : Type*} [CommRing S] (hd : d < n) (i i' : Fin n) (a a' : Fin p) (k : Fin (d + 1)) :
    (if phiE (c := n) (i', a') = phiE (i, a) + stp k then
        (Polynomial.X : Polynomial S) ^ wrapN (phiE (c := n) (i, a)) k else 0) =
      if i' = i + stp k then (ST p S ^ wrapN i k) a a' else 0 := by
  classical
  have hn := NeZero.pos n
  have hi := i.isLt
  have hi' := i'.isLt
  have ha := a.isLt
  have ha' := a'.isLt
  have hk := k.isLt
  have hpn : n ≤ p * n := Nat.le_mul_of_pos_left n hp.out.pos
  have hI := phiE_val (c := n) (i, a)
  have hJ := phiE_val (c := n) (i', a')
  simp only at hI hJ
  have hsk : (stp (n := p * n) k).val = k.val := val_stp (by omega) k
  have hsk' : (stp (n := n) k).val = k.val := val_stp hd k
  have hcond : (phiE (c := n) (i', a') = phiE (i, a) + stp k) ↔
      i'.val + n * a'.val = (i.val + n * a.val + k.val) % (p * n) := by
    rw [Fin.ext_iff, Fin.val_add, hI, hJ, hsk]
  have hcond' : (i' = i + stp k) ↔ i'.val = (i.val + k.val) % n := by
    rw [Fin.ext_iff, Fin.val_add, hsk']
  have hwr : wrapN (phiE (c := n) (i, a)) k = if p * n ≤ i.val + n * a.val + k.val then 1 else 0 := by
    simp only [wrapN, hI]
  have hlt : n * a.val + n ≤ p * n := by
    have : n * (a.val + 1) ≤ n * p := Nat.mul_le_mul_left _ ha
    nlinarith
  by_cases hw : i.val + k.val < n
  · have hw0 : wrapN i k = 0 := by simp only [wrapN]; rw [if_neg (by omega)]
    rw [hw0, pow_zero, Matrix.one_apply, hwr,
      if_neg (show ¬ (p * n ≤ i.val + n * a.val + k.val) by omega), pow_zero]
    have e1 : (i.val + n * a.val + k.val) % (p * n) = (i.val + k.val) + n * a.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    by_cases h1 : i' = i + stp k
    · have h1' := hcond'.1 h1
      rw [Nat.mod_eq_of_lt hw] at h1'
      rw [if_pos h1]
      by_cases h2 : a = a'
      · rw [if_pos h2, if_pos (hcond.2 (by rw [e1, h1', h2]))]
      · rw [if_neg h2, if_neg (fun h => h2 (Fin.ext ((add_mul_eq_iff hi' hw).1 (by rw [← e1]; exact hcond.1 h)).2.symm))]
    · rw [if_neg h1, if_neg (fun h => h1 (hcond'.2 (by
        rw [Nat.mod_eq_of_lt hw]; exact ((add_mul_eq_iff hi' hw).1 (by rw [← e1]; exact hcond.1 h)).1)))]
  · have hw1 : wrapN i k = 1 := by simp only [wrapN]; rw [if_pos (by omega)]
    rw [hw1, pow_one, ST]
    have hik : (i.val + k.val) % n = i.val + k.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hap : a.val + 1 < p
    · have hlt2 : n * a.val + n + n ≤ p * n := by
        have : n * (a.val + 2) ≤ n * p := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have e1 : (i.val + n * a.val + k.val) % (p * n) = (i.val + k.val - n) + n * (a.val + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; rw [mul_add, mul_one]; omega
      rw [hwr, if_neg (show ¬ (p * n ≤ i.val + n * a.val + k.val) by omega)]
      have hl : lastI a = 0 := by simp only [lastI]; rw [if_neg (by omega)]
      have hsucc : ∀ b : Fin p, b = a + 1 ↔ b.val = a.val + 1 := by
        intro b; rw [Fin.ext_iff, Fin.val_add, Fin.val_one', one_mod_p, Nat.mod_eq_of_lt hap]
      by_cases h1 : i' = i + stp k
      · have h1' := hcond'.1 h1
        rw [hik] at h1'
        rw [if_pos h1]
        by_cases h2 : a' = a + 1
        · rw [if_pos h2, hl, if_pos (hcond.2 (by rw [e1, (hsucc a').1 h2]; omega))]
        · rw [if_neg h2, if_neg (fun h => h2 ((hsucc a').2
            ((add_mul_eq_iff (x := i'.val) (y := i.val + k.val - n) (u := a'.val) (v := a.val + 1) hi'
              (by omega)).1 (by rw [← e1]; exact hcond.1 h)).2))]
      · rw [if_neg h1, if_neg (fun h => h1 (hcond'.2 (by
          rw [hik]; exact ((add_mul_eq_iff (x := i'.val) (y := i.val + k.val - n) (u := a'.val) (v := a.val + 1)
            hi' (by omega)).1 (by rw [← e1]; exact hcond.1 h)).1)))]
    · have hap' : a.val = p - 1 := by omega
      have hna : n * a.val + n = p * n := by
        rw [hap', ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le, mul_comm]
      have e1 : (i.val + n * a.val + k.val) % (p * n) = (i.val + k.val - n) + n * 0 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hwr, if_pos (show p * n ≤ i.val + n * a.val + k.val by omega)]
      have hl : lastI a = 1 := by simp only [lastI]; rw [if_pos hap']
      have hsucc : ∀ b : Fin p, b = a + 1 ↔ b.val = 0 := by
        intro b
        rw [Fin.ext_iff, Fin.val_add, Fin.val_one', one_mod_p, hap', Nat.sub_add_cancel hp.out.one_le, Nat.mod_self]
      by_cases h1 : i' = i + stp k
      · have h1' := hcond'.1 h1
        rw [hik] at h1'
        rw [if_pos h1]
        by_cases h2 : a' = a + 1
        · rw [if_pos h2, hl, if_pos (hcond.2 (by rw [e1, (hsucc a').1 h2]; omega))]
        · rw [if_neg h2, if_neg (fun h => h2 ((hsucc a').2
            ((add_mul_eq_iff (x := i'.val) (y := i.val + k.val - n) (u := a'.val) (v := 0) hi'
              (by omega)).1 (by rw [← e1]; exact hcond.1 h)).2))]
      · rw [if_neg h1, if_neg (fun h => h1 (hcond'.2 (by
          rw [hik]; exact ((add_mul_eq_iff (x := i'.val) (y := i.val + k.val - n) (u := a'.val) (v := 0)
            hi' (by omega)).1 (by rw [← e1]; exact hcond.1 h)).1)))]

/-- The periodic variables `x_(i + n a, j) ↦ x_(i,j)`. -/
def specY (v : Fin (p * n) × Fin (d + 1)) : Fin n × Fin (d + 1) := (((phiE (c := n) (p := p)).symm v.1).1, v.2)

lemma det_Zt_eq_seedPoly (hd : d < n) :
    (Zt n d).det = seedPoly (fun k : Fin (d + 1) => ((Zt n d).det).coeff k.val) := by
  classical
  ext r : 1
  rw [seedPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hr : r < d + 1
  · rw [Fintype.sum_eq_single ⟨r, hr⟩, if_pos rfl]
    intro k hk; rw [if_neg (fun h => hk (Fin.ext h.symm))]
  · rw [sum_eq_zero fun k _ => if_neg (fun h => hr (by rw [h]; exact k.isLt)),
      coeff_det_Zt_eq_zero hd (by omega)]

/-- **`det Z_(pn)(T) = ∑_j Ψ_j(z) T^j`** with the periodic variables. -/
theorem rename_coeff_det_Zt_pn (hd : d < n) (hdp : d < p) (j : ℕ) :
    rename (specY (p := p) (n := n) (d := d)) (((Zt (p * n) d).det).coeff j) =
      eval₂Hom (Int.castRingHom (RX n d)) (fun k : Fin (d + 1) => ((Zt n d).det).coeff k.val) (Psi p d j) := by
  classical
  set f : Polynomial (RX n d) →+* Matrix (Fin p) (Fin p) (Polynomial (RX n d)) :=
    (Mrep p (RX n d)).toRingHom with hf
  have hcomp : ((Zt (p * n) d).map (Polynomial.mapRingHom (rename (specY (p := p) (n := n) (d := d))).toRingHom)).submatrix
      phiE phiE = Matrix.comp (Fin n) (Fin n) (Fin p) (Fin p) (Polynomial (RX n d)) ((Zt n d).map f) := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨i, a⟩
    rcases y with ⟨i', a'⟩
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.comp_apply, Zt, map_sum, hf]
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    have h1 : (Polynomial.mapRingHom (rename (specY (p := p) (n := n) (d := d))).toRingHom)
        (if phiE (c := n) (i', a') = phiE (i, a) + stp k then
          Polynomial.C (X (phiE (c := n) (i, a), k)) * Polynomial.X ^ wrapN (phiE (c := n) (i, a)) k else 0) =
        Polynomial.C (X (i, k)) * (if phiE (c := n) (i', a') = phiE (i, a) + stp k then
          (Polynomial.X : Polynomial (RX n d)) ^ wrapN (phiE (c := n) (i, a)) k else 0) := by
      split_ifs
      · rw [map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
        simp [specY]
      · simp
    have h2 : ((Mrep p (RX n d)).toRingHom (if i' = i + stp k then
          Polynomial.C (X (i, k)) * Polynomial.X ^ wrapN i k else 0)) a a' =
        Polynomial.C (X (i, k)) * (if i' = i + stp k then (ST p (RX n d) ^ wrapN i k) a a' else 0) := by
      split_ifs
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Mrep_C_mul_X_pow]
      · simp
    rw [h1, h2, covering_entry hd]
  have hdet := congrArg Matrix.det hcomp
  rw [Matrix.det_submatrix_equiv_self, ← Matrix.det_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have := congrArg (fun P => P.coeff j) hdet
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  have hs := det_Zt_eq_seedPoly (n := n) (d := d) hd
  rw [this, show f (Zt n d).det = Mrep p (RX n d) (seedPoly (fun k : Fin (d + 1) => ((Zt n d).det).coeff k.val)) from by
    rw [hf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact congrArg _ hs, det_Mrep_seedPoly hdp]

end AlonTarsiFourP
