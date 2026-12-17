/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormOrbits

/-!
# The long cycle and the windings (Prop. 3.10)

* `claimB_int`: for `n = p^r` odd and every integral `F(x_0, …, x_d)`, the coefficient of `∏_(i,k) x_(i,k)^(m_k)` in
  `F(z)` is `≡ [x^m] F (mod p)` (`Φ` of the windings, `PhiN_zN`).
* `G_cycT`: `G_s(C_n(m)) = (m!)^n [∏ x_(i,k)^(m_k)] det Z_n(1)^s`, by the partial specialisation of the generic matrix.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n d : ℕ} [NeZero n]

/-- The windings `z_k = [t^k] det Z_n(t)`. -/
noncomputable def zW (n d : ℕ) [NeZero n] (k : Fin (d + 1)) : RX n d := ((Zt n d).det).coeff k.val

lemma PhiN_aeval_zW {r : ℕ} (hn : n = p ^ r) (hd : d < n) (hodd : Odd n) (G : MvPolynomial (Fin (d + 1)) (ZMod p)) :
    PhiN (aeval (fun k : Fin (d + 1) => zN n d p k.val) G) = G := by
  rw [PhiN_aeval hn _ (fun k g => rename_shN_zN hd _ g)]
  have : (fun k : Fin (d + 1) => PhiN (zN n d p k.val)) = X := by
    funext k
    rw [PhiN_zN hd hodd, dif_pos k.isLt]
  rw [this, aeval_X_left_apply]

/-- **Claim B.** -/
theorem claimB_int {r : ℕ} (hn : n = p ^ r) (hd : d < n) (hodd : Odd n) (F : MvPolynomial (Fin (d + 1)) ℤ)
    (m : Fin (d + 1) →₀ ℕ) :
    (((eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F).coeff (unpsiT m) : ℤ) : ZMod p) = (F.coeff m : ZMod p) := by
  have h1 : MvPolynomial.map (Int.castRingHom (ZMod p)) (eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F) =
      aeval (fun k : Fin (d + 1) => zN n d p k.val) (MvPolynomial.map (Int.castRingHom (ZMod p)) F) := by
    have : (MvPolynomial.map (Int.castRingHom (ZMod p))).comp (eval₂Hom (Int.castRingHom (RX n d)) (zW n d)) =
        ((aeval (fun k : Fin (d + 1) => zN n d p k.val)).toRingHom).comp
          (MvPolynomial.map (Int.castRingHom (ZMod p))) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun k => by simp [zW, zN])
    exact congrArg (fun f => f F) this
  have h2 := congrArg (fun G => G.coeff (unpsiT (n := n) m)) h1
  simp only [coeff_map] at h2
  rw [show ((Int.castRingHom (ZMod p)) ((eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F).coeff (unpsiT m))) =
    (((eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F).coeff (unpsiT m) : ℤ) : ZMod p) from rfl] at h2
  rw [h2, show unpsiT (n := n) m = unpsiN m from rfl, ← coeff_PhiN, PhiN_aeval_zW hn hd hodd, coeff_map]
  rfl

/-- A seed on `{0, …, d}` extended by zeros to `ℤ/p`. -/
def mext (m : Fin (d + 1) → ℕ) : Fin p → ℕ := fun j => if h : j.val < d + 1 then m ⟨j.val, h⟩ else 0

/-- The surviving variables of the generic matrix. -/
def SZ (n d : ℕ) [NeZero n] : Set (Fin n × Fin n) := {v | (v.2 - v.1).val < d + 1}

instance : DecidablePred (· ∈ SZ n d) := fun v => by unfold SZ; infer_instance

/-- Their images `x_(i, i' - i)`. -/
def fZ (v : Fin n × Fin n) : Fin n × Fin (d + 1) := (v.1, ⟨(v.2 - v.1).val % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)

lemma injOn_fZ : Set.InjOn (fZ (n := n) (d := d)) (SZ n d) := by
  rintro ⟨i, i'⟩ h ⟨j, j'⟩ h' e
  simp only [SZ, Set.mem_setOf_eq] at h h'
  simp only [fZ, Prod.mk.injEq, Fin.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e
  have : i' - i = j' - i := Fin.ext e
  rw [sub_left_inj] at this
  rw [this]

lemma Z1_eq (hd : d < n) :
    (Zt n d).map (Polynomial.evalRingHom 1) =
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).map
        (aeval fun v => if v ∈ SZ n d then (X (fZ v) : RX n d) else 0) := by
  classical
  refine Matrix.ext fun i i' => ?_
  simp only [Matrix.map_apply, Matrix.mvPolynomialX_apply, aeval_X, Zt, map_sum]
  have hk : ∀ k : Fin (d + 1), (i' = i + stp k) ↔ (i' - i).val = k.val := by
    intro k
    rw [← val_stp hd k, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm]
  have : ∀ k : Fin (d + 1), (Polynomial.evalRingHom 1)
      (if i' = i + stp k then Polynomial.C (X (i, k)) * Polynomial.X ^ wrapN i k else 0) =
      if (i' - i).val = k.val then (X (i, k) : RX n d) else 0 := by
    intro k
    by_cases h : i' = i + stp k
    · rw [if_pos h, if_pos ((hk k).1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h ((hk k).2 h')), map_zero]
  simp only [this]
  by_cases hS : (i' - i).val < d + 1
  · rw [if_pos (show (i, i') ∈ SZ n d from hS), Fintype.sum_eq_single ⟨(i' - i).val, hS⟩]
    · rw [if_pos rfl]; simp only [fZ, Nat.mod_eq_of_lt hS]
    · intro k hk'; rw [if_neg (fun h => hk' (Fin.ext h.symm))]
  · rw [if_neg (show (i, i') ∉ SZ n d from hS)]
    exact sum_eq_zero fun k _ => if_neg (fun h => hS (by rw [h]; exact k.isLt))

lemma eval_one_det_Zt (hd : d < n) : (Polynomial.evalRingHom 1) (Zt n d).det = ∑ k, zW n d k := by
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (n := d + 1) (by
    have := natDegree_det_Zt_le (n := n) (w := d) hd; omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((Zt n d).det).coeff i * 1 ^ i) (d + 1)]
  simp [zW]

lemma prod_factorial_cycT (hd : d < n) (hdp : d < p) (m : Fin (d + 1) → ℕ) :
    ∏ i : Fin n, ∏ j : Fin n, ((cycT n (mext (p := p) m) i j)! : ℤ) = (∏ k, ((m k)! : ℤ)) ^ n := by
  have h1 : ∀ i : Fin n, ∏ j : Fin n, ((cycT n (mext (p := p) m) i j)! : ℤ) = ∏ k, ((m k)! : ℤ) := by
    intro i
    simp only [cycT]
    refine Eq.trans (Fintype.prod_equiv (Equiv.subRight i) _ (fun t => ((mN (mext (p := p) m) t.val)! : ℤ))
      (fun _ => rfl)) ?_
    rw [Fin.prod_univ_eq_prod_range (fun t => ((mN (mext (p := p) m) t)! : ℤ)) n]
    rw [← prod_subset (range_subset_range.2 (show d + 1 ≤ n by omega))]
    · rw [← Fin.prod_univ_eq_prod_range (fun t => ((mN (mext (p := p) m) t)! : ℤ)) (d + 1)]
      refine prod_congr rfl fun k _ => ?_
      simp [mN, mext, show k.val < p by omega, Nat.lt_succ_iff.1 k.isLt]
    · intro t _ ht
      rw [mem_range, not_lt] at ht
      simp [mN, mext, show ¬ t < d + 1 by omega]
  simp only [h1, prod_const, card_univ, Fintype.card_fin]

/-- **`G_s(C_n(m)) = (m!)^n [∏ x_(i,k)^(m_k)] (∑_w z_w)^s`.** -/
theorem G_cycT (hd : d < n) (hdp : d < p) (s : ℕ) (m : Fin (d + 1) → ℕ) :
    G s (cycT n (mext (p := p) m)) =
      (∏ k, ((m k)! : ℤ)) ^ n * (((∑ k, zW n d k) ^ s).coeff (unpsiT (toExp m))) := by
  classical
  rw [G_eq, prod_factorial_cycT hd hdp]
  congr 1
  set T := cycT n (mext (p := p) m) with hT
  have hsupp : ∀ v, AlonTarsiConstants.expOf T v ≠ 0 → v ∈ SZ n d := by
    intro v hv
    simp only [AlonTarsiConstants.expOf_apply, hT, cycT, mN, mext] at hv
    show (v.2 - v.1).val < d + 1
    by_contra h
    apply hv
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all
  have hmap : Finsupp.mapDomain (fZ (n := n) (d := d)) (AlonTarsiConstants.expOf T) = unpsiT (toExp m) := by
    ext ⟨i, k⟩
    have hv : (i, i + stp k) ∈ SZ n d := by
      show (i + stp k - i).val < d + 1
      rw [add_sub_cancel_left, val_stp hd]; exact k.isLt
    have hf : fZ (n := n) (d := d) (i, i + stp k) = (i, k) := by
      simp only [fZ, add_sub_cancel_left, val_stp hd, Nat.mod_eq_of_lt k.isLt]
    rw [← hf, mapDomain_apply_of_injOn injOn_fZ hsupp hv, hf]
    simp only [AlonTarsiConstants.expOf_apply, hT, cycT, add_sub_cancel_left, val_stp hd, mN, mext,
      unpsiT_apply, toExp_apply]
    rw [dif_pos (show k.val < p by omega), dif_pos k.isLt]
  rw [AlonTarsiConstants.detCoeff, ← coeff_aeval_partial (SZ n d) fZ injOn_fZ _ _ hsupp, hmap, map_pow,
    AlonTarsiConstants.detX, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Z1_eq hd, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eval_one_det_Zt hd]

end AlonTarsiFourP
