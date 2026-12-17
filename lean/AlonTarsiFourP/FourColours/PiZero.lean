/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.RTFrobenius
import AlonTarsiFourP.CyclicForms.RaisingPower
import AlonTarsiFourP.Basic.BinomialDeterminant

/-!
# `π_0 Π = -9 Π + G'` (from the proof of Corollary 3.20, `d = 4`, `a = 0`)

* `trunc_opT_Pi`: `T Π = -𝒫_(b,2,3,4)` in the truncated ring, by Lemma 3.4 (d) with `j = b` applied to `-T`
  (`nilpotentD`); the factors with index `p` vanish, and the two other terms vanish by Lemma 3.4 (b).
* `R^(b-1) T Π = 10 Π`, by equation (3.5) (`raisingPower`) with `det(binom(l_i - 1, j)) = 10` for
  `l = (b, 2, 3, 4)`.
* Weights: `R` raises the weight by `1`, `T` changes it by `1 - b`, and `R Π = 0`; so
  `(R + T)^b Π = R^(b-1) T Π + E` with `E` of weight at most `9b`.
* `piZero` : `PiZeroStatement p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- `T` on the truncated moment ring. -/
noncomputable def opTT : Derivation (ZMod p) (TruncRing (Fin p) p) (TruncRing (Fin p) p) := descend (opT p)

lemma negOpTT_augIdeal : ∀ x ∈ augIdeal (Fin p) p, (-opTT p) x ∈ augIdeal (Fin p) p := by
  refine derivation_mem_span _ _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  rw [Derivation.neg_apply, opTT, descend_mkT, opT_X]
  refine neg_mem ?_
  split_ifs
  · rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · rw [map_zero]; exact Ideal.zero_mem _

lemma negOpTT_coeff (n : ℕ) (hn : n < p) :
    (-opTT p) ((momentSeriesT p).coeff n) =
      (Polynomial.X ^ (p - 1) * Polynomial.derivative (momentSeriesT p)).coeff n := by
  have hp1 := hp.out.one_lt
  rw [Polynomial.coeff_X_pow_mul', momentSeriesT_coeff, dif_pos hn, Derivation.neg_apply, opTT, descend_mkT, opT_X]
  by_cases hb : n = p - 1
  · subst hb
    rw [dif_pos (show ((⟨p - 1, hn⟩ : Fin p) : ℕ) + 1 = p ∧ 1 < p from ⟨by simp; omega, hp1⟩), if_pos le_rfl,
      Nat.sub_self, Polynomial.coeff_derivative, momentSeriesT_coeff, dif_pos hp1, map_mul]
    have hw : (((p - 1)! : ZMod p)⁻¹) = -1 := by rw [ZMod.wilsons_lemma, inv_neg, inv_one]
    rw [hw, map_neg, map_one]
    simp only [Nat.cast_zero, zero_add, mul_one]
    rw [map_neg, map_one]
    exact (congrArg Neg.neg (neg_one_mul (mkT (Fin p) p (X ⟨1, hp1⟩)))).trans (neg_neg _)
  · rw [dif_neg (show ¬ (((⟨n, hn⟩ : Fin p) : ℕ) + 1 = p ∧ 1 < p) from fun h => hb (by simp at h; omega)),
      if_neg (by omega), map_zero, neg_zero]

lemma prod_erase_mul_eq {S : Type*} [CommRing S] (f : Fin 4 → S) (i : Fin 4) (c x : S) :
    (∏ i' ∈ univ.erase i, f i') * (c * x) = c * ∏ i', Function.update f i x i' := by
  classical
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

lemma not_dvd_mul_sub {a c : ℕ} (hc : 0 < c) (hcp : c < p) (ha : 1 ≤ a) : ¬ p ∣ a * p - c := by
  intro h
  have h2 : p ∣ a * p - (a * p - c) := Nat.dvd_sub (dvd_mul_left p a) h
  rw [Nat.sub_sub_self (by nlinarith)] at h2
  exact absurd (Nat.le_of_dvd hc h2) (by omega)

lemma div_mul_sub {a c : ℕ} (hc : 0 < c) (hcp : c ≤ p) (ha : 1 ≤ a) : (a * p - c) / p = a - 1 := by
  have hp0 := hp.out.pos
  apply Nat.div_eq_of_lt_le
  · have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    rw [Nat.sub_mul, one_mul]; omega
  · have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    rw [Nat.sub_add_cancel ha]; omega

/-- `-T Π = 𝒫_(b,2,3,4)` in the truncated ring. -/
theorem negOpTT_Pi (hp7 : 7 ≤ p) :
    (-opTT p) (Pprod p (topIndex 4) (momentSeriesT p)) = Pprod p ![p - 1, 2, 3, 4] (momentSeriesT p) := by
  classical
  have hl : ∀ i : Fin 4, 1 ≤ topIndex 4 i ∧ topIndex 4 i ≤ p - 1 := by
    intro i; simp only [topIndex]; have := i.isLt; omega
  rw [nilpotentD p hp.out _ (augIdeal (Fin p) p) (momentSeriesT p) momentSeriesT_nilp (-opTT p) (p - 1)
    negOpTT_augIdeal negOpTT_coeff 4 (topIndex 4) hl]
  set A := momentSeriesT p
  have hB := (nilpotentB p hp.out _ (augIdeal (Fin p) p) A momentSeriesT_nilp 4).2.2
  simp_rw [prod_erase_mul_eq]
  rw [Fin.sum_univ_four]
  simp only [topIndex, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hp1 : 1 < p := by omega
  have e0 : (0 + 1) * p - (0 + 1) + 1 - (p - 1) = 1 := by omega
  have e1 : (1 + 1) * p - (1 + 1) + 1 - (p - 1) = p := by omega
  have e2 : (2 + 1) * p - (2 + 1) + 1 - (p - 1) = 2 * p - 1 := by omega
  have e3 : ((3 : Fin 4) + 1 : ℕ) * p - ((3 : Fin 4) + 1 : ℕ) + 1 - (p - 1) = 3 * p - 2 := by simp; omega
  rw [e0, e1, e2, e3]
  have hupd : ∀ (i : Fin 4) (m : ℕ), Function.update (fun i' : Fin 4 => P p (((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) A) i
      (P p m A) = fun i' => P p (Function.update (fun i' : Fin 4 => ((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) i m i') A := by
    intro i m
    funext i'
    by_cases h : i' = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp_rw [hupd]
  have hz : ∀ n : Fin 4 → ℕ, (∀ i, 0 < n i ∧ ¬ p ∣ n i) → ∑ i, n i / p < 6 → ∏ i, P p (n i) A = 0 :=
    fun n h1 h2 => hB n h1 (by rw [show Nat.choose 4 2 = 6 by decide]; exact h2)
  have d1 : ¬ p ∣ p - 1 := by simpa using not_dvd_mul_sub (p := p) (a := 1) (c := 1) (by omega) (by omega) le_rfl
  have d2 : ¬ p ∣ 2 * p - 2 := not_dvd_mul_sub (by omega) (by omega) (by omega)
  have d3 : ¬ p ∣ 2 * p - 1 := not_dvd_mul_sub (by omega) (by omega) (by omega)
  have d4 : ¬ p ∣ 4 * p - 4 := not_dvd_mul_sub (by omega) (by omega) (by omega)
  have d5 : ¬ p ∣ 3 * p - 3 := not_dvd_mul_sub (by omega) (by omega) (by omega)
  have d6 : ¬ p ∣ 3 * p - 2 := not_dvd_mul_sub (by omega) (by omega) (by omega)
  have q1 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  have q2 : (2 * p - 2) / p = 1 := by have := div_mul_sub (p := p) (a := 2) (c := 2) (by omega) (by omega) (by omega); simpa using this
  have q3 : (2 * p - 1) / p = 1 := by have := div_mul_sub (p := p) (a := 2) (c := 1) (by omega) (by omega) (by omega); simpa using this
  have q4 : (4 * p - 4) / p = 3 := by have := div_mul_sub (p := p) (a := 4) (c := 4) (by omega) (by omega) (by omega); simpa using this
  have q5 : (3 * p - 3) / p = 2 := by have := div_mul_sub (p := p) (a := 3) (c := 3) (by omega) (by omega) (by omega); simpa using this
  have q6 : (3 * p - 2) / p = 2 := by have := div_mul_sub (p := p) (a := 3) (c := 2) (by omega) (by omega) (by omega); simpa using this
  have u2 : Function.update (fun i' : Fin 4 => ((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) 2 (2 * p - 1) =
      ![p - 1, 2 * p - 2, 2 * p - 1, 4 * p - 4] := by
    funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have u3 : Function.update (fun i' : Fin 4 => ((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) 3 (3 * p - 2) =
      ![p - 1, 2 * p - 2, 3 * p - 3, 3 * p - 2] := by
    funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have z2 : ∏ i, P p (Function.update (fun i' : Fin 4 => ((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) 2 (2 * p - 1) i) A
      = 0 := by
    rw [u2]
    refine hz _ (fun i => ?_) ?_
    · fin_cases i
      · exact ⟨show 0 < p - 1 by omega, d1⟩
      · exact ⟨show 0 < 2 * p - 2 by omega, d2⟩
      · exact ⟨show 0 < 2 * p - 1 by omega, d3⟩
      · exact ⟨show 0 < 4 * p - 4 by omega, d4⟩
    · rw [Fin.sum_univ_four]
      show (p - 1) / p + (2 * p - 2) / p + (2 * p - 1) / p + (4 * p - 4) / p < 6
      rw [q1, q2, q3, q4]; norm_num
  have z3 : ∏ i, P p (Function.update (fun i' : Fin 4 => ((i' : ℕ) + 1) * p - ((i' : ℕ) + 1)) 3 (3 * p - 2) i) A
      = 0 := by
    rw [u3]
    refine hz _ (fun i => ?_) ?_
    · fin_cases i
      · exact ⟨show 0 < p - 1 by omega, d1⟩
      · exact ⟨show 0 < 2 * p - 2 by omega, d2⟩
      · exact ⟨show 0 < 3 * p - 3 by omega, d5⟩
      · exact ⟨show 0 < 3 * p - 2 by omega, d6⟩
    · rw [Fin.sum_univ_four]
      show (p - 1) / p + (2 * p - 2) / p + (3 * p - 3) / p + (3 * p - 2) / p < 6
      rw [q1, q2, q5, q6]; norm_num
  rw [z2, z3, mul_zero, mul_zero, add_zero, add_zero,
    show ((p : ℕ) : TruncRing (Fin p) p) = 0 from by
      rw [← map_natCast (algebraMap (ZMod p) (TruncRing (Fin p) p)), ZMod.natCast_self, map_zero],
    zero_mul, add_zero, Nat.cast_one, one_mul, Pprod]
  refine Finset.prod_congr rfl fun i _ => congrArg (fun n => P p n A) ?_
  fin_cases i <;> simp [Function.update_apply] <;> omega

/-! ### Back to the polynomial ring -/

lemma trunc_basisForm' {d : ℕ} (l : Fin d → ℕ) : trunc p (basisForm p l) = basisForm p l := by
  rw [basisForm, trunc_trunc]

/-- `T Π = -𝒫_(b,2,3,4)`, reduced. -/
lemma trunc_opT_Pi (hp7 : 7 ≤ p) :
    trunc p (opT p (basisForm p (topIndex 4))) = -basisForm p ![p - 1, 2, 3, 4] := by
  rw [← trunc_basisForm' (p := p) ![p - 1, 2, 3, 4], ← map_neg]
  refine (mkT_eq_iff _ _).1 ?_
  rw [← descend_mkT, mkT_basisForm, map_neg, mkT_basisForm, ← negOpTT_Pi hp7, Derivation.neg_apply, neg_neg]
  rfl

lemma trunc_raising_iterate_trunc (n : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    trunc p ((⇑(raising p))^[n] (trunc p F)) = trunc p ((⇑(raising p))^[n] F) := by
  induction n generalizing F with
  | zero => simp [trunc_trunc]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, ← trunc_derivation_trunc, trunc_trunc,
      trunc_derivation_trunc, ih]

lemma vdm_l' : vdm (fun i : Fin 4 => (((![p - 2, 1, 2, 3] : Fin 4 → ℕ) i : ℕ) : ZMod p)) = 120 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  simp only [vdm_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp only [vdm, Finset.univ_eq_empty, Finset.prod_empty]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Fin.succ_zero_eq_one]
  rw [Nat.cast_sub hp2, ZMod.natCast_self]
  norm_num

/-- `(-1)^(b-1) (b-1)! det(binom(l_i - 1, j)) = -10` for `l = (b, 2, 3, 4)`. -/
lemma coeff_l' (hp7 : 7 ≤ p) :
    (-1) ^ (p - 2) * (((p - 2)! : ℕ) : ZMod p) *
      (Matrix.of fun i j : Fin 4 => (((((![p - 1, 2, 3, 4] : Fin 4 → ℕ) i) - 1).choose (j : ℕ) : ℕ) : ZMod p)).det =
      -10 := by
  have hodd : Odd (p - 2) := by
    have := hp.out.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := this
    exact ⟨k - 1, by omega⟩
  have hfac : (((p - 2)! : ℕ) : ZMod p) = 1 := by
    have hw := ZMod.wilsons_lemma (p := p)
    rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show ((p - 2 + 1 : ℕ) : ZMod p) = -1 by
        rw [show p - 2 + 1 = p - 1 by omega, Nat.cast_sub (by omega), ZMod.natCast_self]; simp] at hw
    linear_combination -hw
  have hdet : (Matrix.of fun i j : Fin 4 => (((((![p - 1, 2, 3, 4] : Fin 4 → ℕ) i) - 1).choose (j : ℕ) : ℕ) :
      ZMod p)).det = ((binomDet ![p - 2, 1, 2, 3] : ℤ) : ZMod p) := by
    rw [binomDet, ← eq_intCast (Int.castRingHom (ZMod p)), RingHom.map_det]
    congr 1
    ext i j
    fin_cases i <;> simp
    rw [show p - 1 - 1 = p - 2 by omega]
  have h12 : (12 : ZMod p) * ((binomDet ![p - 2, 1, 2, 3] : ℤ) : ZMod p) = 120 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) (twelve_mul_binomDet ![p - 2, 1, 2, 3])
    simp only [Int.cast_mul, Int.cast_ofNat] at this
    rw [this, ← vdm_l']
    simp only [vdm, Int.cast_prod, Int.cast_sub, Int.cast_natCast]
  have h12ne : (12 : ZMod p) ≠ 0 := by
    intro h
    have : ((12 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h3 : p ∣ 2 ^ 2 * 3 := by norm_num; exact this
    rcases (Nat.Prime.dvd_mul hp.out).mp h3 with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have hd10 : ((binomDet ![p - 2, 1, 2, 3] : ℤ) : ZMod p) = 10 := by
    apply mul_left_cancel₀ h12ne
    rw [h12]; norm_num
  rw [hdet, hd10, hfac, hodd.neg_one_pow]
  ring

/-- `R^(b-1) T Π = 10 Π`, reduced. -/
lemma trunc_raising_opT_Pi (hp7 : 7 ≤ p) :
    trunc p ((⇑(raising p))^[p - 2] (opT p (basisForm p (topIndex 4)))) = C 10 * basisForm p (topIndex 4) := by
  rw [← trunc_raising_iterate_trunc, trunc_opT_Pi hp7]
  have hneg : (⇑(raising p))^[p - 2] (-basisForm p ![p - 1, 2, 3, 4]) =
      -(⇑(raising p))^[p - 2] (basisForm p ![p - 1, 2, 3, 4]) := by
    induction (p - 2) with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']
  have hl : ∀ i : Fin 4, 1 ≤ (![p - 1, 2, 3, 4] : Fin 4 → ℕ) i ∧ (![p - 1, 2, 3, 4] : Fin 4 → ℕ) i ≤ p - 1 := by
    intro i; fin_cases i <;> simp <;> omega
  have hsum : ∑ i, (![p - 1, 2, 3, 4] : Fin 4 → ℕ) i = (4 + 1).choose 2 + (p - 2) := by
    rw [Fin.sum_univ_four]; simp [Nat.choose]; omega
  rw [hneg, map_neg, raisingPower (by omega) (by omega) _ (p - 2) hl hsum (by omega), coeff_l' hp7]
  rw [← neg_mul, ← map_neg]
  norm_num

/-! ### The weight count and `π_0 Π` -/

lemma wtLE_RT {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (hF : WtLE N F) : WtLE (N + 1) (RT p F) := by
  rw [RT, Derivation.add_apply]
  refine (wtLE_raising hF).add ((wtLE_opT hF).mono ?_)
  have := hp.out.two_le
  omega

/-- `(R + T)^(m+1) Π = R^m T Π + E` with `E` of weight at most `10b + m + 1 - 2b`. -/
lemma rt_iterate_Pi (hp7 : 7 ≤ p) (m : ℕ) :
    ∃ E : MvPolynomial (Fin p) (ZMod p), WtLE (10 * ((p : ℤ) - 1) + (m + 1) - 2 * ((p : ℤ) - 1)) E ∧
      trunc p ((⇑(RT p))^[m + 1] (basisForm p (topIndex 4))) =
        trunc p ((⇑(raising p))^[m] (opT p (basisForm p (topIndex 4)))) + E := by
  set Pt := basisForm p (topIndex 4)
  have hPt : WtLE (10 * ((p : ℤ) - 1)) Pt := by
    have h := wtLE_of_hom (basisForm_hom_weight (p := p) (top_mem_basisIndex hp7))
    convert h using 1
    simp [topIndex, Fin.sum_univ_four]
    have := hp.out.two_le
    push_cast [Nat.cast_sub (show 10 ≤ 10 * p by omega)]
    ring
  have hTPt : WtLE (10 * ((p : ℤ) - 1) + (1 - ((p : ℤ) - 1))) (opT p Pt) := wtLE_opT hPt
  have hRk : ∀ k : ℕ, WtLE (10 * ((p : ℤ) - 1) + (1 - ((p : ℤ) - 1)) + k) ((⇑(raising p))^[k] (opT p Pt)) := by
    intro k
    induction k with
    | zero => simpa using hTPt
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := wtLE_raising ih
      convert this using 1
      push_cast; ring
  induction m with
  | zero =>
    refine ⟨0, WtLE.zero _, ?_⟩
    rw [add_zero, Function.iterate_one, Function.iterate_zero, id, RT, Derivation.add_apply, map_add,
      trunc_raising_basisForm_top (by omega) (by omega), zero_add]
  | succ m ih =>
    obtain ⟨E, hE, hEq⟩ := ih
    refine ⟨trunc p (opT p (trunc p ((⇑(raising p))^[m] (opT p Pt)))) + trunc p (RT p E), ?_, ?_⟩
    · refine WtLE.add ?_ ?_
      · refine WtLE.trunc ((wtLE_opT (hRk m).trunc).mono ?_)
        push_cast; omega
      · refine WtLE.trunc ((wtLE_RT hE).mono ?_)
        push_cast; omega
    · rw [Function.iterate_succ_apply', ← trunc_derivation_trunc, hEq, map_add, RT, Derivation.add_apply,
        Derivation.add_apply, map_add, map_add, trunc_derivation_trunc (raising p), ← Function.iterate_succ_apply'
        (⇑(raising p))]
      rw [add_assoc]

/-- **`π_0 Π = -9 Π + G'`** with `G' ∈ 𝒦_4` of weight at most `10b - 1`. -/
theorem piZero (hp7 : 7 ≤ p) (hbasis : KernelBasisStatement p 4) : PiZeroStatement p := by
  set Pt := basisForm p (topIndex 4)
  obtain ⟨E, hE, hEq⟩ := rt_iterate_Pi hp7 (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega, trunc_raising_opT_Pi hp7] at hEq
  have hPt : Pt ∈ kernelSpace p 4 := basisForm_mem hbasis (top_mem_basisIndex hp7)
  refine ⟨Pt - trunc p ((⇑(RT p))^[p - 1] Pt) - C (-9) * Pt, ?_, ?_, by ring⟩
  · refine Submodule.sub_mem _ (Submodule.sub_mem _ hPt (trunc_iterate_mem hPt _)) ?_
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hPt
  · have : Pt - trunc p ((⇑(RT p))^[p - 1] Pt) - C (-9) * Pt = 0 - E := by
      rw [hEq]
      have : (C (10 : ZMod p) : MvPolynomial (Fin p) (ZMod p)) = 1 - C (-9) := by
        rw [← map_one C, ← map_sub]; norm_num
      rw [this]; ring
    rw [this]
    refine (WtLE.sub (WtLE.zero _) hE).mono ?_
    push_cast [Nat.cast_sub (show 2 ≤ p by omega)]
    omega

end AlonTarsiFourP
