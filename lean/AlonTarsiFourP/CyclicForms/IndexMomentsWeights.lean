/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SupportSumsLarge
import AlonTarsiFourP.FourColours.PiZero

/-!
# Corollary 3.20, the moment side: `π_a Π`

Let `Π = 𝒫_(1,...,d)(A)`, `Z = R + T` and `π_a = 1 - (Z - a)^b`. For `1 ≤ d ≤ b` and odd `p`:

* `negOpTT_Pi_gen`: `T Π = -𝒫_(b,2,...,d)` in the truncated ring, by Lemma 3.4 (d) with `j = b` applied to `-T`: the
  first factor `P_b` becomes `P_1`, the second gets an index divisible by `p`, and the other terms vanish by
  Lemma 3.4 (b).
* `chDet_lP`: `det(binom(l_i - 1, j)) = q` for `l = (b, 2, ..., d)`, from `det(binom(x_i, j)) ∏_(j<d) j! = Δ(x)`
  (`chDet_mul_prod_factorial`).
* `trunc_raising_opT_Pi_gen`: `R^(b-1) T Π = q Π`, by equation (3.5).
* `trunc_piM_Pi`: `π_a Π = (1_(a=0) - q) Π + E` with `E` of weight less than `q b`: in a word of `(Z - a)^b` the
  first letter `T` lowers the weight by `b - 1`, and `R Π = 0`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The binomial determinant -/

lemma chDet_mul_prod_factorial {d : ℕ} (l : Fin d → ℕ) :
    chDet p l * ∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p) = vdm (fun i => (((l i - 1 : ℕ)) : ZMod p)) := by
  have h1 := ffMat_det_eq (p := p) (fun i => l i - 1)
  rw [vdm_eq_det, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin d => descPochhammer (ZMod p) j)
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)]
  have h2 : (Matrix.of fun i j : Fin d => (descPochhammer (ZMod p) (j : ℕ)).eval (((l i - 1 : ℕ)) : ZMod p)) =
      ffMat (p := p) (fun i => l i - 1) := by
    ext i j; simp [ffMat, descPochhammer_eval_eq_descFactorial]
  rw [h2, h1, mul_comm]; rfl

lemma prod_factorial_eq_vdm (d : ℕ) :
    ∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p) = vdm (fun i : Fin d => ((i : ℕ) : ZMod p)) := by
  have h := chDet_mul_prod_factorial (p := p) (topIndex d)
  have h1 : chDet p (topIndex d) = 1 := by
    rw [chDet]; simpa [topIndex] using det_binom_id (p := p) d
  rw [h1, one_mul] at h
  rw [h]; simp [topIndex]

variable (p) in
/-- The index vector `(b, 2, ..., d)`. -/
def lP (d : ℕ) : Fin d → ℕ := fun i => if (i : ℕ) = 0 then p - 1 else (i : ℕ) + 1

lemma prod_add_three_mul_two (n : ℕ) : (∏ j ∈ range n, (j + 3)) * 2 = (n + 2) ! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih, show n + 1 + 2 = (n + 2) + 1 by ring, Nat.factorial_succ (n + 2)]; ring

/-- `det(binom(l_i - 1, j)) = q` for `l = (b, 2, ..., d)`. -/
lemma chDet_lP (hp2 : p ≠ 2) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) :
    chDet p (lP p d) = (((d + 1).choose 2 : ℕ) : ZMod p) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have h1 := chDet_mul_prod_factorial (p := p) (lP p (d' + 1))
  have h2 := prod_factorial_eq_vdm (p := p) (d' + 1)
  rw [vdm_succ] at h1 h2
  set V := vdm (fun j : Fin d' => (((j.succ : Fin (d' + 1)) : ℕ) : ZMod p)) with hV
  have hc : ∀ j : Fin d', (((lP p (d' + 1) j.succ - 1 : ℕ)) : ZMod p) = (((j.succ : Fin (d' + 1)) : ℕ) : ZMod p) := by
    intro j; simp [lP]
  simp only [hc] at h1
  rw [← hV] at h1
  have hc0 : (((lP p (d' + 1) 0 - 1 : ℕ)) : ZMod p) = -2 := by
    simp only [lP, Fin.val_zero, if_true]
    rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  rw [hc0] at h1
  simp only [Fin.val_succ, Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h1 h2
  have hfac : ∏ j : Fin d', ((j : ℕ) + 1 : ZMod p) = ((d' ! : ℕ) : ZMod p) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((j : ℕ) + 1 : ZMod p)) d']
    rw [Nat.factorial_eq_prod_range_add_one]; push_cast; rfl
  have hprod3 : ∏ j : Fin d', ((j : ℕ) + 1 - -2 : ZMod p) = ((∏ j ∈ range d', (j + 3) : ℕ) : ZMod p) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((j : ℕ) + 1 - -2 : ZMod p)) d']
    push_cast
    refine prod_congr rfl fun j _ => by ring
  rw [hfac] at h2
  rw [hprod3] at h1
  have hne : (∏ j : Fin (d' + 1), (((j : ℕ) ! : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => factorial_ne_zero_zmod (by omega)
  have hV0 : V ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact hne h2
  rw [h2, ← mul_assoc] at h1
  have h3 : chDet p (lP p (d' + 1)) * ((d' ! : ℕ) : ZMod p) = ((∏ j ∈ range d', (j + 3) : ℕ) : ZMod p) :=
    mul_right_cancel₀ hV0 h1
  have h4 := congrArg (fun n : ℕ => (n : ZMod p)) (prod_add_three_mul_two d')
  have h5 := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.choose_mul_factorial_mul_factorial (show 2 ≤ d' + 2 by omega))
  simp only [Nat.cast_mul] at h4 h5
  rw [show d' + 2 - 2 = d' by omega, Nat.factorial_two] at h5
  simp only [Nat.cast_ofNat] at h4 h5
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hd0 : ((d' ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  rw [show d' + 1 + 1 = d' + 2 by ring]
  apply mul_right_cancel₀ (mul_ne_zero hd0 h2ne)
  rw [← mul_assoc, h3, h4, ← h5]
  ring

/-! ## `T Π = -𝒫_(b,2,...,d)` -/

lemma prod_erase_mul_eq_gen {S : Type*} [CommRing S] {d : ℕ} (f : Fin d → S) (i : Fin d) (c x : S) :
    (∏ i' ∈ univ.erase i, f i') * (c * x) = c * ∏ i', Function.update f i x i' := by
  classical
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

/-- `-T Π = 𝒫_(b,2,...,d)` in the truncated ring. -/
theorem negOpTT_Pi_gen {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) :
    (-opTT p) (Pprod p (topIndex d) (momentSeriesT p)) = Pprod p (lP p d) (momentSeriesT p) := by
  classical
  have hp1 := hp.out.one_lt
  rw [nilpotentD p hp.out _ (augIdeal (Fin p) p) (momentSeriesT p) momentSeriesT_nilp (-opTT p) (p - 1)
    negOpTT_augIdeal negOpTT_coeff d (topIndex d) (topIndex_bounds hd)]
  set A := momentSeriesT p
  have hB := (nilpotentB p hp.out _ (augIdeal (Fin p) p) A momentSeriesT_nilp d).2.2
  set n : Fin d → ℕ := fun i' => ((i' : ℕ) + 1) * p - topIndex d i' with hn
  set i₀ : Fin d := ⟨0, by omega⟩
  rw [sum_eq_single i₀]
  · have e0 : ((i₀ : ℕ) + 1) * p - topIndex d i₀ + 1 - (p - 1) = 1 := by
      simp only [i₀, topIndex]; omega
    rw [e0, Nat.cast_one, one_mul, Pprod, ← mul_prod_erase univ _ (mem_univ i₀), mul_comm]
    congr 1
    · congr 1; simp only [lP, i₀, if_true]; omega
    · refine prod_congr rfl fun i' hi' => ?_
      have : (i' : ℕ) ≠ 0 := fun h => (mem_erase.1 hi').1 (Fin.ext h)
      simp [lP, topIndex, this]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hi1 : (i : ℕ) = 1
    · have e1 : ((i : ℕ) + 1) * p - topIndex d i + 1 - (p - 1) = p := by
        simp only [topIndex, hi1]; omega
      rw [e1, show ((p : ℕ) : TruncRing (Fin p) p) = 0 from by
        rw [← map_natCast (algebraMap (ZMod p) (TruncRing (Fin p) p)), ZMod.natCast_self, map_zero],
        zero_mul, mul_zero]
    · rw [prod_erase_mul_eq_gen (fun i' => P p (n i') A) i]
      have hi2 : 2 ≤ (i : ℕ) := by omega
      have hm : ((i : ℕ) + 1) * p - topIndex d i + 1 - (p - 1) = (i : ℕ) * p - ((i : ℕ) - 1) := by
        simp only [topIndex]
        have : ((i : ℕ) + 1) * p = (i : ℕ) * p + p := by ring
        have : 2 * p ≤ (i : ℕ) * p := Nat.mul_le_mul_right _ hi2
        omega
      rw [hm]
      have hupd : Function.update (fun i' => P p (n i') A) i (P p ((i : ℕ) * p - ((i : ℕ) - 1)) A) =
          fun i' => P p (Function.update n i ((i : ℕ) * p - ((i : ℕ) - 1)) i') A := by
        funext i'
        by_cases h : i' = i
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [hupd]
      have hil : (i : ℕ) < d := i.2
      have hz : ∏ i', P p (Function.update n i ((i : ℕ) * p - ((i : ℕ) - 1)) i') A = 0 := by
        refine hB _ (fun i' => ?_) ?_
        · by_cases h : i' = i
          · subst h
            rw [Function.update_self]
            refine ⟨?_, not_dvd_mul_sub (by omega) (by omega) (by omega)⟩
            have : 2 * p ≤ (i' : ℕ) * p := Nat.mul_le_mul_right _ hi2
            omega
          · rw [Function.update_of_ne h]
            simp only [hn, topIndex]
            refine ⟨?_, not_dvd_mul_sub (by omega) (by omega) (by omega)⟩
            have : p ≤ ((i' : ℕ) + 1) * p := Nat.le_mul_of_pos_left _ (by omega)
            have : (i' : ℕ) + 1 < p := by have := i'.2; omega
            omega
        · have hq : ∀ i' : Fin d, Function.update n i ((i : ℕ) * p - ((i : ℕ) - 1)) i' / p =
              Function.update (fun i' : Fin d => (i' : ℕ)) i ((i : ℕ) - 1) i' := by
            intro i'
            by_cases h : i' = i
            · subst h
              rw [Function.update_self, Function.update_self]
              exact div_mul_sub (by omega) (by omega) (by omega)
            · rw [Function.update_of_ne h, Function.update_of_ne h]
              simp only [hn, topIndex]
              have := div_mul_sub (p := p) (a := (i' : ℕ) + 1) (c := (i' : ℕ) + 1) (by omega)
                (by have := i'.2; omega) (by omega)
              rw [this]; omega
          rw [sum_congr rfl fun i' _ => hq i', Finset.sum_update_of_mem (mem_univ i)]
          have hs := sum_fin_val d
          have hsplit : ∑ i' ∈ univ \ {i}, (i' : ℕ) + (i : ℕ) = d.choose 2 := by
            rw [← hs, ← sum_sdiff (subset_univ {i}) (f := fun i' : Fin d => (i' : ℕ)), sum_singleton]
          omega
      rw [hz, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- `T Π = -𝒫_(b,2,...,d)`, reduced. -/
lemma trunc_opT_Pi_gen {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) :
    trunc p (opT p (basisForm p (topIndex d))) = -basisForm p (lP p d) := by
  rw [← trunc_basisForm' (p := p) (lP p d), ← map_neg]
  refine (mkT_eq_iff _ _).1 ?_
  rw [← descend_mkT, mkT_basisForm, map_neg, mkT_basisForm, ← negOpTT_Pi_gen hd1 hd, Derivation.neg_apply,
    neg_neg]
  rfl

lemma sum_range_add_two (n : ℕ) : ∑ j ∈ range n, (j + 2) + 1 = (n + 2).choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, show n + 1 + 2 = (n + 2) + 1 by ring, choose_succ_two]; omega

lemma sum_lP {d : ℕ} (hd1 : 1 ≤ d) (hp1 : 1 < p) : ∑ i, lP p d i = (d + 1).choose 2 + (p - 2) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have : ∑ j : Fin d', lP p (d' + 1) j.succ = ∑ j ∈ range d', (j + 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => j + 2) d']
    refine sum_congr rfl fun j _ => ?_
    simp [lP]
  rw [this]
  have h := sum_range_add_two d'
  simp only [lP, Fin.val_zero, if_true]
  rw [show d' + 1 + 1 = d' + 2 by ring]
  omega

/-- **`R^(b-1) T Π = q Π`**, reduced. -/
lemma trunc_raising_opT_Pi_gen (hp2 : p ≠ 2) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) :
    trunc p ((⇑(raising p))^[p - 2] (opT p (basisForm p (topIndex d)))) =
      C (((d + 1).choose 2 : ℕ) : ZMod p) * basisForm p (topIndex d) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  rw [← trunc_raising_iterate_trunc, trunc_opT_Pi_gen hd1 hd]
  have hneg : ∀ m : ℕ, (⇑(raising p))^[m] (-basisForm p (lP p d)) = -(⇑(raising p))^[m] (basisForm p (lP p d)) := by
    intro m
    induction m with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']
  have hl : ∀ i, 1 ≤ lP p d i ∧ lP p d i ≤ p - 1 := by
    intro i; simp only [lP]; split_ifs <;> have := i.2 <;> omega
  rw [hneg, map_neg, raisingPower hp2 hd _ (p - 2) hl (sum_lP hd1 (by omega)) (by omega)]
  have hodd : Odd (p - 2) := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    exact ⟨k - 1, by omega⟩
  have hfac : (((p - 2)! : ℕ) : ZMod p) = 1 := by
    have hw := ZMod.wilsons_lemma (p := p)
    rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show ((p - 2 + 1 : ℕ) : ZMod p) = -1 by
        rw [show p - 2 + 1 = p - 1 by omega, Nat.cast_sub (by omega), ZMod.natCast_self]; simp] at hw
    linear_combination -hw
  have hdet : (Matrix.of fun i j : Fin d => (((lP p d i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det =
      (((d + 1).choose 2 : ℕ) : ZMod p) := chDet_lP hp2 hd1 hd
  rw [hdet, hfac, hodd.neg_one_pow, ← neg_mul, ← map_neg]
  congr 2
  ring

/-! ## Weights -/

lemma wtLE_C_mul {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) (c : ZMod p) : WtLE N (C c * F) :=
  fun m hm => h m (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hm))

lemma wtLE_Pi (d : ℕ) : WtLE (((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) (basisForm p (topIndex d)) :=
  wtLE_of_hom (isWeightedHomogeneous_basisForm_top d)

lemma wtLE_raising_iterate {N : ℤ} {F : MvPolynomial (Fin p) (ZMod p)} (h : WtLE N F) (m : ℕ) :
    WtLE (N + m) ((⇑(raising p))^[m] F) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := wtLE_raising ih
    convert this using 1
    push_cast; ring

/-- `(R + T)^(m+1) Π = R^m T Π + E` with `E` of weight at most `q b + m + 1 - 2b`. -/
lemma rt_iterate_Pi_gen (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) {w : ℤ} (hPt : WtLE w (basisForm p (topIndex d)))
    (m : ℕ) :
    ∃ E : MvPolynomial (Fin p) (ZMod p), WtLE (w + (m + 1) - 2 * ((p : ℤ) - 1)) E ∧
      trunc p ((⇑(RT p))^[m + 1] (basisForm p (topIndex d))) =
        trunc p ((⇑(raising p))^[m] (opT p (basisForm p (topIndex d)))) + E := by
  set Pt := basisForm p (topIndex d)
  have hTPt : WtLE (w + (1 - ((p : ℤ) - 1))) (opT p Pt) := wtLE_opT hPt
  have hRk : ∀ k : ℕ, WtLE (w + (1 - ((p : ℤ) - 1)) + k) ((⇑(raising p))^[k] (opT p Pt)) :=
    fun k => wtLE_raising_iterate hTPt k
  induction m with
  | zero =>
    refine ⟨0, WtLE.zero _, ?_⟩
    rw [add_zero, Function.iterate_one, Function.iterate_zero, id, RT, Derivation.add_apply, map_add,
      trunc_raising_basisForm_top hp2 hd, zero_add]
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

/-! ## `π_a Π` -/

variable (p) in
/-- `π_a = 1 - (Z - a)^b` on the moment polynomials, `Z = R + T`, as the binomial sum. -/
noncomputable def piM (a : ZMod p) (F : MvPolynomial (Fin p) (ZMod p)) : MvPolynomial (Fin p) (ZMod p) :=
  F - ∑ k ∈ range p, C ((((p - 1).choose k : ℕ) : ZMod p) * (-a) ^ (p - 1 - k)) * (⇑(RT p))^[k] F

lemma one_sub_neg_pow (a : ZMod p) : 1 - (-a) ^ (p - 1) = if a = 0 then 1 else 0 := by
  have hp1 := hp.out.one_lt
  split_ifs with h
  · rw [h, neg_zero, zero_pow (by omega), sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 h), sub_self]

/-- **`π_a Π = (1_(a=0) - q) Π + E`** with `E` of weight less than `q b`, in the truncated ring. -/
theorem trunc_piM_Pi (hp2 : p ≠ 2) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) (a : ZMod p) :
    ∃ E : MvPolynomial (Fin p) (ZMod p), WtLE ((((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) - 1) E ∧
      trunc p (piM p a (basisForm p (topIndex d))) =
        C ((if a = 0 then 1 else 0) - (((d + 1).choose 2 : ℕ) : ZMod p)) * basisForm p (topIndex d) + E := by
  classical
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (((d + 1).choose 2 * (p - 1) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hw]
  set Pt := basisForm p (topIndex d)
  have hPt : WtLE w Pt := hw ▸ wtLE_Pi d
  set c : ℕ → ZMod p := fun k => (((p - 1).choose k : ℕ) : ZMod p) * (-a) ^ (p - 1 - k) with hc
  -- the top term
  obtain ⟨Eb, hEb, hEqb⟩ := rt_iterate_Pi_gen hp2 hd hPt (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega, trunc_raising_opT_Pi_gen hp2 hd1 hd] at hEqb
  -- the middle terms
  have hmid : ∀ k ∈ range (p - 2), WtLE (w - 1) (C (c (k + 1)) * trunc p ((⇑(RT p))^[k + 1] Pt)) := by
    intro k hk
    have hk' := mem_range.1 hk
    obtain ⟨E, hE, hEq⟩ := rt_iterate_Pi_gen hp2 hd hPt k
    refine wtLE_C_mul ?_ _
    rw [hEq]
    refine WtLE.add (WtLE.trunc ((wtLE_raising_iterate (wtLE_opT hPt) k).mono ?_)) (hE.mono ?_)
    · push_cast; omega
    · push_cast; omega
  refine ⟨-(Eb + ∑ k ∈ range (p - 2), C (c (k + 1)) * trunc p ((⇑(RT p))^[k + 1] Pt)), ?_, ?_⟩
  · intro m hm
    rw [MvPolynomial.support_neg] at hm
    exact ((hEb.mono (by push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; omega)).add (WtLE.sum _ _ hmid)) m hm
  · rw [piM, map_sub, map_sum, trunc_basisForm']
    have hterm : ∀ k ∈ range p, trunc p (C (c k) * (⇑(RT p))^[k] Pt) = C (c k) * trunc p ((⇑(RT p))^[k] Pt) :=
      fun k _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    rw [sum_congr rfl hterm, show range p = range (p - 2 + 1 + 1) from by congr 1; omega, sum_range_succ,
      sum_range_succ']
    simp only [Function.iterate_zero, id, trunc_basisForm']
    rw [show p - 2 + 1 = p - 1 by omega, hEqb]
    have hc0 : c 0 = (-a) ^ (p - 1) := by simp [hc]
    have hcb : c (p - 1) = 1 := by simp [hc]
    rw [hc0, hcb, map_one, one_mul, ← one_sub_neg_pow]
    simp only [map_sub, map_one, map_natCast]
    have hPtt : trunc p Pt = Pt := trunc_basisForm' _
    rw [hPtt]
    simp only [Pt]
    ring

/-- The weight of `Y_0^d Y_1^b ⋯ Y_d^b` is `q b`. -/
lemma weight_topM (hd : d ≤ p - 1) : Finsupp.weight (momWeight p) (topM p d) = (d + 1).choose 2 * (p - 1) := by
  have hdp : d + 1 ≤ p := by have := hp.out.two_le; omega
  rw [Finsupp.weight_eq_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin p => (i : ℕ) ≤ d), filter_le_eq_map hdp, sum_map]
  rw [sum_eq_zero (s := univ.filter _) fun i hi => by
    have := (mem_filter.1 hi).2
    simp [topM, this], add_zero]
  have h := weight_top_z (p := p) d
  rw [Finsupp.weight_eq_sum] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  simp [topM, zwt, momWeight, show (k : ℕ) ≤ d by omega]

lemma weight_topExp_gen (hd : d ≤ p - 1) :
    Finsupp.weight (momWeight p) (topExp p d) = (d + 1).choose 2 * (p - 1) := by
  have h := topM_sub (p := p) hd
  have hle : Finsupp.single (i0 p) (p - 1 - d) ≤ topM p d := by
    rw [Finsupp.single_le_iff]; simp [topM, i0]
  have : topM p d = topExp p d + Finsupp.single (i0 p) (p - 1 - d) := by
    rw [← h, tsub_add_cancel_of_le hle]
  rw [← weight_topM hd, this, map_add, Finsupp.weight_single]
  simp [momWeight, i0]

end AlonTarsiFourP
