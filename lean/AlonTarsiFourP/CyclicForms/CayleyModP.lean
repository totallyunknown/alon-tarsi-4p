/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CayleyCoefficients
import AlonTarsiFourP.CyclicForms.SupportSumsLarge

/-!
# Corollary 3.16 (b), second step: reduction modulo `p`

* `B_dp_sub`: `B_p(dp - a) = q - a` for `a ≤ d < p`.
* `cayleyConst_div`: `c_a/p^a ≡ (-d)^a` for `c_a = ∏_(i<a) ∏_(j<p) (dp - i + j)`: for each `i` exactly the factor
  `j = i` is divisible by `p`, namely `dp`, and the others have product `∏_(j ≠ i) (j - i) ≡ -1`.
* `orbit_cayley`: modulo `p`, the signed sum over the `a`-tuples of permutations reduces to the tuples of
  translations, by the simultaneous rotation of rows and columns (orbits of length `p`), when `N` is circulant;
  translations are even permutations for odd `p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX permExp sgn)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `B_p(dp - a)` -/

lemma g_dp_sub {d a j : ℕ} (hd : d < p) (had : a ≤ d) (hj : 1 ≤ j) :
    g p j (d * p - a) + (if j ≤ a then 1 else 0) = g p j (d * p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  by_cases hjd : j ≤ d
  · rw [g_dp hd hj hjd]
    unfold g
    simp only [Nat.add_sub_cancel]
    obtain ⟨e, rfl⟩ : ∃ e, d = j + e := ⟨d - j, by omega⟩
    have e1 : (j + e) * (q + 1) = j * q + e * q + j + e := by ring
    have e3 : (q + 1) * e = e * q + e := by ring
    have e2 : (q + 1) * (e + 1) = e * q + e + q + 1 := by ring
    split_ifs with hja
    · have hm : (j + e) * (q + 1) - a - j * q + q = (q + 1) * e + (q + j - a) := by
        rw [e1, e3]; omega
      rw [hm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    · have hm : (j + e) * (q + 1) - a - j * q + q = (q + 1) * (e + 1) + (j - 1 - a) := by
        rw [e1, e2]; omega
      rw [hm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      omega
  · push Not at hjd
    rw [g_dp_eq_zero hd (by omega), if_neg (by omega), add_zero]
    unfold g
    simp only [Nat.add_sub_cancel]
    have h1 : d * (q + 1) ≤ j * q := by nlinarith
    have : d * (q + 1) - a ≤ j * q := le_trans (Nat.sub_le _ _) h1
    rw [Nat.sub_eq_zero_of_le this, zero_add]
    exact Nat.div_eq_of_lt (by omega)

/-- `B_p(dp - a) = binom(d+1, 2) - a` for `a ≤ d < p`. -/
lemma B_dp_sub {d a : ℕ} (hd : d < p) (had : a ≤ d) : B p p (d * p - a) = (d + 1).choose 2 - a := by
  have h : ∑ j ∈ Icc 1 p, (g p j (d * p - a) + if j ≤ a then 1 else 0) = ∑ j ∈ Icc 1 p, g p j (d * p) :=
    sum_congr rfl fun j hj => g_dp_sub hd had (mem_Icc.1 hj).1
  rw [sum_add_distrib] at h
  have hc : ∑ j ∈ Icc 1 p, (if j ≤ a then 1 else 0) = a := by
    rw [sum_boole, show (Icc 1 p).filter (fun j => j ≤ a) = Icc 1 a by
      ext j; simp only [mem_filter, mem_Icc]; omega]
    simp
  rw [hc] at h
  have h2 : ∑ j ∈ Icc 1 p, g p j (d * p) = (d + 1).choose 2 := by rw [← B_dp (n := p) hd (by omega)]; rfl
  rw [h2] at h
  rw [B]; omega

/-! ## The constant `c_a` -/

lemma prod_erase_sub_self (i : ℕ) (hi : i < p) :
    ∏ j ∈ (range p).erase i, (((j : ℕ) : ZMod p) - i) = -1 := by
  have h1 : (range p).erase i = range i ∪ Ioo i p := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ioo]; omega
  rw [h1, prod_union (by
    rw [Finset.disjoint_left]; intro j hj hj'; simp only [mem_range, mem_Ioo] at hj hj'; omega)]
  have h2 : ∏ j ∈ range i, (((j : ℕ) : ZMod p) - i) = (-1) ^ i * ((i ! : ℕ) : ZMod p) := by
    rw [← prod_range_reflect, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      show (-1 : ZMod p) ^ i = ∏ _j ∈ range i, (-1) by rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have h3 : ∏ j ∈ Ioo i p, (((j : ℕ) : ZMod p) - i) = (((p - 1 - i) ! : ℕ) : ZMod p) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    rw [show Ioo i p = (range (p - 1 - i)).map (addLeftEmbedding (i + 1)) by
      ext j; simp only [mem_Ioo, mem_map, mem_range, addLeftEmbedding_apply]
      constructor
      · intro h; exact ⟨j - (i + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega, prod_map]
    refine prod_congr rfl fun j _ => ?_
    simp only [addLeftEmbedding_apply]
    push_cast; ring
  rw [h2, h3, mul_assoc, wilson_split (by omega), ← pow_add, show i + (i + 1) = 2 * i + 1 by ring, pow_succ,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The constant of the iterated Cayley identity** modulo `p`: `p^a ∣ c_a` and `c_a/p^a ≡ (-d)^a`. -/
lemma cayleyConst_div {d a : ℕ} (hd : d < p) (had : a ≤ d) :
    (p : ℤ) ^ a ∣ ∏ i ∈ range a, ∏ j ∈ range p, ((d * p - i + j : ℕ) : ℤ) ∧
      (((∏ i ∈ range a, ∏ j ∈ range p, ((d * p - i + j : ℕ) : ℤ)) / (p : ℤ) ^ a : ℤ) : ZMod p) = (-(d : ZMod p)) ^ a := by
  have hp1 := hp.out.one_lt
  have hsplit : ∀ i ∈ range a, ∏ j ∈ range p, ((d * p - i + j : ℕ) : ℤ) =
      (p : ℤ) * ((d : ℤ) * ∏ j ∈ (range p).erase i, ((d * p - i + j : ℕ) : ℤ)) := by
    intro i hi
    have hi' : i < p := by have := mem_range.1 hi; omega
    rw [← mul_prod_erase _ _ (mem_range.2 hi'), show d * p - i + i = d * p by
      have : i ≤ d * p := by have := mem_range.1 hi; nlinarith
      omega]
    push_cast; ring
  rw [prod_congr rfl hsplit, prod_mul_distrib, prod_const, card_range]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), Int.cast_prod]
  rw [show (-(d : ZMod p)) ^ a = ∏ i ∈ range a, ((d : ZMod p) * (-1)) by rw [prod_const, card_range]; ring]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < p := by have := mem_range.1 hi; omega
  push_cast
  congr 1
  rw [← prod_erase_sub_self i hi']
  refine prod_congr rfl fun j hj => ?_
  have hjp : j < p := mem_range.1 (mem_of_mem_erase hj)
  have : i ≤ d * p := by have := mem_range.1 hi; nlinarith
  rw [Nat.cast_sub this, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
  ring

/-! ## Circulant exponents and translations -/

/-- The exponent of the circulant `C(m)`. -/
noncomputable def Ncirc (m : Fin p → ℕ) : Fin p × Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun w => m (w.2 - w.1)

lemma tabOf_Ncirc (m : Fin p → ℕ) : tabOf (Ncirc m) = circ m := rfl

/-- The indicator seed of a position. -/
def eS (c : Fin p) : Fin p → ℕ := fun x => if x = c then 1 else 0

lemma permExp_addRight_eq (c : Fin p) : permExp (Equiv.addRight c) = Ncirc (eS (-c)) := by
  ext ⟨u, v⟩
  rw [AlonTarsiConstants.permExp_apply]
  have hr : (Ncirc (eS (-c))) (u, v) = if v - u = -c then 1 else 0 := rfl
  rw [hr]
  have : ((Equiv.addRight c) v = u) ↔ (v - u = -c) := by
    simp only [Equiv.coe_addRight]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  by_cases h : (Equiv.addRight c) v = u
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

lemma Ncirc_add (m m' : Fin p → ℕ) : Ncirc (m + m') = Ncirc m + Ncirc m' := by
  ext w; simp [Ncirc]

lemma Ncirc_sum {ι : Type*} (s : Finset ι) (m : ι → Fin p → ℕ) : Ncirc (∑ i ∈ s, m i) = ∑ i ∈ s, Ncirc (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [Ncirc]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, Ncirc_add, ih]

/-! ## The rotation action on tuples of permutations -/

/-- The conjugation by the translation by `g`: `x ↦ σ(x - g) + g`. -/
def conjR (g : Fin p) (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) :=
  ((Equiv.addRight g).symm.trans σ).trans (Equiv.addRight g)

lemma conjR_apply (g : Fin p) (σ : Equiv.Perm (Fin p)) (x : Fin p) : conjR g σ x = σ (x - g) + g := by
  simp [conjR, sub_eq_add_neg]

lemma permExp_conjR (g : Fin p) (σ : Equiv.Perm (Fin p)) (u v : Fin p) :
    permExp (conjR g σ) (u, v) = permExp σ (u - g, v - g) := by
  rw [AlonTarsiConstants.permExp_apply, AlonTarsiConstants.permExp_apply, conjR_apply]
  have : (σ (v - g) + g = u) ↔ (σ (v - g) = u - g) := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  by_cases h : σ (v - g) + g = u
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

lemma conjR_zero (σ : Equiv.Perm (Fin p)) : conjR 0 σ = σ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  ext x; rw [conjR_apply]; simp

lemma conjR_add (g h : Fin p) (σ : Equiv.Perm (Fin p)) : conjR (g + h) σ = conjR g (conjR h σ) := by
  ext x; rw [conjR_apply, conjR_apply, conjR_apply, show x - (g + h) = x - g - h by abel]; abel_nf

lemma eq_addRight_of_fixed {σ : Equiv.Perm (Fin p)} (h : ∀ g, conjR g σ = σ) :
    σ = Equiv.addRight (σ 0) := by
  ext x
  have := congrArg (fun e : Equiv.Perm (Fin p) => e x) (h x)
  simp only [conjR_apply, sub_self] at this
  rw [← this]; simp [add_comm]

lemma conjR_addRight (g c : Fin p) : conjR g (Equiv.addRight c) = Equiv.addRight c := by
  ext x; rw [conjR_apply]; simp; abel_nf

/-! ## The orbit reduction -/

/-- **The orbit reduction.** For a circulant `N = C(m)` and odd `p`, modulo `p` the sum over the `a`-tuples of
permutations of `sgn · G_s(N + P_(τ_1) + ⋯ + P_(τ_a))/p^B` reduces to the tuples of translations. -/
theorem orbit_cayley (hp2 : p ≠ 2) (s B0 a : ℕ) (m : Fin p → ℕ)
    (hdvd : ∀ T : Matrix (Fin p) (Fin p) ℕ, (p : ℤ) ^ B0 ∣ G s T) :
    (((∑ τ : Fin a → Equiv.Perm (Fin p), (∏ i, sgn (τ i)) * G s (tabOf (Ncirc m + ∑ i, permExp (τ i)))) /
        (p : ℤ) ^ B0 : ℤ) : ZMod p) =
      ∑ c : Fin a → Fin p, (((G s (circ (m + ∑ i, eS (c i))) / (p : ℤ) ^ B0 : ℤ)) : ZMod p) := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  set X := Fin a → Equiv.Perm (Fin p)
  set k : X → ℤ := fun τ => ((∏ i, sgn (τ i)) * G s (tabOf (Ncirc m + ∑ i, permExp (τ i)))) / (p : ℤ) ^ B0 with hk
  have hpB : (p : ℤ) ^ B0 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hterm : ∀ τ : X, (∏ i, sgn (τ i)) * G s (tabOf (Ncirc m + ∑ i, permExp (τ i))) = (p : ℤ) ^ B0 * k τ :=
    fun τ => (Int.mul_ediv_cancel' (Dvd.dvd.mul_left (hdvd _) _)).symm
  rw [sum_congr rfl fun τ _ => hterm τ, ← mul_sum, Int.mul_ediv_cancel_left _ hpB, Int.cast_sum]
  letI act : AddAction (Fin p) X :=
    { vadd := fun g τ i => conjR g (τ i)
      zero_vadd := fun τ => funext fun i => conjR_zero (τ i)
      add_vadd := fun g h τ => funext fun i => conjR_add g h (τ i) }
  have hvadd : ∀ (g : Fin p) (τ : X) (i : Fin a), (g +ᵥ τ) i = conjR g (τ i) := fun _ _ _ => rfl
  have hf : ∀ (g : Fin p) (τ : X), ((k (g +ᵥ τ) : ℤ) : ZMod p) = (k τ : ZMod p) := by
    intro g τ
    simp only [hk, hvadd]
    congr 3
    · refine prod_congr rfl fun i _ => ?_
      simp only [sgn, conjR, Equiv.Perm.sign_symm_trans_trans]
    · have : tabOf (Ncirc m + ∑ i, permExp (conjR g (τ i))) =
          (tabOf (Ncirc m + ∑ i, permExp (τ i))).submatrix (Equiv.subRight g) (Equiv.subRight g) := by
        ext u v
        simp only [tabOf, Matrix.submatrix_apply, Equiv.subRight_apply, Finsupp.coe_add, Pi.add_apply,
          Finsupp.finsetSum_apply, permExp_conjR]
        congr 1
        simp only [Ncirc, Finsupp.coe_equivFunOnFinite_symm]
        congr 1; abel
      rw [this, G_rot]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup (G := Fin p) (fun τ : X => ((k τ : ℤ) : ZMod p)) hf hp.out
    (k := 1) (by simp)
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hy
  rw [hy]
  -- the fixed tuples are the tuples of translations
  have hfix : univ.filter (fun τ : X => ∀ g : Fin p, g +ᵥ τ = τ) =
      univ.image (fun c : Fin a → Fin p => fun i => Equiv.addRight (c i)) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨fun i => τ i 0, funext fun i => ?_⟩
      exact (eq_addRight_of_fixed fun g => congrFun (h g) i).symm
    · rintro ⟨c, rfl⟩ g
      funext i
      exact conjR_addRight g (c i)
  rw [hfix, sum_image (fun c _ c' _ h => _root_.funext fun i => by
    have := congrArg (fun τ : X => τ i 0) h
    simpa using this)]
  refine Fintype.sum_equiv (Equiv.neg (Fin a → Fin p)) _ _ fun c => ?_
  simp only [hk, sgn, sign_addRight_of_odd hodd, Units.val_one, prod_const_one, one_mul, permExp_addRight_eq,
    ← Ncirc_sum, ← Ncirc_add, tabOf_Ncirc, Equiv.neg_apply, Pi.neg_apply, neg_neg]

end AlonTarsiFourP
