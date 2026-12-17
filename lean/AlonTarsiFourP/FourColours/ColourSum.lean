/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSymmetry
import AlonTarsiFourP.Basic.Statements
import AlonTarsiFourP.Basic.Vandermonde
import AlonTarsiFourP.Residue.TrivialSeeds

/-!
# The colour polynomials and Lemma 6.4

For a set `S` of positions in `𝖴 = {1,2,3}^2` (indexed by `Fin 3 × Fin 3`), the colour polynomial is
`C_S(u) = ∑ ∏_i A(W_i) ∏_(e ∈ S) (∑_i u_i W_(i,e))^b`, the sum over `W_0, …, W_3` with `∑_i W_i = 0`.

* `colourPoly p S`: `C_S` in `𝔽_p[u_0, …, u_3]`.
* `ColourDivStatement p`: `Δ(u)^p` divides every `C_S` (the divisibility behind (6.1) and Lemma 6.4); proved from the
  four-colour expansion in the group algebra.
* `colourSum_eq_incl_excl`: `𝒞(u) = ∑_S (-1)^|S| C_S(u)` at every `u ∈ 𝔽_p^4` (via `1 - x^b = 1_(x = 0)`).
* `colour_sum` (**Lemma 6.4**): `c_p = ∑_(a,c,d ∈ 𝔽_p) Δ(0,a,c,d) Q(0,a,c,d)` with `Q = -C_𝖴/Δ^p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The position of `𝖴` with index `u = (i, j)`: `(i + 1, j + 1)`. -/
def uPos (u : Fin 3 × Fin 3) : Fin 4 × Fin 4 := (u.1.succ, u.2.succ)

/-- The linear form `∑_i u_i W_(i,e)`. -/
noncomputable def linForm (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (e : Fin 4 × Fin 4) :
    MvPolynomial (Fin 4) (ZMod p) :=
  ∑ i, C (W i e.1 e.2) * X i

open scoped Classical in
/-- The colour polynomial `C_S(u) = ∑_(∑ W_i = 0) ∏_i A(W_i) ∏_(e ∈ S) (∑_i u_i W_(i,e))^b`. -/
noncomputable def colourPoly (p : ℕ) [Fact p.Prime] (S : Finset (Fin 3 × Fin 3)) : MvPolynomial (Fin 4) (ZMod p) :=
  ∑ W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p), if ∑ i, W i = 0 then
    C (∏ i, resWeight p (W i)) * ∏ e ∈ S, linForm W (uPos e) ^ (p - 1) else 0

/-- `Δ(u)^p` divides every colour polynomial (the four-colour divisibility of Section 6.2). -/
def ColourDivStatement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ S : Finset (Fin 3 × Fin 3), (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p ∣ colourPoly p S

lemma eval_linForm (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (e : Fin 4 × Fin 4) (u : Fin 4 → ZMod p) :
    eval u (linForm W e) = (∑ i, u i • W i) e.1 e.2 := by
  simp [linForm, Matrix.sum_apply, mul_comm]

/-- `1 - x^b` is the indicator of `x = 0` on `𝔽_p`. -/
lemma one_sub_pow_eq_ite (x : ZMod p) : 1 - x ^ (p - 1) = if x = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; rw [zero_pow (by have := hp.out.one_lt; omega), sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one h, sub_self]

/-- A matrix of `V` vanishes if its entries on `𝖴 = {1,2,3}^2` vanish. -/
lemma InV_eq_zero_of_U {W : Matrix (Fin 4) (Fin 4) (ZMod p)} (hW : InV p W) (h : ∀ u : Fin 3 × Fin 3, W u.1.succ u.2.succ = 0) :
    W = 0 := by
  have hrow : ∀ i : Fin 3, W i.succ 0 = 0 := by
    intro i
    have := hW.1 i.succ
    rw [Fin.sum_univ_succ] at this
    simp only [h (i, _)] at this
    simpa using this
  have hcol : ∀ j : Fin 4, W 0 j = 0 := by
    intro j
    refine Fin.cases ?_ (fun j' => ?_) j
    · have h2 := hW.2 0
      rw [Fin.sum_univ_succ] at h2
      simp only [hrow, Finset.sum_const_zero, add_zero] at h2
      exact h2
    · have h2 := hW.2 j'.succ
      rw [Fin.sum_univ_succ] at h2
      simp only [fun i => h (i, j'), Finset.sum_const_zero, add_zero] at h2
      exact h2
  ext i j
  refine Fin.cases (hcol j) (fun i' => ?_) i
  refine Fin.cases (hrow i') (fun j' => h (i', j')) j

open scoped Classical in
/-- `𝒞(u) = ∑_(S ⊆ 𝖴) (-1)^|S| C_S(u)` for `u ∈ 𝔽_p^4`. -/
lemma colourSum_eq_incl_excl (u : Fin 4 → ZMod p) :
    colourSum p u = ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, (-1) ^ S.card * eval u (colourPoly p S) := by
  rw [colourSum_eq_sum]
  simp_rw [colourPoly, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hW : ∑ i, W i = 0
  · simp only [hW, true_and, if_true, map_mul, eval_C, map_prod, map_pow, eval_linForm]
    by_cases hV : ∀ i, InV p (W i)
    · set x : Fin 3 × Fin 3 → ZMod p := fun e => (∑ i, u i • W i) e.1.succ e.2.succ with hx
      have hcond : (∑ i, u i • W i = 0) ↔ ∀ e, x e = 0 := by
        constructor
        · intro h e; simp only [hx, h]; rfl
        · intro h
          refine InV_eq_zero_of_U ?_ h
          refine ⟨fun r => ?_, fun c => ?_⟩
          · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]; simp [← Finset.mul_sum, (hV _).1 r]
          · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]; simp [← Finset.mul_sum, (hV _).2 c]
      have hprod : ∏ e : Fin 3 × Fin 3, (1 - x e ^ (p - 1)) =
          ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, (-1) ^ S.card * ∏ e ∈ S, x e ^ (p - 1) := by
        rw [show (∏ e : Fin 3 × Fin 3, (1 - x e ^ (p - 1))) = ∏ e : Fin 3 × Fin 3, (-(x e ^ (p - 1)) + 1) by
          simp [sub_eq_neg_add], Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
      have hind : ∏ e : Fin 3 × Fin 3, (1 - x e ^ (p - 1)) = if ∀ e, x e = 0 then 1 else 0 := by
        simp_rw [one_sub_pow_eq_ite]
        split_ifs with h
        · exact Finset.prod_eq_one fun e _ => if_pos (h e)
        · push Not at h
          obtain ⟨e, he⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)
      have : ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset,
          (-1) ^ S.card * ((∏ i, resWeight p (W i)) * ∏ e ∈ S, x e ^ (p - 1)) =
          (∏ i, resWeight p (W i)) * ∏ e : Fin 3 × Fin 3, (1 - x e ^ (p - 1)) := by
        rw [hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      simp only [uPos] at this ⊢
      rw [this, hind]
      by_cases h : ∀ e, x e = 0
      · rw [if_pos (hcond.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h, mul_zero]
    · push Not at hV
      obtain ⟨i, hi⟩ := hV
      have h0 : ∏ i, resWeight p (W i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (resWeight_eq_zero_of_not_InV hi)
      simp [h0]
  · simp [hW]

lemma totalDegree_linForm (W : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod p)) (e : Fin 4 × Fin 4) :
    (linForm W e).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum_le fun i _ => ?_)
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

lemma totalDegree_colourPoly (S : Finset (Fin 3 × Fin 3)) :
    (colourPoly p S).totalDegree ≤ S.card * (p - 1) := by
  classical
  refine totalDegree_finsetSum_le fun W _ => ?_
  split_ifs
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finset_prod _ _).trans ?_
    calc ∑ e ∈ S, (linForm W (uPos e) ^ (p - 1)).totalDegree ≤ ∑ _e ∈ S, (p - 1) :=
          Finset.sum_le_sum fun e _ => (totalDegree_pow _ _).trans (by
            have := totalDegree_linForm W (uPos e); nlinarith)
      _ = S.card * (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
  · simp

lemma vandermonde_isHomogeneous : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)).IsHomogeneous 6 := by
  have h : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)).IsHomogeneous
      (∑ i : Fin 4, ∑ j ∈ Ioi i, 1) := by
    refine IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ => ?_
    exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  simpa [Fin.sum_univ_four] using h

lemma vandermonde_ne_zero : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ≠ 0 := by
  intro h
  have := (isRegular_vdm_X (S := ZMod p) 4).left
  rw [show vdm (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) (ZMod p))) = vandermonde 4 from rfl, h] at this
  have h1 := @this 1 0 (by simp)
  simp at h1

lemma eval_monomial_four (v : Fin 4 → ZMod p) (m : Fin 4 →₀ ℕ) (r : ZMod p) :
    eval v (monomial m r) = r * (v 0 ^ m 0 * (v 1 ^ m 1 * (v 2 ^ m 2 * v 3 ^ m 3))) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  ring

lemma eval_monomial_pt (a c d : ZMod p) (m : Fin 4 →₀ ℕ) (r : ZMod p) :
    eval ![0, a, c, d] (monomial m r) = r * ((0 : ZMod p) ^ m 0 * (a ^ m 1 * (c ^ m 2 * d ^ m 3))) := by
  rw [eval_monomial_four]; rfl

/-- The sum over the points `(0, a, c, d)` of a polynomial of total degree less than `3b` vanishes. -/
lemma sum_eval_eq_zero_of_totalDegree (P : MvPolynomial (Fin 4) (ZMod p))
    (h : P.totalDegree < 3 * (p - 1)) :
    ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] P = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum]
  have key : ∀ m ∈ P.support, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
      eval ![0, a, c, d] (monomial m (P.coeff m)) = 0 := by
    intro m hm
    have hdeg : m 1 + m 2 + m 3 < 3 * (p - 1) := by
      have := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at this
      omega
    simp_rw [eval_monomial_pt]
    simp_rw [← Finset.mul_sum]
    have hsplit : ∑ a : ZMod p, a ^ m 1 * ∑ c : ZMod p, c ^ m 2 * ∑ d : ZMod p, d ^ m 3 =
        (∑ a : ZMod p, a ^ m 1) * ((∑ c : ZMod p, c ^ m 2) * ∑ d : ZMod p, d ^ m 3) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    rw [hsplit, sum_pow_eq, sum_pow_eq, sum_pow_eq]
    by_cases h1 : 0 < m 1 ∧ p - 1 ∣ m 1
    · by_cases h2 : 0 < m 2 ∧ p - 1 ∣ m 2
      · by_cases h3 : 0 < m 3 ∧ p - 1 ∣ m 3
        · exfalso
          have := Nat.le_of_dvd h1.1 h1.2
          have := Nat.le_of_dvd h2.1 h2.2
          have := Nat.le_of_dvd h3.1 h3.2
          omega
        · rw [if_neg h3]; ring
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  calc ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ m ∈ P.support, eval ![0, a, c, d] (monomial m (P.coeff m))
      = ∑ a : ZMod p, ∑ c : ZMod p, ∑ m ∈ P.support, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : ZMod p, ∑ m ∈ P.support, ∑ c : ZMod p, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ m ∈ P.support, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
          eval ![0, a, c, d] (monomial m (P.coeff m)) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero key

/-- The quotient `Q = -C_𝖴/Δ^p` of (6.1). -/
noncomputable def colourQ (hdiv : ColourDivStatement p) : MvPolynomial (Fin 4) (ZMod p) :=
  -Classical.choose (hdiv univ)

lemma colourPoly_univ_eq (hdiv : ColourDivStatement p) :
    colourPoly p univ = -((vandermonde 4) ^ p * colourQ hdiv) := by
  rw [colourQ, mul_neg, neg_neg]
  exact Classical.choose_spec (hdiv univ)

lemma eval_vdm_pow (v : Fin 4 → ZMod p) (Q : MvPolynomial (Fin 4) (ZMod p)) :
    eval v ((vandermonde 4) ^ p * Q) = eval v (vandermonde 4 * Q) := by
  rw [map_mul, map_mul, map_pow, ZMod.pow_card]

/-- **Lemma 6.4.** `c_p = ∑_(a,c,d ∈ 𝔽_p) Δ(0,a,c,d) Q(0,a,c,d)`, assuming the divisibility of the colour
polynomials. -/
theorem colour_sum (hp7 : 7 ≤ p) (hdiv : ColourDivStatement p) :
    cp p = ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (vandermonde 4 * colourQ hdiv) := by
  classical
  rw [cp]
  simp_rw [colourSum_eq_incl_excl]
  -- move the sum over `S` to the outside
  have hswap : ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset,
      (-1) ^ S.card * eval ![0, a, c, d] (colourPoly p S) =
      ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, (-1) ^ S.card *
        ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (colourPoly p S) := by
    calc _ = ∑ a : ZMod p, ∑ c : ZMod p, ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, ∑ d : ZMod p,
          (-1) ^ S.card * eval ![0, a, c, d] (colourPoly p S) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a : ZMod p, ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, ∑ c : ZMod p, ∑ d : ZMod p,
          (-1) ^ S.card * eval ![0, a, c, d] (colourPoly p S) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ S ∈ (univ : Finset (Fin 3 × Fin 3)).powerset, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
          (-1) ^ S.card * eval ![0, a, c, d] (colourPoly p S) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single univ]
  · rw [colourPoly_univ_eq hdiv]
    simp_rw [map_neg, eval_vdm_pow]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.sum_neg_distrib]
    norm_num
  · intro S hS hne
    obtain ⟨Q, hQ⟩ := hdiv S
    have hcard : S.card ≤ 8 := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩)
      simpa using Nat.lt_succ_iff.mp this
    rw [hQ]
    simp_rw [eval_vdm_pow]
    rw [sum_eval_eq_zero_of_totalDegree, mul_zero]
    by_cases hQ0 : Q = 0
    · rw [hQ0, mul_zero, totalDegree_zero]; have := hp.out.two_le; omega
    · have hdeg := totalDegree_colourPoly (p := p) S
      rw [hQ] at hdeg
      have hvne : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p ≠ 0 := pow_ne_zero _ vandermonde_ne_zero
      rw [totalDegree_mul_of_isDomain hvne hQ0,
        (vandermonde_isHomogeneous.pow p).totalDegree hvne] at hdeg
      refine (totalDegree_mul _ _).trans_lt ?_
      rw [vandermonde_isHomogeneous.totalDegree vandermonde_ne_zero]
      have : S.card * (p - 1) ≤ 8 * (p - 1) := Nat.mul_le_mul_right _ hcard
      omega
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

end AlonTarsiFourP
