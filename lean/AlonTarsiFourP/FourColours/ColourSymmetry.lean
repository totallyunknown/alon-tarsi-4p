/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.SquareZero

/-!
# Symmetries of the colour sum and the normalised form of `c_p` (Section 6.4)

* `colourSum_eq_four`: `𝒞(u)` as a fourfold sum over `V`-free matrices (the condition `W_i ∈ V` can be dropped, since
  `A` vanishes outside `V`).
* Lemma 6.8: `colourSum_perm` (invariance under permutations of the colours), `colourSum_affine` (invariance under
  `u ↦ λ u + μ 𝟏`, `λ ≠ 0`), `colourSum_eq_zero_of_eq` (vanishing when two colours coincide, from Lemma 6.1).
* Equation (6.4): `cp_normalised`, `c_p = -∑ 𝒞(0, 1, x, y)` over `x, y ∉ {0, 1}`, `x ≠ y`.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "Mat" => Matrix (Fin 4) (Fin 4) (ZMod p)

/-- A sum over functions on `Fin (n + 1)` splits off the first value. -/
lemma sum_fun_fin_succ {X R : Type*} [Fintype X] [AddCommMonoid R] {n : ℕ} (g : (Fin (n + 1) → X) → R) :
    ∑ W, g W = ∑ a, ∑ W' : Fin n → X, g (Fin.cons a W') := by
  rw [← (Fin.consEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over functions on `Fin 4` as a fourfold sum. -/
lemma sum_fun_fin_four {X R : Type*} [Fintype X] [AddCommMonoid R] (g : (Fin 4 → X) → R) :
    ∑ W, g W = ∑ a, ∑ b, ∑ c, ∑ d, g ![a, b, c, d] := by
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- `𝒞(u)` without the condition `W_i ∈ V`. -/
lemma colourSum_eq_sum (u : Fin 4 → ZMod p) :
    colourSum p u = ∑ W : Fin 4 → Mat,
      if ∑ i, W i = 0 ∧ ∑ i, u i • W i = 0 then ∏ i, resWeight p (W i) else 0 := by
  unfold colourSum
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hV : ∀ i, InV p (W i)
  · simp only [hV, implies_true, true_and]
  · push Not at hV
    obtain ⟨i, hi⟩ := hV
    have h0 : ∏ i, resWeight p (W i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (resWeight_eq_zero_of_not_InV hi)
    simp only [h0, ite_self]

/-- `𝒞(u)` as a fourfold sum. -/
lemma colourSum_eq_four (u : Fin 4 → ZMod p) :
    colourSum p u = ∑ a : Mat, ∑ b : Mat, ∑ c : Mat, ∑ d : Mat,
      if a + b + c + d = 0 ∧ u 0 • a + u 1 • b + u 2 • c + u 3 • d = 0 then
        resWeight p a * resWeight p b * resWeight p c * resWeight p d else 0 := by
  rw [colourSum_eq_sum, sum_fun_fin_four]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
  rfl

/-- Lemma 6.8(b), permutations: `𝒞` is invariant under permutations of the coordinates. -/
theorem colourSum_perm (u : Fin 4 → ZMod p) (σ : Equiv.Perm (Fin 4)) :
    colourSum p (u ∘ σ) = colourSum p u := by
  rw [colourSum_eq_sum, colourSum_eq_sum]
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl Mat)).sum_comp]
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply, id]
  have h1 : ∑ i, W (σ i) = ∑ i, W i := Equiv.sum_comp σ W
  have h2 : ∑ i, u (σ i) • W (σ i) = ∑ i, u i • W i := Equiv.sum_comp σ (fun i => u i • W i)
  have h3 : ∏ i, resWeight p (W (σ i)) = ∏ i, resWeight p (W i) :=
    Equiv.prod_comp σ (fun i => resWeight p (W i))
  simp only [Function.comp_apply, h1, h2, h3]

/-- Lemma 6.8(b), affine maps: `𝒞(λ u + μ 𝟏) = 𝒞(u)` for `λ ≠ 0`. -/
theorem colourSum_affine (u : Fin 4 → ZMod p) {l : ZMod p} (hl : l ≠ 0) (m : ZMod p) :
    colourSum p (fun i => l * u i + m) = colourSum p u := by
  rw [colourSum_eq_sum, colourSum_eq_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  have key : ∑ i, (l * u i + m) • W i = l • ∑ i, u i • W i + m • ∑ i, W i := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  by_cases h0 : ∑ i, W i = 0
  · rw [key, h0, smul_zero, add_zero]
    simp only [h0, true_and, smul_eq_zero, hl, false_or]
  · simp only [h0, false_and, ite_false]

/-- The convolution of `A` with itself, summed against any function of the sum, vanishes (Lemma 6.1). -/
lemma sum_pair_eq_zero (hsq : SquareZero p) (g : Mat → ZMod p) :
    ∑ c : Mat, ∑ d : Mat, g (c + d) * (resWeight p c * resWeight p d) = 0 := by
  have : ∀ c : Mat, ∑ d : Mat, g (c + d) * (resWeight p c * resWeight p d) =
      ∑ S : Mat, g S * (resWeight p c * resWeight p (S - c)) := by
    intro c
    rw [← (Equiv.subRight c).sum_comp]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Equiv.subRight_apply, add_sub_cancel]
  rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [← Finset.mul_sum]
  have h := hsq.sum_eq_zero S
  rw [mul_eq_zero]
  right
  exact h

/-- Lemma 6.8(a) for the colours `2` and `3`. -/
lemma colourSum_eq_zero_of_eq_23 (hsq : SquareZero p) (u : Fin 4 → ZMod p) (h : u 2 = u 3) :
    colourSum p u = 0 := by
  rw [colourSum_eq_four]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have := sum_pair_eq_zero hsq (fun S => if a + b + S = 0 ∧ u 0 • a + u 1 • b + u 3 • S = 0 then
    resWeight p a * resWeight p b else 0)
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have e1 : a + b + c + d = a + b + (c + d) := by abel
  have e2 : u 0 • a + u 1 • b + u 3 • c + u 3 • d = u 0 • a + u 1 • b + u 3 • (c + d) := by
    rw [smul_add]; abel
  rw [h, e1, e2]
  split_ifs <;> ring

/-- For distinct `i, j` there is a permutation sending `2` to `i` and `3` to `j`. -/
lemma exists_perm_23 : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by
  decide

/-- Lemma 6.8(a): `𝒞(u) = 0` if two coordinates of `u` are equal. -/
theorem colourSum_eq_zero_of_eq (hsq : SquareZero p) (u : Fin 4 → ZMod p) {i j : Fin 4} (hij : i ≠ j)
    (h : u i = u j) : colourSum p u = 0 := by
  obtain ⟨σ, h2, h3⟩ := exists_perm_23 i j hij
  rw [← colourSum_perm u σ]
  exact colourSum_eq_zero_of_eq_23 hsq _ (by simp [h2, h3, h])

/-- The sum of `𝒞(0, 1, x, y)` over `x, y ∈ 𝔽_p ∖ {0, 1}` with `x ≠ y`. -/
noncomputable def normPairSum (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ x : ZMod p, ∑ y : ZMod p,
    if x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y then colourSum p ![0, 1, x, y] else 0

/-- Equation (6.4): `c_p = -∑ 𝒞(0, 1, x, y)`, the sum over `x, y ∈ 𝔽_p ∖ {0, 1}` with `x ≠ y`. -/
theorem cp_normalised (hsq : SquareZero p) : cp p = -normPairSum p := by
  unfold normPairSum
  -- the terms with `x = 0` vanish; for `x ≠ 0` scale by `x⁻¹`
  have hscale : ∀ x : ZMod p, x ≠ 0 → ∀ y z : ZMod p,
      colourSum p ![0, x, y, z] = colourSum p ![0, 1, x⁻¹ * y, x⁻¹ * z] := by
    intro x hx y z
    rw [← colourSum_affine ![0, 1, x⁻¹ * y, x⁻¹ * z] hx 0]
    congr 1
    ext i
    fin_cases i <;> simp [hx]
  have hinner : ∀ x : ZMod p, x ≠ 0 →
      ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, x, y, z] =
        ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 1, y, z] := by
    intro x hx
    simp_rw [hscale x hx]
    let e := Equiv.mulLeft₀ x⁻¹ (inv_ne_zero hx)
    calc ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 1, x⁻¹ * y, x⁻¹ * z]
        = ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 1, x⁻¹ * y, z] :=
          Finset.sum_congr rfl fun y _ => Equiv.sum_comp e (fun z => colourSum p ![0, 1, x⁻¹ * y, z])
      _ = ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 1, y, z] :=
          Equiv.sum_comp e (fun y => ∑ z : ZMod p, colourSum p ![0, 1, y, z])
  have hzero : ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 0, y, z] = 0 :=
    Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
      colourSum_eq_zero_of_eq hsq _ (i := 0) (j := 1) (by decide) (by simp)
  have hcp : cp p = ∑ x : ZMod p, if x = 0 then 0 else
      ∑ y : ZMod p, ∑ z : ZMod p, colourSum p ![0, 1, y, z] := by
    unfold cp
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [hx, hzero]
    · exact hinner x hx
  rw [hcp, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  have hcard : (Finset.univ.filter fun x : ZMod p => ¬ x = 0).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hcard, nsmul_eq_mul]
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [Nat.cast_sub this, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hp1, neg_one_mul, neg_inj]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hc
  · rfl
  · push Not at hc
    by_cases h0 : x = 0
    · exact colourSum_eq_zero_of_eq hsq _ (i := 0) (j := 2) (by decide) (by simp [h0])
    by_cases h1 : x = 1
    · exact colourSum_eq_zero_of_eq hsq _ (i := 1) (j := 2) (by decide) (by simp [h1])
    by_cases h2 : y = 0
    · exact colourSum_eq_zero_of_eq hsq _ (i := 0) (j := 3) (by decide) (by simp [h2])
    by_cases h3 : y = 1
    · exact colourSum_eq_zero_of_eq hsq _ (i := 1) (j := 3) (by decide) (by simp [h3])
    exact colourSum_eq_zero_of_eq hsq _ (i := 2) (j := 3) (by decide) (by simp [hc h0 h1 h2 h3])

end AlonTarsiFourP
