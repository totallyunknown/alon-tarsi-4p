/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.WeightedCoefficients.Transport
import AlonTarsiFourP.Basic.Statements
import AlonTarsiTwoP.CountingLemmas

/-!
# The constant table (Lemma 2.6)

**Lemma 2.6** (`pow_succ_dvd_G_constTable`, `constantTable`): for even `d ≥ 2` and a prime `p > d + 1`,
`p^(q+1)` divides `G_dp(dJ_p)`, `q = binom(d+1, 2)`.

## Proof

* Column operation (`coeff_aeval_colVal`): the substitution `Y_(·a) ↦ Y_(·a) + Y_(·b)` fixes `det(Y)`, and the
  coefficient of `Y^M` in `F(Y_(·a) + Y_(·b))` is `∑_u ∏_i binom(M_ia + u_i, u_i) [Y^(M_u)] F`, where `M_u` is `M`
  with `u` added to column `a` and subtracted from column `b` (`u_i ≤ M_ib`). The paper uses `Y_(·a) + t Y_(·b)` and the
  coefficient of `t^p`; without `t` the terms with `|u| ≠ p` vanish because `M_u` is then not regular.
* For the table `L` with column `a` equal to `d - 1`, column `b` equal to `d + 1` and all other entries `d`, the
  coefficient of `Y^L` in `det(Y)^s` is zero (column `a` does not sum to `s`), so after multiplying by `L!`:
  `0 = ∑_u ∏_i binom(d+1, u_i) G_s(L_u)` (`sum_weight_G_moveCol`).
* All `G_s(L_u)` are divisible by `p^q` (Corollary 2.3). The cyclic shift of the rows acts on `u`; it permutes the rows
  of `L_u` (all rows of `L` are equal), which does not change `G_s` since `s` is even. By the orbit lemma
  (`AlonTarsiTwoP.orbit_sums_pGroup`) the sum is congruent modulo `p` to the sum over the constant vectors `u = c`;
  only `c = 1` gives a regular table, `L_1 = dJ_p`, with weight `(d+1)^p`. Hence `p ∣ (d+1)^p G_s(dJ_p)/p^q`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants
open scoped Nat

/-! ## The column operation -/

section ColumnOperation

variable {n : ℕ}

/-- The values of the column operation `Y_(·a) ↦ Y_(·a) + Y_(·b)`. -/
noncomputable def colVal (a b : Fin n) (w : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) ℤ :=
  if w.2 = a then X w + X (w.1, b) else X w

/-- The column operation fixes the determinant. -/
lemma aeval_colVal_detX {a b : Fin n} (hab : a ≠ b) : aeval (colVal a b) (detX n) = detX n := by
  rw [detX, AlgHom.map_det]
  have : (aeval (colVal a b)).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) =
      Matrix.updateCol (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) a
        (fun k => Matrix.mvPolynomialX (Fin n) (Fin n) ℤ k a +
          (1 : MvPolynomial (Fin n × Fin n) ℤ) • Matrix.mvPolynomialX (Fin n) (Fin n) ℤ k b) := by
    refine Matrix.ext fun i j => ?_
    by_cases hj : j = a
    · subst hj; simp [colVal, Matrix.updateCol_apply, Matrix.mvPolynomialX]
    · simp [colVal, Matrix.updateCol_apply, Matrix.mvPolynomialX, hj]
  rw [this, Matrix.det_updateCol_add_smul_self _ hab]

/-- The table `M` with `u` added to column `a` and subtracted from column `b`. -/
def moveCol (a b : Fin n) (M : Matrix (Fin n) (Fin n) ℕ) (u : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if j = a then M i j + u i else if j = b then M i j - u i else M i j

/-- The choices for the exponent kept at a cell in the expansion of `colVal w ^ k`. -/
def colChoices (a : Fin n) (w : Fin n × Fin n) (k : ℕ) : Finset ℕ := if w.2 = a then range (k + 1) else {k}

/-- The binomial expansion of a power of `colVal`. -/
lemma colVal_pow (a b : Fin n) (hab : a ≠ b) (w : Fin n × Fin n) (k : ℕ) :
    colVal a b w ^ k = ∑ t ∈ colChoices a w k,
      monomial (Finsupp.single w t + Finsupp.single (w.1, b) (k - t)) (k.choose t : ℤ) := by
  by_cases hw : w.2 = a
  · rw [colVal, if_pos hw, colChoices, if_pos hw, add_pow]
    refine sum_congr rfl fun t _ => ?_
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← C_eq_coe_nat, C_apply,
      monomial_mul_monomial]
    simp
  · rw [colVal, if_neg hw, colChoices, if_neg hw, sum_singleton, Nat.sub_self, Finsupp.single_zero, add_zero,
      Nat.choose_self, Nat.cast_one, X_pow_eq_monomial]

/-- The exponent of a term of the expansion. -/
noncomputable def colExp (b : Fin n) (E : Fin n × Fin n →₀ ℕ) (t : Fin n × Fin n → ℕ) : Fin n × Fin n →₀ ℕ :=
  ∑ w, (Finsupp.single w (t w) + Finsupp.single (w.1, b) (E w - t w))

lemma colExp_apply {a b : Fin n} (E : Fin n × Fin n →₀ ℕ) (t : Fin n × Fin n → ℕ)
    (ht : t ∈ Fintype.piFinset fun w => colChoices a w (E w)) (i j : Fin n) :
    colExp b E t (i, j) = t (i, j) + if j = b then E (i, a) - t (i, a) else 0 := by
  classical
  have ht' : ∀ w : Fin n × Fin n, w.2 ≠ a → t w = E w := fun w hw => by
    have := Fintype.mem_piFinset.1 ht w
    rw [colChoices, if_neg hw, mem_singleton] at this
    exact this
  simp only [colExp, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, sum_add_distrib]
  congr 1
  · rw [sum_eq_single (i, j)]
    · simp
    · intro w _ hw; rw [if_neg hw]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    rw [sum_eq_single i]
    · by_cases hj : j = b
      · subst hj
        simp only [and_true, if_true]
        rw [sum_eq_single a]
        · intro j' _ hj'
          rw [ht' (i, j') hj', Nat.sub_self]
        · simp
      · simp [Ne.symm hj, hj]
    · intro i' _ hi'; simp [hi']
    · simp

lemma coeff_prod_colVal_pow {a b : Fin n} (hab : a ≠ b) (E N : Fin n × Fin n →₀ ℕ) :
    (∏ w, colVal a b w ^ E w).coeff N = ∑ t ∈ Fintype.piFinset (fun w => colChoices a w (E w)),
      if colExp b E t = N then ∏ w, ((E w).choose (t w) : ℤ) else 0 := by
  classical
  simp_rw [colVal_pow a b hab]
  rw [prod_univ_sum, coeff_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← monomial_sum_prod, coeff_monomial]
  rfl

lemma coeff_prod_colVal_pow_expOf {a b : Fin n} (hab : a ≠ b) (E : Fin n × Fin n →₀ ℕ)
    (M : Matrix (Fin n) (Fin n) ℕ) :
    (∏ w, colVal a b w ^ E w).coeff (expOf M) =
      ∑ u ∈ Fintype.piFinset (fun i => range (M i b + 1)),
        if E = expOf (moveCol a b M u) then ∏ i, ((M i a + u i).choose (u i) : ℤ) else 0 := by
  classical
  rw [coeff_prod_colVal_pow hab]
  have hba : b ≠ a := Ne.symm hab
  -- a term of the left side with `colExp b E t = M` determines `u`
  have key : ∀ t ∈ Fintype.piFinset (fun w => colChoices a w (E w)), colExp b E t = expOf M →
      (fun i => E (i, a) - M i a) ∈ Fintype.piFinset (fun i => range (M i b + 1)) ∧
      E = expOf (moveCol a b M fun i => E (i, a) - M i a) ∧ ∀ w, t w = if w.2 = a then M w.1 w.2 else E w := by
    intro t ht h
    have hv : ∀ i j, M i j = t (i, j) + if j = b then E (i, a) - t (i, a) else 0 := fun i j => by
      rw [← colExp_apply E t ht i j, h, expOf_apply]
    have hta : ∀ i, t (i, a) = M i a := fun i => by have := hv i a; rw [if_neg hab] at this; omega
    have htle : ∀ i, t (i, a) ≤ E (i, a) := fun i => by
      have := Fintype.mem_piFinset.1 ht (i, a)
      rw [colChoices, if_pos rfl, mem_range] at this; omega
    have hoff : ∀ w : Fin n × Fin n, w.2 ≠ a → t w = E w := fun w hw => by
      have := Fintype.mem_piFinset.1 ht w
      rw [colChoices, if_neg hw, mem_singleton] at this; exact this
    refine ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_, fun w => ?_⟩
    · have := hv i b
      rw [if_pos rfl, hoff (i, b) hba, hta] at this
      rw [mem_range]; omega
    · ext ⟨i, j⟩
      rw [expOf_apply]
      simp only [moveCol]
      by_cases hja : j = a
      · subst hja; rw [if_pos rfl]; have := htle i; rw [hta] at this; omega
      · rw [if_neg hja]
        by_cases hjb : j = b
        · subst hjb
          rw [if_pos rfl]
          have := hv i j
          rw [if_pos rfl, hoff (i, j) hja, hta] at this; omega
        · rw [if_neg hjb]
          have := hv i j
          rw [if_neg hjb, hoff (i, j) hja] at this; omega
    · obtain ⟨i, j⟩ := w
      by_cases hja : j = a
      · subst hja; rw [if_pos rfl, hta]
      · rw [if_neg hja, hoff (i, j) hja]
  by_cases hc : ∃ u ∈ Fintype.piFinset (fun i => range (M i b + 1)), E = expOf (moveCol a b M u)
  · obtain ⟨u0, hu0, hE⟩ := hc
    have hEv : ∀ i j, E (i, j) = moveCol a b M u0 i j := fun i j => by rw [hE]; rfl
    have hu0b : ∀ i, u0 i ≤ M i b := fun i => by
      have := Fintype.mem_piFinset.1 hu0 i; rw [mem_range] at this; omega
    set t0 : Fin n × Fin n → ℕ := fun w => if w.2 = a then M w.1 w.2 else E w with ht0def
    have ht0 : t0 ∈ Fintype.piFinset (fun w => colChoices a w (E w)) := by
      refine Fintype.mem_piFinset.2 fun w => ?_
      obtain ⟨i, j⟩ := w
      by_cases hja : j = a
      · rw [hja]
        simp only [t0, colChoices, ↓reduceIte, mem_range]
        rw [hEv]; simp only [moveCol, ↓reduceIte]; omega
      · simp [t0, colChoices, hja]
    have hcol0 : colExp b E t0 = expOf M := by
      ext ⟨i, j⟩
      rw [colExp_apply E t0 ht0, expOf_apply]
      simp only [t0, if_pos rfl]
      by_cases hja : j = a
      · subst hja; rw [if_pos rfl, if_neg hab]; rfl
      · rw [if_neg hja]
        by_cases hjb : j = b
        · subst hjb
          rw [if_pos rfl, hEv, hEv]
          simp only [moveCol, ↓reduceIte, if_neg hja]
          have := hu0b i
          omega
        · rw [if_neg hjb, hEv]
          simp only [moveCol, if_neg hja, if_neg hjb, add_zero]
    rw [sum_eq_single t0, sum_eq_single u0]
    · rw [if_pos hcol0, if_pos hE, Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_eq_single a]
      · simp only [t0, if_pos rfl]
        rw [hEv]; simp only [moveCol, ↓reduceIte]
        exact Nat.cast_inj.2 (Nat.choose_symm_add)
      · intro j _ hja
        simp only [t0, if_neg hja, Nat.choose_self, Nat.cast_one]
      · simp
    · intro u hu hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have h1 := hEv i a
      rw [h] at h1
      simp only [expOf_apply, moveCol, ↓reduceIte] at h1
      omega
    · intro h; exact absurd hu0 h
    · intro t ht hne
      rw [if_neg]
      intro h
      apply hne
      funext w
      rw [(key t ht h).2.2 w]
    · intro h; exact absurd ht0 h
  · rw [sum_eq_zero, sum_eq_zero]
    · intro u hu
      rw [if_neg]
      intro h; exact hc ⟨u, hu, h⟩
    · intro t ht
      rw [if_neg]
      intro h
      obtain ⟨h1, h2, -⟩ := key t ht h
      exact hc ⟨_, h1, h2⟩

/-- **Column operation.** The coefficient of `Y^M` in `F(Y_(·a) + Y_(·b))` is
`∑_u ∏_i binom(M_ia + u_i, u_i) [Y^(M_u)] F`, the sum over the `u` with `u_i ≤ M_ib`, where `M_u` is `M` with `u` added
to column `a` and subtracted from column `b`. -/
theorem coeff_aeval_colVal {a b : Fin n} (hab : a ≠ b) (F : MvPolynomial (Fin n × Fin n) ℤ)
    (M : Matrix (Fin n) (Fin n) ℕ) :
    (aeval (colVal a b) F).coeff (expOf M) = ∑ u ∈ Fintype.piFinset (fun i => range (M i b + 1)),
      (∏ i, ((M i a + u i).choose (u i) : ℤ)) * F.coeff (expOf (moveCol a b M u)) := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ E, (aeval (colVal a b) (monomial E (F.coeff E))).coeff (expOf M) =
      F.coeff E * (∏ w, colVal a b w ^ E w).coeff (expOf M) := fun E => by
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), coeff_C_mul]
  simp only [hterm, coeff_prod_colVal_pow_expOf hab, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have : ∀ E, F.coeff E * (if E = expOf (moveCol a b M u) then ∏ i, ((M i a + u i).choose (u i) : ℤ) else 0) =
      (∏ i, ((M i a + u i).choose (u i) : ℤ)) * (if E = expOf (moveCol a b M u) then F.coeff E else 0) := by
    intro E; split_ifs <;> ring
  simp only [this, ← mul_sum]
  congr 1
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

end ColumnOperation

/-! ## Lemma 2.6 -/

section ConstantTable

variable {p : ℕ}

lemma prod_split_two {n : ℕ} (f : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    ∏ j, f j = f a * (f b * ∏ j ∈ (univ \ {a}) \ {b}, f j) := by
  classical
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ a),
    prod_eq_mul_prod_sdiff_singleton_of_mem (by simp [Ne.symm hab] : b ∈ univ \ {a})]

lemma factorial_identity (d u : ℕ) (hd : 1 ≤ d) (hu : u ≤ d + 1) :
    (d - 1)! * (d + 1)! * (d - 1 + u).choose u = (d + 1).choose u * ((d - 1 + u)! * (d + 1 - u)!) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos u)
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (d - 1) u
  have h2 := Nat.choose_mul_factorial_mul_factorial hu
  calc (d - 1)! * (d + 1)! * (d - 1 + u).choose u * u ! = (d + 1)! * ((d - 1 + u).choose u * (d - 1)! * u !) := by
        ring
    _ = (d + 1)! * (d - 1 + u)! := by rw [h1]
    _ = ((d + 1).choose u * u ! * (d + 1 - u)!) * (d - 1 + u)! := by rw [h2]
    _ = (d + 1).choose u * ((d - 1 + u)! * (d + 1 - u)!) * u ! := by ring

lemma even_sgn_pow {n : ℕ} (π : Equiv.Perm (Fin n)) {s : ℕ} (hs : Even s) : sgn π ^ s = 1 := by
  obtain ⟨k, rfl⟩ := hs
  rw [← two_mul, pow_mul]
  have : sgn π ^ 2 = 1 := by
    rw [sq, sgn, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [this, one_pow]

variable [hp : Fact p.Prime]

/-- **Lemma 2.6.** Let `d ≥ 2` be even, `p > d + 1` a prime and `q = binom(d+1, 2)`. Then `p^(q+1)` divides
`G_dp(dJ_p)`. -/
theorem pow_succ_dvd_G_constTable {d : ℕ} (hd2 : 2 ≤ d) (hde : Even d) (hdp : d + 1 < p) :
    (p : ℤ) ^ ((d + 1).choose 2 + 1) ∣ G (d * p) (constTable p d) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  set s := d * p with hs
  set q := (d + 1).choose 2 with hq
  set a : Fin p := ⟨0, by omega⟩ with ha
  set b : Fin p := ⟨1, by omega⟩ with hb
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
  set L : Matrix (Fin p) (Fin p) ℕ := fun _ j => if j = a then d - 1 else if j = b then d + 1 else d with hL
  set U := Fintype.piFinset (fun i => range (L i b + 1)) with hU
  have hLb : ∀ i, L i b = d + 1 := fun i => by simp [hL, Ne.symm hab]
  have hLa : ∀ i, L i a = d - 1 := fun i => by simp [hL]
  have hLo : ∀ i j, j ≠ a → j ≠ b → L i j = d := fun i j hja hjb => by simp [hL, hja, hjb]
  have hmove : ∀ u : Fin p → ℕ, ∀ i j, moveCol a b L u i j =
      if j = a then d - 1 + u i else if j = b then d + 1 - u i else d := fun u i j => by
    simp only [moveCol, hL]; split_ifs <;> rfl
  -- Step 1: the column operation
  have hcol : ∑ u ∈ U, (∏ i, ((L i a + u i).choose (u i) : ℤ)) * detCoeff s (moveCol a b L u) = detCoeff s L := by
    have h := coeff_aeval_colVal hab (detX p ^ s) L
    rw [map_pow, aeval_colVal_detX hab] at h
    exact h.symm
  have hL0 : detCoeff s L = 0 := by
    by_contra hne
    have hc := coeff_detX_pow_colSum hne a
    simp only [expOf_apply, hLa, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hc
    have : p * (d - 1) + p = d * p := by
      rw [mul_comm d p, ← Nat.mul_succ]; congr 1; omega
    rw [hs] at hc
    have hp0 := hp.out.pos
    omega
  -- Step 2: multiply by `L!`
  have hrowN : ∀ u ∈ U, tableFactorial L * ∏ i, (L i a + u i).choose (u i) =
      (∏ i, (d + 1).choose (u i)) * tableFactorial (moveCol a b L u) := by
    intro u hu
    have hu' : ∀ i, u i ≤ d + 1 := fun i => by
      have := Fintype.mem_piFinset.1 hu i; rw [mem_range, hLb i] at this; omega
    simp only [tableFactorial]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_split_two (fun j => (L i j)!) hab, prod_split_two (fun j => (moveCol a b L u i j)!) hab]
    have hrest : ∏ j ∈ (univ \ {a}) \ {b}, (L i j)! = ∏ j ∈ (univ \ {a}) \ {b}, (moveCol a b L u i j)! :=
      prod_congr rfl fun j hj => by
        have hja : j ≠ a := by simp at hj; exact hj.1
        have hjb : j ≠ b := by simp at hj; exact hj.2
        rw [hmove, if_neg hja, if_neg hjb, hLo i j hja hjb]
    rw [hrest, hLa i, hLb i, hmove, hmove, if_pos rfl, if_neg (Ne.symm hab), if_pos rfl]
    have hfi := factorial_identity d (u i) (by omega) (hu' i)
    set R := ∏ j ∈ (univ \ {a}) \ {b}, (moveCol a b L u i j)!
    calc (d - 1)! * ((d + 1)! * R) * (d - 1 + u i).choose (u i)
        = ((d - 1)! * (d + 1)! * (d - 1 + u i).choose (u i)) * R := by ring
      _ = ((d + 1).choose (u i) * ((d - 1 + u i)! * (d + 1 - u i)!)) * R := by rw [hfi]
      _ = (d + 1).choose (u i) * ((d - 1 + u i)! * ((d + 1 - u i)! * R)) := by ring
  have hrow : ∀ u ∈ U, (tableFactorial L : ℤ) * ∏ i, ((L i a + u i).choose (u i) : ℤ) =
      (∏ i, ((d + 1).choose (u i) : ℤ)) * tableFactorial (moveCol a b L u) := fun u hu => by
    exact_mod_cast hrowN u hu
  have hsumG : ∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * G s (moveCol a b L u) = 0 := by
    have : ∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * G s (moveCol a b L u) =
        (tableFactorial L : ℤ) * ∑ u ∈ U, (∏ i, ((L i a + u i).choose (u i) : ℤ)) * detCoeff s (moveCol a b L u) := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [G]
      linear_combination (-(detCoeff s (moveCol a b L u))) * hrow u hu
    rw [this, hcol, hL0, mul_zero]
  -- Step 3: divide by `p^q`
  have hdvd : ∀ u, (p : ℤ) ^ q ∣ G s (moveCol a b L u) := fun u => pow_q_dvd_G (by omega) (by omega) _
  set hv : (Fin p → ℕ) → ℤ := fun u => G s (moveCol a b L u) / (p : ℤ) ^ q with hhv
  have hGv : ∀ u, G s (moveCol a b L u) = (p : ℤ) ^ q * hv u := fun u => (Int.mul_ediv_cancel' (hdvd u)).symm
  have hsumh : ∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * hv u = 0 := by
    have hpq : (p : ℤ) ^ q ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have h1 : (p : ℤ) ^ q * ∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * hv u =
        ∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * G s (moveCol a b L u) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [hGv]; ring
    rw [hsumG] at h1
    exact (mul_eq_zero.1 h1).resolve_left hpq
  -- Step 4: the cyclic shift of the rows
  have hUshift : ∀ u ∈ U, ∀ g : Fin p, (fun i => u (i + g)) ∈ U := fun u hu g => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have := Fintype.mem_piFinset.1 hu (i + g)
    rwa [hLb (i + g)] at this
  let act : AddAction (Fin p) U :=
    { vadd := fun g u => ⟨fun i => u.1 (i + g), hUshift u.1 u.2 g⟩
      zero_vadd := fun u => Subtype.ext (funext fun i => congrArg u.1 (add_zero i))
      add_vadd := fun g h u => Subtype.ext (funext fun i => congrArg u.1 (by abel)) }
  have hmove_shift : ∀ (u : Fin p → ℕ) (g : Fin p),
      moveCol a b L (fun i => u (i + g)) = (moveCol a b L u).submatrix (Equiv.addRight g) id := by
    intro u g; ext i j; simp only [Matrix.submatrix_apply, Equiv.coe_addRight, id, hmove]
  have hv_shift : ∀ (u : Fin p → ℕ) (g : Fin p), hv (fun i => u (i + g)) = hv u := by
    intro u g
    simp only [hhv]
    rw [hmove_shift, G_permRows, even_sgn_pow _ (by rw [hs]; exact hde.mul_right p), one_mul]
  let f : U → ZMod p := fun u => (((∏ i, ((d + 1).choose (u.1 i) : ℤ)) * hv u.1 : ℤ) : ZMod p)
  have hf : ∀ (g : Fin p) (x : U), f (g +ᵥ x) = f x := by
    intro g x
    simp only [f]
    change ((((∏ i, ((d + 1).choose (x.1 (i + g)) : ℤ)) * hv (fun i => x.1 (i + g)) : ℤ) : ZMod p)) = _
    have hprod : ∏ i, ((d + 1).choose (x.1 (i + g)) : ℤ) = ∏ i, ((d + 1).choose (x.1 i) : ℤ) :=
      Fintype.prod_equiv (Equiv.addRight g) _ _ (fun i => rfl)
    rw [hv_shift, hprod]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := 1) (by simp)
  have hsum0 : ∑ x : U, f x = 0 := by
    have h1 : ∑ x : U, f x = ((∑ u ∈ U, (∏ i, ((d + 1).choose (u i) : ℤ)) * hv u : ℤ) : ZMod p) := by
      rw [Int.cast_sum]
      exact Finset.sum_coe_sort U (fun u => (((∏ i, ((d + 1).choose (u i) : ℤ)) * hv u : ℤ) : ZMod p))
    rw [h1, hsumh, Int.cast_zero]
  rw [hsum0, zero_sub, ZMod.natCast_self, zero_mul, neg_eq_zero] at hy
  -- the fixed points
  set one : U := ⟨fun _ => 1, Fintype.mem_piFinset.2 fun i => by rw [hLb i]; simp⟩ with hone
  have hone_fixed : ∀ g : Fin p, g +ᵥ one = one := fun g => rfl
  have hfix : ∀ x : U, (∀ g : Fin p, g +ᵥ x = x) → x ≠ one → f x = 0 := by
    intro x hx hne
    have hconst : ∀ i, x.1 i = x.1 0 := fun i => by
      have := congrArg (fun y : U => y.1 0) (hx i)
      change x.1 (0 + i) = x.1 0 at this
      rwa [zero_add] at this
    have hc : x.1 0 ≠ 1 := by
      intro h; apply hne; ext i; rw [hconst i, h]
    have hdet : detCoeff s (moveCol a b L x.1) = 0 := by
      by_contra hne'
      have := coeff_detX_pow_colSum hne' a
      simp only [expOf_apply, hmove, ↓reduceIte, hconst] at this
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hs] at this
      have : d - 1 + x.1 0 = d := by
        have h' : p * (d - 1 + x.1 0) = p * d := by rw [this]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos h'
      omega
    simp only [f, hhv, G, hdet, mul_zero, Int.zero_ediv, Int.cast_zero]
  have hfixsum : ∑ x ∈ univ.filter (fun x : U => ∀ g : Fin p, g +ᵥ x = x), f x = f one := by
    rw [sum_eq_single one]
    · intro x hx hne; exact hfix x (mem_filter.1 hx).2 hne
    · intro h; exact absurd (mem_filter.2 ⟨mem_univ _, hone_fixed⟩) h
  rw [hfixsum] at hy
  have hmove_one : moveCol a b L (fun _ => 1) = constTable p d := by
    ext i j; rw [hmove]; simp only [constTable]; split_ifs <;> omega
  have hfone : f one = ((d + 1 : ℕ) : ZMod p) ^ p * (hv (fun _ => 1) : ZMod p) := by
    simp only [f, hone]
    push_cast
    rw [prod_const, card_univ, Fintype.card_fin, Nat.choose_one_right]
    push_cast; ring
  rw [hfone] at hy
  have hd1 : ((d + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hv0 : (hv (fun _ => 1) : ZMod p) = 0 := by
    rcases mul_eq_zero.1 hy with h | h
    · exact absurd (pow_eq_zero_iff hp.out.ne_zero |>.1 h) hd1
    · exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hv0
  have := hGv (fun _ => 1)
  rw [hmove_one] at this
  rw [this, pow_succ]
  exact mul_dvd_mul_left _ hv0

end ConstantTable

/-- **Lemma 2.6** in the form of `ConstantTableStatement`. -/
theorem constantTable : ConstantTableStatement := by
  intro p d hp hde hd2 hdp
  have : Fact p.Prime := ⟨hp⟩
  exact pow_succ_dvd_G_constTable hd2 hde hdp

end AlonTarsiFourP
