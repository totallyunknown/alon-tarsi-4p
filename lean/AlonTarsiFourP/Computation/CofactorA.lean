/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.ZeroSumCofactors

/-!
# Lemma 7.1 (a)

For an `n × n` matrix `M` of nonnegative integers with all row and column sums `p` and all entries less than `p`,
`p ∣ a_n(M)` and `a_n(M)/p ≡ (-1)^n C_ij(M)/M!` modulo `p` for all `i, j` (`lemma71a`).

Differentiating `det(Y)^p` in `y_ij` and comparing the coefficients of `Y^(M - E_ij)` gives
`M_ij a_n(M) = p ∑_(σ(j) = i) sgn σ [Y^(M - P_σ)] det(Y)^b` (`deriv_identity`); equation (7.1), Wilson's theorem and the
cofactor expansion give the congruence for one `(i, j)` with `M_ij > 0`, and all cofactors agree (`cof_eq`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- `M - P_σ`. -/
def subPerm (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun a b => M a b - if σ b = a then 1 else 0

lemma expOf_subPerm (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) :
    AlonTarsiConstants.expOf (subPerm M σ) = AlonTarsiConstants.expOf M - AlonTarsiConstants.permExp σ := by
  ext ⟨a, b⟩
  simp [subPerm, AlonTarsiConstants.permExp_apply]

lemma permExp_le_iff (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) :
    AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M ↔ ∀ l, 1 ≤ M (σ l) l := by
  constructor
  · intro h l
    have := h (σ l, l)
    simpa [AlonTarsiConstants.permExp_apply] using this
  · intro h ⟨a, b⟩
    simp only [AlonTarsiConstants.permExp_apply, AlonTarsiConstants.expOf_apply]
    split_ifs with hab
    · subst hab; exact h b
    · exact Nat.zero_le _

lemma subPerm_rowSum (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) (hle : ∀ l, 1 ≤ M (σ l) l)
    {s : ℕ} (hrow : ∀ a, ∑ b, M a b = s) (a : Fin n) : ∑ b, subPerm M σ a b = s - 1 := by
  classical
  simp only [subPerm, Matrix.of_apply]
  rw [Finset.sum_tsub_distrib _ (fun b _ => by
    split_ifs with h
    · subst h; exact hle b
    · exact Nat.zero_le _), hrow a]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
  exact ⟨σ.symm a, by ext b; simp [Equiv.eq_symm_apply]⟩

lemma subPerm_colSum (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) (hle : ∀ l, 1 ≤ M (σ l) l)
    {s : ℕ} (hcol : ∀ b, ∑ a, M a b = s) (b : Fin n) : ∑ a, subPerm M σ a b = s - 1 := by
  classical
  simp only [subPerm, Matrix.of_apply]
  rw [Finset.sum_tsub_distrib _ (fun a _ => by
    split_ifs with h
    · subst h; exact hle b
    · exact Nat.zero_le _), hcol b]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
  exact ⟨σ b, by ext a; simp [eq_comm]⟩

lemma tableFactorial_subPerm (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) (hle : ∀ l, 1 ≤ M (σ l) l) :
    tableFactorial (subPerm M σ) * ∏ l, M (σ l) l = tableFactorial M := by
  classical
  have h1 : ∏ l, M (σ l) l = ∏ a, ∏ b, (if σ b = a then M a b else 1) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_ite_eq]
    simp
  rw [h1, tableFactorial, tableFactorial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [subPerm, Matrix.of_apply]
  split_ifs with h
  · subst h
    have := hle b
    obtain ⟨m, hm⟩ : ∃ m, M (σ b) b = m + 1 := ⟨M (σ b) b - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]; ring
  · simp

/-- **The derivative identity.** `M_ij a_n(M) = p ∑_(σ(j) = i, P_σ ≤ M) sgn σ [Y^(M - P_σ)] det(Y)^(p-1)`. -/
theorem deriv_identity (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) (hM : 1 ≤ M i j) :
    aCoeff p M * (M i j : ℤ) = p * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) =>
      σ j = i ∧ AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M),
        AlonTarsiConstants.sgn σ * AlonTarsiConstants.detCoeff (p - 1) (subPerm M σ) := by
  classical
  set v : Fin n × Fin n := (i, j)
  set Dx := AlonTarsiConstants.detX n
  set m := AlonTarsiConstants.expOf M - Finsupp.single v 1
  have hm : m + Finsupp.single v 1 = AlonTarsiConstants.expOf M := by
    ext w
    by_cases hw : w = v
    · subst hw
      simp only [m, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, AlonTarsiConstants.expOf_apply,
        Finsupp.single_eq_same]
      have : 1 ≤ M v.1 v.2 := hM
      omega
    · simp [m, Ne.symm hw]
  have hmv : (m v : ℤ) + 1 = M i j := by
    have : m v = M i j - 1 := by simp [m, v]
    rw [this]; push_cast [hM]; ring
  have hpd : pderiv v (Dx ^ p) = C (p : ℤ) * (Dx ^ (p - 1) * pderiv v Dx) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    simp only [map_natCast]
  have h1 : (pderiv v (Dx ^ p)).coeff m = (C (p : ℤ) * (Dx ^ (p - 1) * pderiv v Dx)).coeff m := by rw [hpd]
  rw [coeff_pderiv, hm, hmv, coeff_C_mul] at h1
  rw [aCoeff, AlonTarsiConstants.detCoeff, h1]
  congr 1
  have hpdx : pderiv v Dx = ∑ σ : Equiv.Perm (Fin n), monomial (AlonTarsiConstants.permExp σ - Finsupp.single v 1)
      (AlonTarsiConstants.sgn σ * (AlonTarsiConstants.permExp σ v : ℤ)) := by
    rw [show Dx = _ from AlonTarsiConstants.detX_eq n, map_sum]
    exact Finset.sum_congr rfl fun σ _ => pderiv_monomial
  rw [hpdx, Finset.mul_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_mul_monomial']
  have hPv : AlonTarsiConstants.permExp σ v = if σ j = i then 1 else 0 := AlonTarsiConstants.permExp_apply σ i j
  by_cases hσ : σ j = i
  · have hPv1 : AlonTarsiConstants.permExp σ v = 1 := by rw [hPv, if_pos hσ]
    have hle : AlonTarsiConstants.permExp σ - Finsupp.single v 1 ≤ m ↔
        AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M := by
      constructor
      · intro h w
        have := h w
        by_cases hw : w = v
        · subst hw; rw [hPv1]; exact hM
        · simpa [m, Finsupp.single_apply, Ne.symm hw] using this
      · intro h w
        have := h w
        by_cases hw : w = v
        · subst hw; simp [m, hPv1]
        · simpa [m, Finsupp.single_apply, Ne.symm hw] using this
    have hsub : m - (AlonTarsiConstants.permExp σ - Finsupp.single v 1) =
        AlonTarsiConstants.expOf M - AlonTarsiConstants.permExp σ := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [m, hPv1]
      · simp [m, Finsupp.single_apply, Ne.symm hw]
    by_cases hP : AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M
    · rw [if_pos (hle.mpr hP), if_pos ⟨hσ, hP⟩, hsub, ← expOf_subPerm, hPv1]
      simp only [AlonTarsiConstants.detCoeff, Nat.cast_one, mul_one, Dx]
      ring
    · rw [if_neg (fun h => hP (hle.mp h)), if_neg (fun h => hP h.2)]
  · rw [hPv, if_neg hσ]
    simp [hσ]

lemma tableFactorial_ne_zero {M : Matrix (Fin n) (Fin n) ℕ} (hlt : ∀ a b, M a b < p) :
    ((tableFactorial M : ℕ) : ZMod p) ≠ 0 := by
  rw [tableFactorial]; push_cast
  exact Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b _ =>
    factorial_ne_zero_of_le (by have := hlt a b; omega)

/-- **Lemma 7.1 (a).** -/
theorem lemma71a (M : Matrix (Fin n) (Fin n) ℕ) (hrow : ∀ a, ∑ b, M a b = p) (hcol : ∀ b, ∑ a, M a b = p)
    (hlt : ∀ a b, M a b < p) (i j : Fin n) :
    (p : ℤ) ∣ aCoeff p M ∧ ((aCoeff p M / p : ℤ) : ZMod p) =
      (-1) ^ n * cof (M.map fun x => (x : ZMod p)) i j * ((tableFactorial M : ℕ) : ZMod p)⁻¹ := by
  classical
  set Mc : Matrix (Fin n) (Fin n) (ZMod p) := M.map fun x => (x : ZMod p)
  -- an entry `M_(i j0) > 0`
  obtain ⟨j0, -, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun b => M i b)
    (by rw [hrow i]; exact hp.out.ne_zero)
  have hM1 : 1 ≤ M i j0 := Nat.one_le_iff_ne_zero.mpr hj0
  have hMc : (M i j0 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by have := hlt i j0; omega)
  have hid := deriv_identity (p := p) M i j0 hM1
  set Q := ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) =>
      σ j0 = i ∧ AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M),
        AlonTarsiConstants.sgn σ * AlonTarsiConstants.detCoeff (p - 1) (subPerm M σ)
  -- `p ∣ a_n(M)`
  have hdvd : (p : ℤ) ∣ aCoeff p M := by
    have h1 : (p : ℤ) ∣ aCoeff p M * M i j0 := ⟨Q, hid⟩
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_or_dvd h1 with h | h
    · exact h
    · exfalso; apply hMc
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Int.natCast_dvd_natCast.mp h)
  refine ⟨hdvd, ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hq, Int.mul_ediv_cancel_left _ hp0]
  have hqQ : q * M i j0 = Q := by
    rw [hq] at hid
    have := hid
    rw [mul_assoc] at this
    exact mul_left_cancel₀ hp0 this
  -- `Q` modulo `p`
  have hfac := tableFactorial_ne_zero (p := p) hlt
  have hQ : (Q : ZMod p) = (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ *
      (M i j0 * cof Mc i j0) := by
    rw [show ((M i j0 : ℕ) : ZMod p) = Mc i j0 from rfl, cof_expand, Finset.mul_sum]
    simp only [Q]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun σ : Equiv.Perm (Fin n) => σ j0 = i)
      (fun σ => AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M), Finset.filter_filter]
    have hzero : ∑ σ ∈ (univ.filter fun σ : Equiv.Perm (Fin n) => σ j0 = i).filter
        (fun σ => ¬ AlonTarsiConstants.permExp σ ≤ AlonTarsiConstants.expOf M),
        (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ZMod p) * ∏ l, Mc (σ l) l) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hn := (Finset.mem_filter.mp hσ).2
      rw [permExp_le_iff] at hn
      push Not at hn
      obtain ⟨l, hl⟩ := hn
      have : M (σ l) l = 0 := by omega
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Mc, this]), mul_zero, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    obtain ⟨-, hσP⟩ := Finset.mem_filter.mp hσ
    have hle := (permExp_le_iff M σ).mp hσP.2
    have h71 := detCoeff_b (p := p) (subPerm M σ) (subPerm_rowSum M σ hle hrow) (subPerm_colSum M σ hle hcol)
    have htf := tableFactorial_subPerm M σ hle
    have hT : ((tableFactorial (subPerm M σ) : ℕ) : ZMod p) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h71
      exact pow_ne_zero n (factorial_ne_zero_of_le (p := p) le_rfl) h71.symm
    have hdc : ((AlonTarsiConstants.detCoeff (p - 1) (subPerm M σ) : ℤ) : ZMod p) =
        (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial (subPerm M σ) : ℕ) : ZMod p)⁻¹ := by
      rw [← h71]; field_simp
    have hinv : ((tableFactorial (subPerm M σ) : ℕ) : ZMod p)⁻¹ =
        (∏ l, Mc (σ l) l) * ((tableFactorial M : ℕ) : ZMod p)⁻¹ := by
      rw [← htf]; push_cast
      simp only [Mc, Matrix.map_apply]
      have hprod : (∏ l, ((M (σ l) l : ℕ) : ZMod p)) ≠ 0 := by
        intro h0; apply hfac; rw [← htf]; push_cast; rw [h0, mul_zero]
      field_simp
    rw [hdc, hinv]
    simp only [AlonTarsiConstants.sgn]
    ring
  have hmain : (q : ZMod p) * M i j0 = (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ *
      (M i j0 * cof Mc i j0) := by
    rw [← hQ]; exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hqQ
  have hq' : (q : ZMod p) = (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ *
      cof Mc i j0 := by
    have := hmain
    rw [show (((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ * (M i j0 * cof Mc i j0) =
      ((((p - 1) ! : ℕ) : ZMod p) ^ n * ((tableFactorial M : ℕ) : ZMod p)⁻¹ * cof Mc i j0) * M i j0 by ring] at this
    exact mul_right_cancel₀ hMc this
  have hcof : cof Mc i j0 = cof Mc i j := by
    refine cof_eq Mc (fun r => ?_) (fun c => ?_) i j0 i j
    · simp only [Mc, Matrix.map_apply]; rw [← Nat.cast_sum, hrow r]; exact ZMod.natCast_self p
    · simp only [Mc, Matrix.map_apply]; rw [← Nat.cast_sum, hcol c]; exact ZMod.natCast_self p
  rw [hq', hcof, ZMod.wilsons_lemma]
  ring

end AlonTarsiFourP
