/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.TruncatedRing

/-!
# The lowering equations and the triangular structure (Proposition 3.2)

* **Proposition 3.2** (`lexMin_support`, `restrict_injective`): let `1 ≤ d ≤ b` and `F ∈ 𝒦_d` nonzero. The
  lexicographically smallest monomial `Y^β` of `F` (order `Y_0, Y_1, ...`) has `β_t = 0` for `t > d` and
  `∑_{t ≤ d} (p - β_t) = p` (so `β = (p - l_0, ..., p - l_d)` with `l_t ≥ 1`, `∑ l_t = p`). In particular the
  restriction to `Y_(d+1) = ⋯ = Y_b = 0` is injective on `𝒦_d`.

## Proof

As in the paper, but on coefficients: write `c(e)` for the coefficient of `Y^e`. The equation `D_j F = 0` at a reduced
exponent `γ` reads `∑_{i ≥ j, γ_(i-j) ≥ 1} (γ_i + 1) c(γ + e_i - e_(i-j)) = 0` (`coeff_lowering`). Fix the
lexicographically smallest exponent `β` of `F` and a prefix length `m`; among the exponents with the prefix
`β_0, ..., β_(m-1)`, the equations with `i - j ≥ m` hold (`EqAt`). By descending induction on `a` (`bound_slice`),
every such exponent with `e_m = a` vanishes at the indices `t > m` with `t + p > N + a`, where `N` bounds the
indices used so far; the slice `e_m = β_m` again satisfies the equations with `m + 1` (`eqAt_succ`). Iterating
(`avail`) gives `∑_{t<k} (p - β_t) < p` for the last index `k` with `β_k > 0`, and the degree `dp` forces `k = d`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The coefficient of `Y^e` for an exponent function `e`. -/
noncomputable def cf (F : MvPolynomial (Fin p) (ZMod p)) (e : Fin p → ℕ) : ZMod p := F.coeff (toExp e)

/-- `γ + e_i - e_(i')`. -/
def shiftExp (γ : Fin p → ℕ) (i i' : Fin p) : Fin p → ℕ :=
  Function.update (Function.update γ i' (γ i' - 1)) i (γ i + 1)

/-- The index `i - j` as an element of `Fin p` (for `j ≤ i`). -/
def subIdx (i : Fin p) (j : ℕ) (h : j ≤ (i : ℕ)) : Fin p := ⟨(i : ℕ) - j, by omega⟩

lemma derivation_sum_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (f : ι → Derivation R A A) (a : A) : (∑ i ∈ t, f i) a = ∑ i ∈ t, f i a := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih => rw [sum_insert hb, sum_insert hb, Derivation.add_apply, ih]

/-- The coefficient of `Y^γ` in `D_j F`. -/
lemma coeff_lowering (j : ℕ) (hj : 1 ≤ j) (F : MvPolynomial (Fin p) (ZMod p)) (γ : Fin p → ℕ) :
    (lowering p j F).coeff (toExp γ) = ∑ i : Fin p,
      if h : j ≤ (i : ℕ) then (if 1 ≤ γ (subIdx i j h) then ((γ i + 1 : ℕ) : ZMod p) *
        cf F (shiftExp γ i (subIdx i j h)) else 0) else 0 := by
  classical
  have hD : lowering p j = ∑ i : Fin p,
      (if h : j ≤ (i : ℕ) then (X (subIdx i j h) : MvPolynomial (Fin p) (ZMod p)) else 0) • pderiv i := by
    refine derivation_ext fun k => ?_
    rw [lowering_X, derivation_sum_apply]
    simp only [Derivation.smul_apply, pderiv_X, smul_eq_mul]
    rw [sum_eq_single k]
    · simp [subIdx]
    · intro b _ hb; rw [Pi.single_apply, if_neg (Ne.symm hb), mul_zero]
    · simp
  rw [hD, derivation_sum_apply, coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  split_ifs with h1 h2
  · rw [coeff_X_mul', if_pos (by simp; omega), coeff_pderiv]
    have hne : subIdx i j h1 ≠ i := by
      intro h; have := congrArg Fin.val h; simp [subIdx] at this; omega
    have he : toExp γ - Finsupp.single (subIdx i j h1) 1 + Finsupp.single i 1 =
        toExp (shiftExp γ i (subIdx i j h1)) := by
      ext t
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, toExp_apply, Finsupp.single_apply, shiftExp]
      by_cases ht : t = i
      · subst ht; simp [hne]
      · by_cases ht' : t = subIdx i j h1
        · subst ht'; simp [hne, Ne.symm hne]
        · simp [Function.update_of_ne ht, Function.update_of_ne ht', Ne.symm ht, Ne.symm ht']
    rw [he, cf, mul_comm]
    congr 1
    simp only [Finsupp.tsub_apply, toExp_apply, Finsupp.single_apply, if_neg hne, Nat.sub_zero]
    push_cast; ring
  · rw [coeff_X_mul', if_neg (by simp; omega)]
  · simp

/-! ## The triangular structure -/

/-- `γ` has the prefix `β_0, ..., β_(m-1)`. -/
def PrefixEq (β : Fin p → ℕ) (m : ℕ) (γ : Fin p → ℕ) : Prop := ∀ t : Fin p, (t : ℕ) < m → γ t = β t

/-- The lowering equations with `i - j ≥ m`, at the exponents with the prefix of `β`. -/
def EqAt (F : MvPolynomial (Fin p) (ZMod p)) (β : Fin p → ℕ) (m : ℕ) : Prop :=
  ∀ j, 1 ≤ j → ∀ γ : Fin p → ℕ, (∀ t, γ t < p) → PrefixEq β m γ →
    ∑ i : Fin p, (if h : j + m ≤ (i : ℕ) then
      (if 1 ≤ γ (subIdx i j (le_trans (Nat.le_add_right j m) h)) then ((γ i + 1 : ℕ) : ZMod p) *
        cf F (shiftExp γ i (subIdx i j (le_trans (Nat.le_add_right j m) h))) else 0) else 0) = 0

/-- The exponents with the prefix of `β` vanish at the indices `t ≥ m` with `t ≥ N`. -/
def BoundAt (F : MvPolynomial (Fin p) (ZMod p)) (β : Fin p → ℕ) (m N : ℕ) : Prop :=
  ∀ e, cf F e ≠ 0 → PrefixEq β m e → ∀ t : Fin p, m ≤ (t : ℕ) → N ≤ (t : ℕ) → e t = 0

/-- `β` as a function on `ℕ`. -/
def extN (β : Fin p → ℕ) (t : ℕ) : ℕ := if h : t < p then β ⟨t, h⟩ else 0

lemma shiftExp_apply_left (γ : Fin p → ℕ) {i i' : Fin p} : shiftExp γ i i' i = γ i + 1 := by
  simp [shiftExp]

lemma shiftExp_apply_right (γ : Fin p → ℕ) {i i' : Fin p} (h : i' ≠ i) : shiftExp γ i i' i' = γ i' - 1 := by
  simp [shiftExp, h]

lemma shiftExp_apply_other (γ : Fin p → ℕ) {i i' t : Fin p} (h1 : t ≠ i) (h2 : t ≠ i') :
    shiftExp γ i i' t = γ t := by
  simp [shiftExp, h1, h2]

lemma shiftExp_shiftExp (γ : Fin p → ℕ) {i i' : Fin p} (hne : i ≠ i') (h : 1 ≤ γ i) :
    shiftExp (shiftExp γ i' i) i i' = γ := by
  funext t
  by_cases h1 : t = i
  · subst h1; rw [shiftExp_apply_left, shiftExp_apply_right _ hne]; omega
  · by_cases h2 : t = i'
    · subst h2; rw [shiftExp_apply_right _ (Ne.symm hne), shiftExp_apply_left]; omega
    · rw [shiftExp_apply_other _ h1 h2, shiftExp_apply_other _ h2 h1]

lemma natCast_ne_zero_of_lt {n : ℕ} (h1 : 1 ≤ n) (h2 : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega) h; omega

/-- **Descending induction.** The exponents with the prefix of `β` and `e_m = a` vanish at the indices
`t > m` with `t + p > N + a`. -/
lemma bound_slice {F : MvPolynomial (Fin p) (ZMod p)} {β : Fin p → ℕ} {m N : ℕ} (hm : m < p)
    (hred : ∀ e, cf F e ≠ 0 → ∀ t, e t < p) (hEq : EqAt F β m) (hB : BoundAt F β m N) :
    ∀ r a, a + r = p - 1 → ∀ e, cf F e ≠ 0 → PrefixEq β m e → e ⟨m, hm⟩ = a →
      ∀ i : Fin p, m < (i : ℕ) → N + a < (i : ℕ) + p → e i = 0 := by
  intro r
  induction r with
  | zero =>
    intro a ha e he hpre hea i hi hNi
    exact hB e he hpre i (by omega) (by omega)
  | succ r ih =>
    intro a ha e he hpre hea i hi hNi
    by_contra hei
    have hei1 : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 hei
    set m' : Fin p := ⟨m, hm⟩
    have hm'i : m' ≠ i := by intro h; have := congrArg Fin.val h; simp [m'] at this; omega
    set j := (i : ℕ) - m
    have hj : 1 ≤ j := by omega
    have hgred : ∀ t, (shiftExp e m' i) t < p := by
      intro t
      by_cases h1 : t = m'
      · subst h1; rw [shiftExp_apply_left, hea]; omega
      · by_cases h2 : t = i
        · subst h2; rw [shiftExp_apply_right _ (Ne.symm hm'i)]; have := hred e he t; omega
        · rw [shiftExp_apply_other _ h1 h2]; exact hred e he t
    have hgpre : PrefixEq β m (shiftExp e m' i) := by
      intro t ht
      have h1 : t ≠ m' := by intro h; subst h; simp [m'] at ht
      have h2 : t ≠ i := by intro h; subst h; omega
      rw [shiftExp_apply_other _ h1 h2]; exact hpre t ht
    have hsum := hEq j hj (shiftExp e m' i) hgred hgpre
    rw [sum_eq_single i] at hsum
    · have hc : j + m ≤ (i : ℕ) := by omega
      rw [dif_pos hc] at hsum
      have hsub : subIdx i j (le_trans (Nat.le_add_right j m) hc) = m' := by
        ext; simp [subIdx, m', j]; omega
      rw [hsub, shiftExp_shiftExp e hm'i.symm hei1, shiftExp_apply_left, hea, if_pos (by omega),
        shiftExp_apply_right _ (Ne.symm hm'i), Nat.sub_add_cancel hei1] at hsum
      have hne := natCast_ne_zero_of_lt (p := p) hei1 (hred e he i)
      exact he ((mul_eq_zero.1 hsum).resolve_left hne)
    · intro i'' _ hi''
      split_ifs with hc h1
      · by_contra hcf
        have hcf' : cf F (shiftExp (shiftExp e m' i) i'' (subIdx i'' j (le_trans (Nat.le_add_right j m) hc))) ≠ 0 := by
          intro h0; apply hcf; rw [h0, mul_zero]
        set s := subIdx i'' j (le_trans (Nat.le_add_right j m) hc)
        have hgt : (i : ℕ) < i'' := by
          rcases lt_or_gt_of_ne (fun h : (i'' : ℕ) = i => hi'' (Fin.ext h)) with h | h
          · omega
          · exact h
        have hsm : m < (s : ℕ) := by simp [s, subIdx, j]; omega
        have hs_ne : s ≠ i'' := by intro h; have := congrArg Fin.val h; simp [s, subIdx] at this; omega
        have hdpre : PrefixEq β m (shiftExp (shiftExp e m' i) i'' s) := by
          intro t ht
          have h1 : t ≠ i'' := by intro h; subst h; omega
          have h2 : t ≠ s := by intro h; subst h; omega
          rw [shiftExp_apply_other _ h1 h2]; exact hgpre t ht
        have hdm : (shiftExp (shiftExp e m' i) i'' s) m' = a + 1 := by
          have h1 : m' ≠ i'' := by intro h; have := congrArg Fin.val h; simp [m'] at this; omega
          have h2 : m' ≠ s := by intro h; have := congrArg Fin.val h; simp [m'] at this; omega
          rw [shiftExp_apply_other _ h1 h2, shiftExp_apply_left, hea]
        have := ih (a + 1) (by omega) (shiftExp (shiftExp e m' i) i'' s) hcf' hdpre hdm i'' (by omega) (by omega)
        rw [shiftExp_apply_left] at this
        omega
      · rfl
      · rfl
    · simp

/-- The slice `e_m = β_m` satisfies the equations with `m + 1`. -/
lemma eqAt_succ {F : MvPolynomial (Fin p) (ZMod p)} {β : Fin p → ℕ} {m : ℕ} (hm : m < p) (hEq : EqAt F β m)
    (hmin : ∀ e, cf F e ≠ 0 → PrefixEq β m e → β ⟨m, hm⟩ ≤ e ⟨m, hm⟩) : EqAt F β (m + 1) := by
  intro j hj γ hγred hγpre
  have hγpre' : PrefixEq β m γ := fun t ht => hγpre t (by omega)
  have hγm : γ ⟨m, hm⟩ = β ⟨m, hm⟩ := hγpre ⟨m, hm⟩ (by simp)
  refine Eq.trans ?_ (hEq j hj γ hγred hγpre')
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) = j + m
  · rw [dif_neg (by omega), dif_pos (by omega)]
    split_ifs with h1
    · have hsub : subIdx i j (by omega) = (⟨m, hm⟩ : Fin p) := by ext; simp [subIdx]; omega
      have hne : (⟨m, hm⟩ : Fin p) ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
      by_contra hcf
      have hcf' : cf F (shiftExp γ i (subIdx i j (by omega))) ≠ 0 := by
        intro h0; apply hcf; rw [h0, mul_zero]
      rw [hsub] at hcf' h1
      have hpre : PrefixEq β m (shiftExp γ i ⟨m, hm⟩) := by
        intro t ht
        have h2 : t ≠ i := by intro h; subst h; omega
        have h3 : t ≠ ⟨m, hm⟩ := by intro h; subst h; simp at ht
        rw [shiftExp_apply_other _ h2 h3]; exact hγpre' t ht
      have := hmin _ hcf' hpre
      rw [shiftExp_apply_right _ hne, hγm] at this
      omega
    · rfl
  · by_cases hc : j + (m + 1) ≤ (i : ℕ)
    · rw [dif_pos hc, dif_pos (by omega)]
    · rw [dif_neg hc, dif_neg (by omega)]

/-- **The available indices.** For the lexicographically smallest exponent `β`: for every `k ≥ m` with `β_k > 0`,
`∑_{m ≤ t < k} (p - β_t) + m + 1 ≤ N`. -/
lemma avail {F : MvPolynomial (Fin p) (ZMod p)} {β : Fin p → ℕ} (hβ : cf F β ≠ 0)
    (hlex : ∀ e, cf F e ≠ 0 → toLex β ≤ toLex e) (hred : ∀ e, cf F e ≠ 0 → ∀ t, e t < p) :
    ∀ r m N, N - m ≤ r → N ≤ p → EqAt F β m → BoundAt F β m N →
      ∀ k : Fin p, m ≤ (k : ℕ) → 0 < β k → ∑ t ∈ Finset.Ico m k, (p - extN β t) + m + 1 ≤ N := by
  intro r
  induction r with
  | zero =>
    intro m N hr hN hEq hB k hk hβk
    have := hB β hβ (fun t _ => rfl) k hk (by omega)
    omega
  | succ r ih =>
    intro m N hr hN hEq hB k hk hβk
    have hmN : m < N := by
      by_contra h; push Not at h
      have := hB β hβ (fun t _ => rfl) k hk (by omega); omega
    have hm : m < p := by omega
    set a₀ := β ⟨m, hm⟩
    have hmin : ∀ e, cf F e ≠ 0 → PrefixEq β m e → a₀ ≤ e ⟨m, hm⟩ := by
      intro e he hpre
      by_contra hlt
      push Not at hlt
      have : toLex e < toLex β := ⟨⟨m, hm⟩, fun t ht => hpre t ht, hlt⟩
      exact absurd (hlex e he) (not_le.2 this)
    have hEq' := eqAt_succ hm hEq hmin
    have hred_β := hred β hβ ⟨m, hm⟩
    set N' := N + a₀ + 1 - p
    have hB' : BoundAt F β (m + 1) N' := by
      intro e he hpre t ht1 ht2
      have hpre' : PrefixEq β m e := fun t ht => hpre t (by omega)
      have hem : e ⟨m, hm⟩ = a₀ := hpre ⟨m, hm⟩ (by simp)
      exact bound_slice hm hred hEq hB (p - 1 - a₀) a₀ (by omega) e he hpre' hem t (by omega) (by omega)
    by_cases hkm : (k : ℕ) = m
    · rw [hkm, Finset.Ico_self, sum_empty]; omega
    · have h1 := ih (m + 1) N' (by omega) (by omega) hEq' hB' k (by omega) hβk
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hext : extN β m = a₀ := by simp [extN, hm, a₀]
      rw [hext]
      have : p ≤ N + a₀ + 1 := by
        by_contra hc; push Not at hc
        have : N' = 0 := by omega
        omega
      omega

/-! ## Proposition 3.2 -/

lemma eqAt_zero {d : ℕ} {F : MvPolynomial (Fin p) (ZMod p)} (hF : F ∈ kernelSpace p d) (β : Fin p → ℕ) :
    EqAt F β 0 := by
  obtain ⟨-, -, hlow⟩ := mem_kernelSpace_iff.1 hF
  intro j hj γ hγ _
  by_cases hjp : j ≤ p - 1
  · have h := congrArg (fun G : MvPolynomial (Fin p) (ZMod p) => G.coeff (toExp γ)) (hlow j hj hjp)
    have h' : (lowering p j F).coeff (toExp γ) = 0 := by
      have hr : IsReducedExp p (toExp γ) := fun t => hγ t
      simp only [coeff_trunc, if_pos hr] at h
      exact h
    rw [coeff_lowering j hj] at h'
    exact h'
  · refine sum_eq_zero fun i _ => ?_
    rw [dif_neg (by have := i.2; omega)]

lemma sum_fin_eq_range (β : Fin p → ℕ) : ∑ t : Fin p, β t = ∑ t ∈ range p, extN β t := by
  rw [Finset.sum_range (fun t => extN β t)]
  exact sum_congr rfl fun t _ => by simp [extN]

/-- **Proposition 3.2.** Let `1 ≤ d ≤ b` and `F ∈ 𝒦_d` nonzero. The lexicographically smallest exponent `β` of `F`
(order `Y_0, Y_1, ...`) satisfies `β_t = 0` for `t > d` and `∑_{t ≤ d} (p - β_t) = p`, that is
`Y^β = Y_0^(p - l_0) ⋯ Y_d^(p - l_d)` with `l_t ≥ 1` and `∑ l_t = p`. -/
theorem lexMin_support {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {F : MvPolynomial (Fin p) (ZMod p)}
    (hF : F ∈ kernelSpace p d) (hF0 : F ≠ 0) :
    ∃ β : Fin p → ℕ, cf F β ≠ 0 ∧ (∀ e, cf F e ≠ 0 → toLex β ≤ toLex e) ∧
      (∀ t : Fin p, d < (t : ℕ) → β t = 0) ∧ ∑ t ∈ range (d + 1), (p - extN β t) = p := by
  classical
  obtain ⟨hhom, hred0, -⟩ := mem_kernelSpace_iff.1 hF
  have hne : (F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ)).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨β, hβs, hβmin⟩ := (F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ)).exists_min_image toLex hne
  have hmem : ∀ e, cf F e ≠ 0 → e ∈ F.support.image fun m : Fin p →₀ ℕ => (⇑m : Fin p → ℕ) := fun e he =>
    Finset.mem_image.2 ⟨toExp e, MvPolynomial.mem_support_iff.2 he, rfl⟩
  have hβ : cf F β ≠ 0 := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hβs
    have : toExp ⇑m = m := by ext; rfl
    rw [cf, this]; exact MvPolynomial.mem_support_iff.1 hm
  have hlex : ∀ e, cf F e ≠ 0 → toLex β ≤ toLex e := fun e he => hβmin e (hmem e he)
  have hred : ∀ e, cf F e ≠ 0 → ∀ t, e t < p := fun e he t =>
    hred0 (toExp e) (MvPolynomial.mem_support_iff.2 he) t
  have hav := avail hβ hlex hred p 0 p (by omega) le_rfl (eqAt_zero hF β)
    (fun e _ _ t _ ht => absurd t.2 (by omega))
  -- the degree
  have hdeg : ∑ t ∈ range p, extN β t = d * p := by
    rw [← sum_fin_eq_range]
    have := hhom hβ
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum_fintype]
  have hext_lt : ∀ t, extN β t < p := fun t => by
    unfold extN; split_ifs with h
    · exact hred β hβ _
    · exact hp.out.pos
  -- the last index with a positive exponent
  have hpos : ∃ t < p, 0 < extN β t := by
    by_contra h; push Not at h
    have : ∑ t ∈ range p, extN β t = 0 := sum_eq_zero fun t ht => by have := h t (mem_range.1 ht); omega
    rw [hdeg] at this
    have := Nat.mul_le_mul_right p hd1; have := hp.out.pos; nlinarith
  set K := Nat.findGreatest (fun t => 0 < extN β t) (p - 1)
  have hKspec : 0 < extN β K := by
    obtain ⟨t, htp, ht⟩ := hpos
    exact Nat.findGreatest_spec (P := fun t => 0 < extN β t) (by omega : t ≤ p - 1) ht
  have hKp : K < p := by
    have := Nat.findGreatest_le (P := fun t => 0 < extN β t) (p - 1); omega
  have hKmax : ∀ t, K < t → extN β t = 0 := by
    intro t ht
    by_contra h
    by_cases htp : t ≤ p - 1
    · exact Nat.findGreatest_is_greatest ht htp (Nat.pos_of_ne_zero h)
    · simp [extN, show ¬ t < p by omega] at h
  have hKav := hav ⟨K, hKp⟩ (Nat.zero_le _) (by simpa [extN, hKp] using hKspec)
  simp only [Nat.Ico_zero_eq_range, zero_add] at hKav
  -- `∑_{t ≤ K} β_t = dp`
  have hdegK : ∑ t ∈ range (K + 1), extN β t = d * p := by
    rw [← hdeg, ← Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ p)]
    rw [sum_eq_zero (s := Finset.Ico (K + 1) p) fun t ht => hKmax t (by simp at ht; omega), add_zero]
  have hcompl : ∑ t ∈ range (K + 1), (p - extN β t) = (K + 1) * p - d * p := by
    rw [Finset.sum_tsub_distrib _ fun t _ => (hext_lt t).le, hdegK, sum_const, card_range, smul_eq_mul]
  have hlow : K + 1 ≤ ∑ t ∈ range (K + 1), (p - extN β t) := by
    calc K + 1 = ∑ _t ∈ range (K + 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun t _ => by have := hext_lt t; omega
  have hsplit : ∑ t ∈ range (K + 1), (p - extN β t) = ∑ t ∈ range K, (p - extN β t) + (p - extN β K) :=
    sum_range_succ _ _
  have hK : K = d := by
    rcases (show K + 1 ≤ d ∨ d + 2 ≤ K + 1 ∨ K = d by omega) with h | h | h
    · have := Nat.mul_le_mul_right p h; omega
    · have := Nat.mul_le_mul_right p h
      have : (d + 2) * p = d * p + 2 * p := by ring
      omega
    · exact h
  refine ⟨β, hβ, hlex, fun t ht => ?_, ?_⟩
  · have := hKmax t (by omega); simpa [extN, t.2] using this
  · rw [← hK, hcompl, hK]
    have : (d + 1) * p = d * p + p := by ring
    omega

/-- The restriction `Y_(d+1) = ⋯ = Y_b = 0`. -/
noncomputable def restrictMoments (p d : ℕ) :
    MvPolynomial (Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin p) (ZMod p) :=
  aeval fun i => if (i : ℕ) ≤ d then X i else 0

lemma coeff_restrictMoments {d : ℕ} (F : MvPolynomial (Fin p) (ZMod p)) (e : Fin p → ℕ)
    (he : ∀ t : Fin p, d < (t : ℕ) → e t = 0) : (restrictMoments p d F).coeff (toExp e) = cf F e := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  have hmono : ∀ m : Fin p →₀ ℕ, restrictMoments p d (monomial m (F.coeff m)) =
      if ∀ t : Fin p, d < (t : ℕ) → m t = 0 then monomial m (F.coeff m) else 0 := by
    intro m
    rw [restrictMoments, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), algebraMap_eq]
    split_ifs with h
    · rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      congr 1
      refine prod_congr rfl fun t _ => ?_
      by_cases ht : (t : ℕ) ≤ d
      · rw [if_pos ht]
      · rw [if_neg ht, h t (by omega), pow_zero, pow_zero]
    · push Not at h
      obtain ⟨t, ht, hmt⟩ := h
      rw [prod_eq_zero (mem_univ t) (by rw [if_neg (by omega), zero_pow hmt]), mul_zero]
  simp only [hmono]
  rw [sum_eq_single (toExp e)]
  · rw [if_pos (by simpa using he), coeff_monomial, if_pos rfl]; rfl
  · intro m _ hm
    split_ifs
    · rw [coeff_monomial, if_neg hm]
    · rfl
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]
    split_ifs <;> simp

/-- **Proposition 3.2**, second part: the restriction to `Y_(d+1) = ⋯ = Y_b = 0` is injective on `𝒦_d`. -/
theorem restrict_injective {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ p - 1) {F : MvPolynomial (Fin p) (ZMod p)}
    (hF : F ∈ kernelSpace p d) (h0 : restrictMoments p d F = 0) : F = 0 := by
  by_contra hF0
  obtain ⟨β, hβ, -, hβd, -⟩ := lexMin_support hd1 hd hF hF0
  apply hβ
  rw [← coeff_restrictMoments F β hβd, h0]; rfl

end AlonTarsiFourP
