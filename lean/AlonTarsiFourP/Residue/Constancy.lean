/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Residue.Derivation
import AlonTarsiFourP.CyclicForms.Operators
import AlonTarsiFourP.Basic.Statements

/-!
# Constancy of the phase functional on the lowering kernel (Proposition 5.2)

* `basisForm_isWeightedHomogeneous`: the basis form `𝒫_l(A)` is homogeneous of weight `∑_i (ip - l_i)` (the remark
  before Lemma 3.4 that `P_n(A)` has weight `n`).
* `phaseF_basisForm_bound`: for `l` in the basis index set of `𝒦_4`, every monomial of `ℱ_(𝒫_l)` has weight at most
  `b` and contains no `z_(e,0)` (Lemma 4.7 with the weight `≤ 10b` of the basis forms).
* `calE_deriv_split`: `ℰ = ℰ_0 + ℰ_1` for a position `e`, where `ℰ_0` preserves the degree in the variables of `e`
  and `ℰ_1 = -z_(e,1) Σ_j z_(e,j) ∂_(z_(e,j))` raises it by one.
* `phaseF_const` (**Proposition 5.2**, first part): `ℱ_G` is a constant for every `G ∈ 𝒦_4`, assuming
  Theorem 3.6 (`KernelBasisStatement p 4`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section BasisWeights

variable {p : ℕ} [hp : Fact p.Prime]

/-- The weight function `Y_i ↦ i` of the moment variables. -/
def momWeight (p : ℕ) : Fin p → ℕ := fun i => (i : ℕ)

lemma weight_eq_finsuppWeight (α : Fin p →₀ ℕ) : weight α = Finsupp.weight (momWeight p) α := by
  rw [weight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [momWeight, mul_comm]

/-- Series over the moment ring whose `n`-th coefficient has weight `n + c`. -/
def MSerHom (c : ℕ) (A : Polynomial (MvPolynomial (Fin p) (ZMod p))) : Prop :=
  ∀ n, IsWeightedHomogeneous (momWeight p) (A.coeff n) (n + c)

lemma MSerHom.mul {c c' : ℕ} {A B : Polynomial (MvPolynomial (Fin p) (ZMod p))} (hA : MSerHom c A)
    (hB : MSerHom c' B) : MSerHom (c + c') (A * B) := by
  intro n
  rw [Polynomial.coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h := (hA x.1).mul (hB x.2)
  rwa [show x.1 + c + (x.2 + c') = n + (c + c') by omega] at h

lemma MSerHom.one : MSerHom 0 (1 : Polynomial (MvPolynomial (Fin p) (ZMod p))) := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs with h
  · subst h; exact isWeightedHomogeneous_one (ZMod p) _
  · exact isWeightedHomogeneous_zero _ _ _

lemma MSerHom.pow {A : Polynomial (MvPolynomial (Fin p) (ZMod p))} (hA : MSerHom 0 A) (m : ℕ) :
    MSerHom 0 (A ^ m) := by
  induction m with
  | zero => simpa using MSerHom.one
  | succ m ih => rw [pow_succ]; simpa using ih.mul hA

lemma mSerHom_momentSeries : MSerHom 0 (momentSeries p) := by
  intro n
  rw [momentSeries, Polynomial.finsetSum_coeff]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    have := isWeightedHomogeneous_X (R := ZMod p) (momWeight p) i
    simpa [momWeight] using this
  · exact isWeightedHomogeneous_zero _ _ _

lemma mSerHom_derivative {A : Polynomial (MvPolynomial (Fin p) (ZMod p))} (hA : MSerHom 0 A) :
    MSerHom 1 (Polynomial.derivative A) := by
  intro n
  rw [Polynomial.coeff_derivative]
  have := (hA (n + 1)).mul (isWeightedHomogeneous_C (momWeight p) ((n : ZMod p) + 1))
  simpa [map_add, map_natCast] using this

lemma isWeightedHomogeneous_P {n : ℕ} (hn : 1 ≤ n) :
    IsWeightedHomogeneous (momWeight p) (P p n (momentSeries p)) n := by
  rw [P]
  have h := ((mSerHom_momentSeries (p := p)).pow (p - 1)).mul (mSerHom_derivative mSerHom_momentSeries) (n - 1)
  rw [show n - 1 + (0 + 1) = n by omega] at h
  have h2 := h.C_mul (-((n : ZMod p)⁻¹))
  simpa [MvPolynomial.algebraMap_eq] using h2

/-- The basis form `𝒫_l(A)` is homogeneous of weight `∑_i ((i + 1) p - l_i)`. -/
lemma basisForm_isWeightedHomogeneous {d : ℕ} (l : Fin d → ℕ) (hl : ∀ i, l i < (i + 1 : ℕ) * p) :
    IsWeightedHomogeneous (momWeight p) (basisForm p l) (∑ i : Fin d, ((i + 1 : ℕ) * p - l i)) := by
  have hprod : IsWeightedHomogeneous (momWeight p) (Pprod p l (momentSeries p))
      (∑ i : Fin d, ((i + 1 : ℕ) * p - l i)) := by
    rw [Pprod]
    exact IsWeightedHomogeneous.prod _ _ _ fun i _ => isWeightedHomogeneous_P (by have := hl i; omega)
  intro m hm
  rw [basisForm, coeff_trunc] at hm
  split_ifs at hm
  · exact hprod hm
  · exact absurd rfl hm

end BasisWeights

section Bound

variable {p : ℕ} [hp : Fact p.Prime]

/-- The weight `∑ j ν_(e,j)` of a monomial in the moments of the normalised seeds. -/
def zWt (ν : Fin 4 × Fin 4 × Fin p →₀ ℕ) : ℕ := ∑ x, ν x * (x.2.2 : ℕ)

/-- For a basis form of `𝒦_4`, every monomial of `ℱ_(𝒫_l)` has weight at most `b` and no `z_(e,0)`. -/
lemma phaseF_basisForm_bound {l : Fin 4 → ℕ} (hl : l ∈ basisIndex p 4)
    {ν : Fin 4 × Fin 4 × Fin p →₀ ℕ} (hν : ν ∈ (phaseF p 3 (basisForm p l)).support) :
    zWt ν ≤ p - 1 ∧ ∀ x, (x.2.2 : ℕ) = 0 → ν x = 0 := by
  rw [basisIndex, Finset.mem_filter, Fintype.mem_piFinset] at hl
  obtain ⟨hrange, hmono⟩ := hl
  have hle : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1 := fun i => Finset.mem_Icc.mp (hrange i)
  have hp1 := hp.out.one_lt
  have hlt : ∀ i : Fin 4, l i < ((i : ℕ) + 1) * p := by
    intro i
    have := hle i
    calc l i < p := by omega
      _ ≤ ((i : ℕ) + 1) * p := Nat.le_mul_of_pos_left _ (by omega)
  have hhom := basisForm_isWeightedHomogeneous (p := p) l hlt
  have hG : ∀ α ∈ (basisForm p l).support,
      weight α = ∑ i : Fin 4, (((i : ℕ) + 1) * p - l i) := by
    intro α hα
    rw [weight_eq_finsuppWeight]
    exact hhom (Finsupp.mem_support_iff.mp hα)
  obtain ⟨m, hm, hw, hz⟩ := phase_weights hG hν
  refine ⟨?_, hz⟩
  have h01 : l 0 < l 1 := hmono (by decide)
  have h12 : l 1 < l 2 := hmono (by decide)
  have h23 : l 2 < l 3 := hmono (by decide)
  have h0 := (hle 0).1
  have h3 := (hle 3).2
  rw [Fin.sum_univ_four] at hw
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hw
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [this] at hw
  unfold zWt
  have hm9 : 9 ≤ m := by simpa using hm
  have : m * (p - 1) ≥ 9 * (p - 1) := Nat.mul_le_mul_right _ hm9
  generalize hT : m * (p - 1) = T at hw this
  generalize hS : ∑ x, ν x * (x.2.2 : ℕ) = S at hw ⊢
  omega

end Bound

section Split

variable {p k : ℕ} [hp : Fact p.Prime]

variable (e₀ : Fin (k + 1) × Fin (k + 1))

/-- The degree in the moments `z_(e₀,j)`, `j ≥ 1`, of the position `e₀`. -/
def posWt (x : Fin (k + 1) × Fin (k + 1) × Fin p) : ℕ := if (x.1, x.2.1) = e₀ ∧ (x.2.2 : ℕ) ≠ 0 then 1 else 0

/-- The degree-raising part `-z_(e₀,1) z_(e₀,j)` of `ℰ z_(e₀,j)`. -/
noncomputable def raiseVal (x : Fin (k + 1) × Fin (k + 1) × Fin p) : ZRing p k :=
  if (x.1, x.2.1) = e₀ ∧ (x.2.2 : ℕ) ≠ 0 then -(X (e₀.1, e₀.2, oneFin p) * X x) else 0

/-- `ℰ_1 = -z_(e₀,1) ∑_j z_(e₀,j) ∂_(z_(e₀,j))`. -/
noncomputable def calE₁ : Derivation (ZMod p) (ZRing p k) (ZRing p k) := mkDerivation (ZMod p) (raiseVal e₀)

/-- `ℰ_0 = ℰ - ℰ_1`, which preserves the degree in the variables of `e₀`. -/
noncomputable def calE₀ : Derivation (ZMod p) (ZRing p k) (ZRing p k) :=
  mkDerivation (ZMod p) fun x => calEval x - raiseVal e₀ x

lemma calE_split : calE p k = calE₀ e₀ + calE₁ e₀ := by
  apply MvPolynomial.derivation_ext
  intro x
  simp [calE, calE₀, calE₁, MvPolynomial.mkDerivation_X]

/-- A derivation whose values on the variables raise the weight by `c` raises the weight of homogeneous
polynomials by `c`. -/
lemma isWeightedHomogeneous_mkDerivation {σ : Type*} (ω : σ → ℕ) (f : σ → MvPolynomial σ (ZMod p)) (c : ℕ)
    (hf : ∀ x, IsWeightedHomogeneous ω (f x) (ω x + c)) {F : MvPolynomial σ (ZMod p)} {n : ℕ}
    (hF : IsWeightedHomogeneous ω F n) : IsWeightedHomogeneous ω (mkDerivation (ZMod p) f F) (n + c) := by
  classical
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add F G hF hG ihF ihG => rw [map_add]; exact ihF.add ihG
  | monomial d r hr =>
    rw [MvPolynomial.mkDerivation_monomial, Finsupp.sum]
    rw [show r • ∑ i ∈ d.support, monomial (d - Finsupp.single i 1) (d i : ZMod p) • f i =
      C r * ∑ i ∈ d.support, monomial (d - Finsupp.single i 1) (d i : ZMod p) • f i from MvPolynomial.smul_eq_C_mul _ _]
    refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_) r
    rw [smul_eq_mul]
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi))
    have hw : Finsupp.weight ω (d - Finsupp.single i 1) + ω i = n := by
      have hs : Finsupp.weight ω (Finsupp.single i 1) = ω i := by rw [Finsupp.weight_single, one_smul]
      rw [← hr, ← hs, ← map_add, tsub_add_cancel_of_le hle]
    have := (isWeightedHomogeneous_monomial ω (d - Finsupp.single i 1) (d i : ZMod p) rfl).mul (hf i)
    rwa [← add_assoc, hw] at this


lemma posWt_X_hom (x : Fin (k + 1) × Fin (k + 1) × Fin p) :
    IsWeightedHomogeneous (posWt e₀) (X x : ZRing p k) (posWt e₀ x) := isWeightedHomogeneous_X _ _ _

/-- `ℰ_0` preserves the degree in the variables of `e₀`. -/
lemma calE₀_hom {F : ZRing p k} {n : ℕ} (hF : IsWeightedHomogeneous (posWt e₀) F n) :
    IsWeightedHomogeneous (posWt e₀) (calE₀ e₀ F) n := by
  have := isWeightedHomogeneous_mkDerivation (p := p) (posWt e₀) (fun x => calEval x - raiseVal e₀ x) 0
    (fun x => ?_) hF
  · exact this
  rw [add_zero]
  have hp1 := hp.out.one_lt
  by_cases hx : (x.1, x.2.1) = e₀
  · by_cases hj : (x.2.2 : ℕ) = 0
    · simp only [calEval, raiseVal, if_pos hj, hj, ne_eq, not_true_eq_false, and_false, if_false, sub_zero]
      exact isWeightedHomogeneous_zero _ _ _
    · have hdiff : calEval x - raiseVal e₀ x = zNext x := by
        obtain ⟨a, b, j⟩ := x
        simp only at hx hj ⊢
        subst hx
        simp only [calEval, raiseVal, ne_eq, hj, not_false_eq_true, and_self, if_true, if_false, ite_false]
        ring
      have hw : posWt e₀ x = 1 := by simp [posWt, hx, hj]
      rw [hdiff, hw]
      by_cases h : (x.2.2 : ℕ) + 1 < p
      · rw [zNext, dif_pos h]
        have := posWt_X_hom (p := p) e₀ (x.1, x.2.1, ⟨(x.2.2 : ℕ) + 1, h⟩)
        rwa [show posWt e₀ (x.1, x.2.1, (⟨(x.2.2 : ℕ) + 1, h⟩ : Fin p)) = 1 by simp [posWt, hx]] at this
      · rw [zNext, dif_neg h]
        have := posWt_X_hom (p := p) e₀ (x.1, x.2.1, oneFin p)
        rwa [show posWt e₀ (x.1, x.2.1, oneFin p) = 1 by simp [posWt, hx, oneFin]] at this
  · have hw : posWt e₀ x = 0 := by simp [posWt, hx]
    have hraise : raiseVal e₀ x = 0 := by simp [raiseVal, hx]
    rw [hw, hraise, sub_zero, calEval]
    split_ifs with hj
    · exact isWeightedHomogeneous_zero _ _ _
    · have h0 : ∀ j : Fin p, posWt e₀ (x.1, x.2.1, j) = 0 := fun j => by simp [posWt, hx]
      refine IsWeightedHomogeneous.sub ?_ ?_
      · by_cases h : (x.2.2 : ℕ) + 1 < p
        · rw [zNext, dif_pos h]
          have := posWt_X_hom (p := p) e₀ (x.1, x.2.1, ⟨(x.2.2 : ℕ) + 1, h⟩); rwa [h0] at this
        · rw [zNext, dif_neg h]
          have := posWt_X_hom (p := p) e₀ (x.1, x.2.1, oneFin p); rwa [h0] at this
      · have h1 := posWt_X_hom (p := p) e₀ (x.1, x.2.1, oneFin p)
        have h2 := posWt_X_hom (p := p) e₀ x
        rw [h0] at h1
        rw [hw] at h2
        simpa using h1.mul h2

/-- `ℰ_1` multiplies a monomial by `-(degree) z_(e₀,1)`. -/
lemma calE₁_monomial (μ : Fin (k + 1) × Fin (k + 1) × Fin p →₀ ℕ) (c : ZMod p) :
    calE₁ e₀ (monomial μ c : ZRing p k) =
      -((Finsupp.weight (posWt e₀) μ : ℕ) : ZRing p k) * (X (e₀.1, e₀.2, oneFin p) * monomial μ c) := by
  classical
  rw [calE₁, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finsupp.weight_apply, Finsupp.sum,
    MvPolynomial.smul_eq_C_mul, Finset.mul_sum, Nat.cast_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hi))
  have hmono : monomial (μ - Finsupp.single i 1) (1 : ZMod p) * X i = (monomial μ 1 : ZRing p k) := by
    rw [X, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
  simp only [raiseVal, posWt, smul_eq_mul]
  split_ifs with h
  · rw [mul_one]
    have : monomial (μ - Finsupp.single i 1) (μ i : ZMod p) = C (μ i : ZMod p) *
        (monomial (μ - Finsupp.single i 1) 1 : ZRing p k) := by rw [C_mul_monomial, mul_one]
    rw [this]
    have hmc : (monomial μ c : ZRing p k) = C c * monomial μ 1 := by rw [C_mul_monomial, mul_one]
    rw [hmc, ← hmono]
    simp only [map_natCast]
    ring
  · simp

end Split

section Constancy

variable {p : ℕ} [hp : Fact p.Prime]

lemma posWt_le (e₀ : Fin 4 × Fin 4) (x : Fin 4 × Fin 4 × Fin p) : posWt e₀ x ≤ (x.2.2 : ℕ) := by
  unfold posWt; split_ifs with h <;> omega

lemma weight_posWt_le_zWt (e₀ : Fin 4 × Fin 4) (ν : Fin 4 × Fin 4 × Fin p →₀ ℕ) :
    Finsupp.weight (posWt e₀) ν ≤ zWt ν := by
  rw [Finsupp.weight_eq_sum, zWt]
  exact Finset.sum_le_sum fun x _ => by rw [smul_eq_mul]; exact Nat.mul_le_mul_left _ (posWt_le e₀ x)

/-- The coefficient of `ν + e_(e₀,1)` in `ℰ W`, when all monomials of `W` have degree at most
`m = deg ν` in the variables of `e₀`. -/
lemma coeff_calE_top (e₀ : Fin 4 × Fin 4) (W : ZRing p 3) {m : ℕ}
    (hW : ∀ μ ∈ W.support, Finsupp.weight (posWt e₀) μ ≤ m) {ν : Fin 4 × Fin 4 × Fin p →₀ ℕ}
    (hν : Finsupp.weight (posWt e₀) ν = m) :
    (calE p 3 W).coeff (ν + Finsupp.single (e₀.1, e₀.2, oneFin p) 1) = -((m : ℕ) : ZMod p) * W.coeff ν := by
  classical
  have hx1 : posWt e₀ ((e₀.1, e₀.2, oneFin p) : Fin 4 × Fin 4 × Fin p) = 1 := by
    simp [posWt, oneFin]
  have hwν' : Finsupp.weight (posWt e₀) (ν + Finsupp.single (e₀.1, e₀.2, oneFin p) 1) = m + 1 := by
    rw [map_add, hν, Finsupp.weight_single, one_smul, hx1]
  rw [calE_split e₀, Derivation.add_apply]
  conv_lhs => rw [W.as_sum]
  rw [map_sum, map_sum, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have h0 : ∑ μ ∈ W.support, (calE₀ e₀ (monomial μ (W.coeff μ))).coeff
      (ν + Finsupp.single (e₀.1, e₀.2, oneFin p) 1) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hhom := calE₀_hom e₀ (isWeightedHomogeneous_monomial (R := ZMod p) (posWt e₀) μ (W.coeff μ) rfl)
    refine hhom.coeff_eq_zero _ ?_
    have := hW μ hμ
    omega
  rw [h0, zero_add]
  simp_rw [calE₁_monomial]
  have hterm : ∀ μ ∈ W.support, (-((Finsupp.weight (posWt e₀) μ : ℕ) : ZRing p 3) *
      (X (e₀.1, e₀.2, oneFin p) * monomial μ (W.coeff μ))).coeff (ν + Finsupp.single (e₀.1, e₀.2, oneFin p) 1) =
      if μ = ν then -((m : ℕ) : ZMod p) * W.coeff ν else 0 := by
    intro μ _
    rw [← map_natCast (C : ZMod p →+* ZRing p 3), ← map_neg, coeff_C_mul, X, monomial_mul_monomial, one_mul,
      coeff_monomial]
    by_cases h : μ = ν
    · subst h; rw [if_pos (add_comm _ _), if_pos rfl, hν]
    · rw [if_neg, if_neg h]
      · ring
      · intro h'; apply h; rw [add_comm] at h'; exact add_right_cancel h'
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, mul_zero]

/-- The constancy argument of Proposition 5.2: in a space of polynomials in the `z_(e,j)` that is stable under `ℰ`
and has all monomial weights at most `b`, no monomial involves a variable `z_(e,j)`, `j ≥ 1`. -/
lemma degree_zero_of_stable (𝒲 : Submodule (ZMod p) (ZRing p 3)) (hE : ∀ W ∈ 𝒲, calE p 3 W ∈ 𝒲)
    (hb : ∀ W ∈ 𝒲, ∀ ν ∈ W.support, zWt ν ≤ p - 1) (e₀ : Fin 4 × Fin 4) :
    ∀ W ∈ 𝒲, ∀ ν ∈ W.support, Finsupp.weight (posWt e₀) ν = 0 := by
  classical
  have hex : ∃ n, ∀ W ∈ 𝒲, ∀ ν ∈ W.support, Finsupp.weight (posWt e₀) ν ≤ n :=
    ⟨p - 1, fun W hW ν hν => (weight_posWt_le_zWt e₀ ν).trans (hb W hW ν hν)⟩
  set m := Nat.find hex with hm
  have hmspec := Nat.find_spec hex
  have hmle : m ≤ p - 1 := Nat.find_min' hex fun W hW ν hν => (weight_posWt_le_zWt e₀ ν).trans (hb W hW ν hν)
  by_cases hm0 : m = 0
  · intro W hW ν hν
    have := hmspec W hW ν hν
    rw [← hm, hm0] at this
    omega
  · exfalso
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    push Not at hmin
    obtain ⟨W, hW, ν, hν, hgt⟩ := hmin
    have hνm : Finsupp.weight (posWt e₀) ν = m := by
      have := hmspec W hW ν hν
      omega
    have hc := coeff_calE_top e₀ W (fun μ hμ => hmspec W hW μ hμ) hνm
    have hne : (calE p 3 W).coeff (ν + Finsupp.single (e₀.1, e₀.2, oneFin p) 1) ≠ 0 := by
      rw [hc]
      have hp1 := hp.out.one_lt
      have hmz : ((m : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
      exact mul_ne_zero (neg_ne_zero.mpr hmz) (Finsupp.mem_support_iff.mp hν)
    have := hmspec _ (hE W hW) _ (Finsupp.mem_support_iff.mpr hne)
    have hx1 : posWt e₀ ((e₀.1, e₀.2, oneFin p) : Fin 4 × Fin 4 × Fin p) = 1 := by
      simp [posWt, oneFin]
    rw [map_add, hνm, Finsupp.weight_single, one_smul, hx1] at this
    omega

end Constancy

section Prop52

variable {p : ℕ} [hp : Fact p.Prime]

/-- `G ↦ ℱ_G` as a linear map. -/
noncomputable def phaseFLin (p k : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin p) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin (k + 1) × Fin (k + 1) × Fin p) (ZMod p) where
  toFun := phaseF p k
  map_add' := phaseF_add p k
  map_smul' c G := by
    simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
    exact phaseF_C_mul p k c G

/-- The bound of Lemma 4.7 on `𝒦_4`: every monomial of `ℱ_G`, `G ∈ 𝒦_4`, has weight at most `b` and contains no
`z_(e,0)` (from the basis of Theorem 3.6). -/
lemma phaseF_kernel_bound (hbasis : KernelBasisStatement p 4) {G : MvPolynomial (Fin p) (ZMod p)}
    (hG : G ∈ kernelSpace p 4) :
    ∀ ν ∈ (phaseF p 3 G).support, zWt ν ≤ p - 1 ∧ ∀ x, (x.2.2 : ℕ) = 0 → ν x = 0 := by
  classical
  rw [← hbasis.2] at hG
  induction hG using Submodule.span_induction with
  | mem G hmem =>
    obtain ⟨l, hl, rfl⟩ := hmem
    exact fun ν hν => phaseF_basisForm_bound hl hν
  | zero => intro ν hν; rw [phaseF_zero] at hν; simp at hν
  | add G G' _ _ ih ih' =>
    intro ν hν
    rw [phaseF_add] at hν
    rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h | h
    · exact ih ν h
    · exact ih' ν h
  | smul c G _ ih =>
    intro ν hν
    rw [MvPolynomial.smul_eq_C_mul, phaseF_C_mul, ← MvPolynomial.smul_eq_C_mul] at hν
    exact ih ν (MvPolynomial.support_smul hν)

/-- **Proposition 5.2**, first part: for every `G ∈ 𝒦_4` the phase functional `ℱ_G` is a constant (it does not
depend on the normalised seeds); assuming Theorem 3.6 (`KernelBasisStatement p 4`). -/
theorem phaseF_const (hbasis : KernelBasisStatement p 4) {G : MvPolynomial (Fin p) (ZMod p)}
    (hG : G ∈ kernelSpace p 4) : phaseF p 3 G = C ((phaseF p 3 G).coeff 0) := by
  classical
  set 𝒲 := (kernelSpace p 4).map (phaseFLin p 3)
  have hW : ∀ W ∈ 𝒲, ∃ G ∈ kernelSpace p 4, phaseF p 3 G = W := by
    intro W hW
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hW
    exact ⟨G, hG, rfl⟩
  have hE : ∀ W ∈ 𝒲, calE p 3 W ∈ 𝒲 := by
    intro W hW'
    obtain ⟨G, hG, rfl⟩ := hW W hW'
    rw [calE_phaseF, ← phaseF_trunc (k := 3) (by norm_num), Derivation.add_apply, map_add]
    refine Submodule.mem_map.mpr ⟨_, Submodule.add_mem _ (stable 4 G hG).1 (stable 4 G hG).2, rfl⟩
  have hb : ∀ W ∈ 𝒲, ∀ ν ∈ W.support, zWt ν ≤ p - 1 := by
    intro W hW' ν hν
    obtain ⟨G, hG, rfl⟩ := hW W hW'
    exact (phaseF_kernel_bound hbasis hG ν hν).1
  have hmem : phaseF p 3 G ∈ 𝒲 := Submodule.mem_map.mpr ⟨G, hG, rfl⟩
  have hzero : ∀ ν ∈ (phaseF p 3 G).support, ν = 0 := by
    intro ν hν
    ext x
    by_cases hj : (x.2.2 : ℕ) = 0
    · exact (phaseF_kernel_bound hbasis hG ν hν).2 x hj
    · have h0 := degree_zero_of_stable 𝒲 hE hb (x.1, x.2.1) _ hmem ν hν
      have hle : ν x ≤ Finsupp.weight (posWt (x.1, x.2.1)) ν := by
        rw [Finsupp.weight_eq_sum]
        have : ν x • posWt (x.1, x.2.1) x = ν x := by simp [posWt, hj]
        rw [← this]
        exact Finset.single_le_sum (f := fun y => ν y • posWt (x.1, x.2.1) y) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  ext ν
  rw [coeff_C]
  split_ifs with h
  · rw [← h]
  · by_contra hne
    exact h (hzero ν (Finsupp.mem_support_iff.mpr hne)).symm

end Prop52

end AlonTarsiFourP
