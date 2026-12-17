/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.DetPowerCoefficients
import AlonTarsiFourP.WeightedCoefficients.Transport
import AlonTarsiFourP.Basic.Statements
import AlonTarsiFourP.WeightedCoefficients.GroupRing

/-!
# The square of the residue weight (Lemma 6.1)

* `SquareZero p`: the statement of Lemma 6.1, `∑_{W ∈ V} A(W) A(S - W) = 0` for every `S ∈ V`.
* `InV_of_mem_lifts`, `resWeight_eq_zero_of_not_InV`: `A(W) = 0` for `W ∉ V`, since a lift has row and column sums
  `p ≡ 0`.
* `SquareZero.sum_eq_zero`: the convolution form `∑_W A(W) A(S - W) = 0` for all matrices `S`, without the
  restriction to `V`.
* `square_zero`: **Lemma 6.1** for odd primes, from Proposition 2.4 (`groupRing`, the bound in the integral group
  ring, proved in `WeightedCoefficients/GroupRing.lean`).

The proof follows the paper. Identify `V` with `V' = 𝔽_p^{3×3}` through the upper left block (`InV_ext`), and let
`spec` send `y_kl` to the group element of the matrix unit for `k, l < 3` and to `1` on the last row and column. Then
`spec(det Y) = det_3(Y_kl - 1)` (`spec_det`, Schur complement at the corner), and
`spec(det(Y)^p) = ∑_M a(M) Y^M` (`spec_monomial`, `detX_pow_eq_box`). The matrices `p P` contribute
`∑_σ sgn σ = 0`, the others are multiples of `p` (`p_dvd_aCoeff`), so `det_3^p = p Z_0` with
`Z_0 = ∑_M (a(M)/p) Y^M`. Since `p^3` divides `det_3^(2p)` by Proposition 2.4 with `B_3(2p) = 3`, `Z_0^2 ∈ p ℤ[V']`,
and the reduction of `Z_0` is `∑_W A(W) Y^W`. The coefficient of `Y^S` in its square is the sum of the lemma.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

variable {p : ℕ}

/-- The statement of Lemma 6.1: for every `S ∈ V`, `∑_{W ∈ V} A(W) A(S - W) = 0`. -/
def SquareZero (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ S : Matrix (Fin 4) (Fin 4) (ZMod p), InV p S →
    ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), (if InV p W then resWeight p W * resWeight p (S - W) else 0) = 0

/-- A matrix with a lift lies in `V`. -/
lemma InV_of_mem_lifts {W : Matrix (Fin 4) (Fin 4) (ZMod p)} {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : M ∈ lifts p W) : InV p W := by
  simp only [lifts, Finset.mem_filter] at hM
  obtain ⟨-, ⟨hr, hc⟩, -, hW⟩ := hM
  constructor
  · intro i
    have : ∑ j, W i j = ((∑ j, M i j : ℕ) : ZMod p) := by
      push_cast; exact Finset.sum_congr rfl fun j _ => (hW i j).symm
    rw [this, hr i, ZMod.natCast_self]
  · intro j
    have : ∑ i, W i j = ((∑ i, M i j : ℕ) : ZMod p) := by
      push_cast; exact Finset.sum_congr rfl fun i _ => (hW i j).symm
    rw [this, hc j, ZMod.natCast_self]

/-- `A(W) = 0` for `W ∉ V`. -/
lemma resWeight_eq_zero_of_not_InV {W : Matrix (Fin 4) (Fin 4) (ZMod p)} (hW : ¬ InV p W) :
    resWeight p W = 0 := by
  unfold resWeight
  rw [Finset.sum_eq_zero]
  intro M hM
  exact absurd (InV_of_mem_lifts hM) hW

lemma InV_sub {S W : Matrix (Fin 4) (Fin 4) (ZMod p)} (hS : InV p S) (hW : InV p W) : InV p (S - W) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp [Matrix.sub_apply, Finset.sum_sub_distrib, hS.1 i, hW.1 i]
  · simp [Matrix.sub_apply, Finset.sum_sub_distrib, hS.2 j, hW.2 j]

lemma InV_add {S W : Matrix (Fin 4) (Fin 4) (ZMod p)} (hS : InV p S) (hW : InV p W) : InV p (S + W) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp [Matrix.add_apply, Finset.sum_add_distrib, hS.1 i, hW.1 i]
  · simp [Matrix.add_apply, Finset.sum_add_distrib, hS.2 j, hW.2 j]

/-- Lemma 6.1 in convolution form: `∑_W A(W) A(S - W) = 0` for every matrix `S`. -/
lemma SquareZero.sum_eq_zero [Fact p.Prime] (h : SquareZero p) (S : Matrix (Fin 4) (Fin 4) (ZMod p)) :
    ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), resWeight p W * resWeight p (S - W) = 0 := by
  by_cases hS : InV p S
  · rw [← h S hS]
    refine Finset.sum_congr rfl fun W _ => ?_
    split_ifs with hW
    · rfl
    · rw [resWeight_eq_zero_of_not_InV hW, zero_mul]
  · refine Finset.sum_eq_zero fun W _ => ?_
    by_cases hW : InV p W
    · have : ¬ InV p (S - W) := fun h' => hS (by simpa using InV_add h' hW)
      rw [resWeight_eq_zero_of_not_InV this, mul_zero]
    · rw [resWeight_eq_zero_of_not_InV hW, zero_mul]


section Proof

open MvPolynomial AlonTarsiConstants Equiv

variable [hp : Fact p.Prime]

/-- The group `V' = 𝔽_p^{3×3}`, written multiplicatively. -/
abbrev Gam (p : ℕ) := Multiplicative (Matrix (Fin 3) (Fin 3) (ZMod p))

/-- The upper left `3 × 3` block of a `4 × 4` matrix. -/
def blk3 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 3) (Fin 3) R :=
  fun k l => M k.castSucc l.castSucc

/-- The matrix unit of the position `w` in the upper left block (zero for the last row and column). -/
def unitBlk (p : ℕ) (w : Fin 4 × Fin 4) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun a b => if a.castSucc = w.1 ∧ b.castSucc = w.2 then 1 else 0

/-- The reduction modulo `p` of a matrix of natural numbers. -/
def castMat (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (M i j : ZMod p)

/-- The group element `Y^M` after the specialisation. -/
def gelt (p : ℕ) (M : Matrix (Fin 4) (Fin 4) ℕ) : Gam p := Multiplicative.ofAdd (blk3 (castMat p M))

/-- The specialisation `y_kl ↦ Y_kl` (the group element of the matrix unit) for `k, l < 3` and `y_kl ↦ 1` on the last
row and column, into the integral group ring of `V'`. -/
noncomputable def spec (p : ℕ) : MvPolynomial (Fin 4 × Fin 4) ℤ →ₐ[ℤ] MonoidAlgebra ℤ (Gam p) :=
  aeval fun w => MonoidAlgebra.of ℤ (Gam p) (Multiplicative.ofAdd (unitBlk p w))

lemma sum_unitBlk (M : Matrix (Fin 4) (Fin 4) ℕ) :
    ∑ w : Fin 4 × Fin 4, M w.1 w.2 • unitBlk p w = blk3 (castMat p M) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp only [unitBlk, nsmul_eq_mul, mul_ite, mul_one, mul_zero, blk3, castMat]
  rw [Fintype.sum_prod_type]
  simp [ite_and, Finset.sum_ite_eq]

lemma spec_monomial (M : Matrix (Fin 4) (Fin 4) ℕ) (c : ℤ) :
    spec p (monomial (expOf M) c) = MonoidAlgebra.single (gelt p M) c := by
  rw [spec, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [expOf_apply, ← map_pow, ← map_prod, ← ofAdd_nsmul, ← ofAdd_sum, sum_unitBlk]
  rw [MonoidAlgebra.of_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MonoidAlgebra.smul_single']
  simp [gelt]

/-- The group elements of the matrix units of `V'`. -/
def Y3 (p : ℕ) : Matrix (Fin 3) (Fin 3) (Gam p) :=
  fun k l => Multiplicative.ofAdd (unitBlk p (k.castSucc, l.castSucc))

/-- `det_3(X)` for the `3 × 3` matrix `X = (Y_kl - 1)` over the integral group ring of `V'`. -/
noncomputable def det3 (p : ℕ) : MonoidAlgebra ℤ (Gam p) :=
  (Matrix.of fun k l => (MonoidAlgebra.of ℤ (Gam p) (Y3 p k l) - 1 : MonoidAlgebra ℤ (Gam p))).det

lemma unitBlk_last_left (l : Fin 4) : unitBlk p (Fin.last 3, l) = 0 := by
  ext a b
  simp only [unitBlk, Matrix.zero_apply]
  rw [if_neg]
  rintro ⟨h, -⟩
  exact Fin.castSucc_ne_last a h

lemma unitBlk_last_right (k : Fin 4) : unitBlk p (k, Fin.last 3) = 0 := by
  ext a b
  simp only [unitBlk, Matrix.zero_apply]
  rw [if_neg]
  rintro ⟨-, h⟩
  exact Fin.castSucc_ne_last b h

/-- After the specialisation, `det(Y)` becomes `det_3(Y_kl - 1)` (Schur complement at the corner). -/
lemma spec_det : spec p (detX 4) = det3 p := by
  rw [detX, AlgHom.map_det]
  set N := (spec p).mapMatrix (Matrix.mvPolynomialX (Fin 4) (Fin 4) ℤ) with hN0
  let e : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_submatrix_equiv_self e N]
  have e1 : ∀ k : Fin 3, e (Sum.inl k) = k.castSucc := fun _ => rfl
  have e2 : e (Sum.inr 0) = Fin.last 3 := rfl
  have hN : N.submatrix e e =
      Matrix.fromBlocks (Matrix.of fun k l => MonoidAlgebra.of ℤ (Gam p) (Y3 p k l)) (Matrix.of fun _ _ => 1)
        (Matrix.of fun _ _ => 1) (1 : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ (Gam p))) := by
    refine Matrix.ext fun i j => ?_
    rcases i with k | k <;> rcases j with l | l
    · simp only [Matrix.submatrix_apply, e1, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, N, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.mvPolynomialX_apply, spec, aeval_X, Y3]
    · have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      simp only [Matrix.submatrix_apply, e1, e2, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, N, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.mvPolynomialX_apply, spec, aeval_X, unitBlk_last_right, ofAdd_zero, map_one]
    · have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [Matrix.submatrix_apply, e1, e2, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, N, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.mvPolynomialX_apply, spec, aeval_X, unitBlk_last_left, ofAdd_zero, map_one]
    · have hk : k = 0 := Subsingleton.elim _ _
      have hl : l = 0 := Subsingleton.elim _ _
      subst hk hl
      simp only [Matrix.submatrix_apply, e2, Matrix.fromBlocks_apply₂₂, N, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.mvPolynomialX_apply, spec, aeval_X, unitBlk_last_left, ofAdd_zero, map_one,
        Matrix.one_apply_eq]
  rw [hN, Matrix.det_fromBlocks_one₂₂, det3]
  congr 1
  ext k l
  simp [Matrix.mul_apply]

/-- `boxMatrices p n` consists of the matrices with entries at most `p`. -/
lemma mem_boxMatrices {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : M ∈ boxMatrices p n ↔ ∀ i j, M i j ≤ p := by
  constructor
  · intro h i j
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    exact Nat.lt_succ_iff.mp (f i j).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (h i j)⟩, Finset.mem_univ _, rfl⟩

lemma expOf_injective {n : ℕ} : Function.Injective (expOf : Matrix (Fin n) (Fin n) ℕ → _) := by
  intro M N h
  ext i j
  exact DFunLike.congr_fun h (i, j)

/-- `det(Y)^p` is the sum of `a(M) Y^M` over the matrices with entries at most `p`. -/
lemma detX_pow_eq_box (n : ℕ) :
    detX n ^ p = ∑ M ∈ boxMatrices p n, monomial (expOf M) (aCoeff p M) := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ M ∈ boxMatrices p n, expOf M = m
  · obtain ⟨M0, hM0, rfl⟩ := hm
    rw [Finset.sum_eq_single M0]
    · rw [if_pos rfl]; rfl
    · intro M _ hne
      rw [if_neg (fun h => hne (expOf_injective h))]
    · intro h; exact absurd hM0 h
  · rw [Finset.sum_eq_zero (fun M hM => if_neg (fun h => hm ⟨M, hM, h⟩))]
    by_contra hne
    apply hm
    refine ⟨fun i j => m (i, j), (mem_boxMatrices _).mpr fun i j => ?_, by ext w; rfl⟩
    have hrow := coeff_detX_pow_rowSum hne i
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => m (i, j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- `a(M) = 0` unless all row and column sums of `M` are `p`. -/
lemma aCoeff_eq_zero_of_not_regular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h : ¬ ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)) : aCoeff p M = 0 := by
  by_contra hne
  apply h
  exact ⟨fun i => coeff_detX_pow_rowSum hne i, fun j => coeff_detX_pow_colSum hne j⟩

/-- The matrix `p P_σ` with the entries `p` at the positions `(i, σ i)`. -/
def permScale (p : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ := fun i j => if σ i = j then p else 0

lemma permScale_injective {n : ℕ} : Function.Injective (permScale p : Perm (Fin n) → _) := by
  intro σ τ h
  ext i
  have h' := congr_fun (congr_fun h i) (σ i)
  simp only [permScale, if_true] at h'
  by_contra hne
  rw [if_neg (fun h => hne (by rw [h]))] at h'
  exact hp.out.ne_zero h'

open scoped Classical in
lemma filter_permScale {n : ℕ} :
    (boxMatrices p n).filter (IsPermScale p) = Finset.univ.image (permScale p) := by
  classical
  ext M
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_boxMatrices]
  constructor
  · rintro ⟨-, σ, hσ⟩
    exact ⟨σ, by ext i j; rw [hσ]; rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨fun i j => ?_, σ, fun i j => rfl⟩
    simp only [permScale]
    split_ifs <;> simp

/-- `∑_σ sgn σ = 0` for the permutations of four elements (the determinant of the all-ones matrix). -/
lemma sum_sgn_four : ∑ σ : Perm (Fin 4), sgn σ = 0 := by
  have h := Matrix.det_zero_of_row_eq (M := (Matrix.of fun _ _ => (1 : ℤ) : Matrix (Fin 4) (Fin 4) ℤ))
    (i := 0) (j := 1) (by decide) rfl
  rw [Matrix.det_apply] at h
  simpa [sgn, Units.smul_def] using h

lemma gelt_permScale (σ : Perm (Fin 4)) : gelt p (permScale p σ) = 1 := by
  have : blk3 (castMat p (permScale p σ)) = 0 := by
    ext k l
    simp only [blk3, castMat, permScale, Matrix.zero_apply]
    split_ifs <;> simp
  rw [gelt, this, ofAdd_zero]

/-- A matrix of `V` is determined by its upper left `3 × 3` block. -/
lemma InV_ext {W₁ W₂ : Matrix (Fin 4) (Fin 4) (ZMod p)} (h₁ : InV p W₁) (h₂ : InV p W₂)
    (h : blk3 W₁ = blk3 W₂) : W₁ = W₂ := by
  have row : ∀ W : Matrix (Fin 4) (Fin 4) (ZMod p), InV p W → ∀ i,
      W i (Fin.last 3) = -∑ l : Fin 3, W i l.castSucc := by
    intro W hW i
    have := hW.1 i
    rw [Fin.sum_univ_castSucc] at this
    exact eq_neg_of_add_eq_zero_right this
  have col : ∀ W : Matrix (Fin 4) (Fin 4) (ZMod p), InV p W → ∀ j,
      W (Fin.last 3) j = -∑ k : Fin 3, W k.castSucc j := by
    intro W hW j
    have := hW.2 j
    rw [Fin.sum_univ_castSucc] at this
    exact eq_neg_of_add_eq_zero_right this
  have hb : ∀ k l : Fin 3, W₁ k.castSucc l.castSucc = W₂ k.castSucc l.castSucc :=
    fun k l => congr_fun (congr_fun h k) l
  have hr : ∀ (k : Fin 3) (j : Fin 4), W₁ k.castSucc j = W₂ k.castSucc j := by
    intro k j
    refine Fin.lastCases ?_ (fun l => hb k l) j
    rw [row W₁ h₁, row W₂ h₂]
    simp only [hb]
  ext i j
  refine Fin.lastCases ?_ (fun k => hr k j) i
  rw [col W₁ h₁, col W₂ h₂]
  simp only [hr]

/-- An integral group ring element killed by a nonzero integer is zero. -/
lemma eq_zero_of_natCast_mul {G : Type*} [Monoid G] {n : ℕ} (hn : n ≠ 0) {x : MonoidAlgebra ℤ G}
    (h : (n : MonoidAlgebra ℤ G) * x = 0) : x = 0 := by
  rw [← MonoidAlgebra.coeff_inj]
  ext g
  have := congr_arg (fun y : MonoidAlgebra ℤ G => y.coeff g) h
  simp only [MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_single_one_mul, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at this
  simpa [hn] using this

lemma single_sum' {G R ι : Type*} [Monoid G] [Semiring R] (s : Finset ι) (g : G) (f : ι → R) :
    MonoidAlgebra.single g (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single g (f i) :=
  map_sum (MonoidAlgebra.singleAddHom g) f s

open scoped Classical in
/-- The lifts of `W` are the regular matrices with entries at most `p`, not of the form `p P`, reducing to `W`. -/
lemma lifts_eq_filter (W : Matrix (Fin 4) (Fin 4) (ZMod p)) :
    lifts p W = ((boxMatrices p 4).filter fun M =>
      ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p) ∧ ¬ IsPermScale p M).filter fun M => castMat p M = W := by
  ext M
  simp only [lifts, Finset.mem_filter, and_assoc]
  rw [show castMat p M = W ↔ ∀ i j, (M i j : ZMod p) = W i j from
    ⟨fun h i j => by rw [← h]; rfl, fun h => by ext i j; exact h i j⟩]

open scoped Classical in
/-- **Lemma 6.1**, from the bound `p^3 ∣ det_3(Y_kl - 1)^(2p)` in the integral group ring of `V'` (the case `n = 3`,
`s = 2p` of Proposition 2.4). -/
theorem square_zero_of (hodd : p ≠ 2)
    (hgr : ∃ Z : MonoidAlgebra ℤ (Gam p), det3 p ^ (2 * p) = (p : MonoidAlgebra ℤ (Gam p)) ^ 3 * Z) :
    SquareZero p := by
  set R := MonoidAlgebra ℤ (Gam p)
  set L := (boxMatrices p 4).filter fun M =>
    ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p) ∧ ¬ IsPermScale p M with hL
  set Z0 : R := ∑ M ∈ L, MonoidAlgebra.single (gelt p M) (aCoeff p M / p) with hZ0
  -- Step 1: `det_3^p = p Z0`.
  have h1 : det3 p ^ p = (p : R) * Z0 := by
    rw [← spec_det, ← map_pow, detX_pow_eq_box, map_sum]
    simp_rw [spec_monomial]
    rw [← Finset.sum_filter_add_sum_filter_not _ (IsPermScale p)]
    have hpP : ∑ M ∈ (boxMatrices p 4).filter (IsPermScale p),
        MonoidAlgebra.single (gelt p M) (aCoeff p M) = 0 := by
      rw [filter_permScale, Finset.sum_image (fun σ _ τ _ h => permScale_injective h)]
      have e : ∀ σ : Perm (Fin 4), MonoidAlgebra.single (gelt p (permScale p σ)) (aCoeff p (permScale p σ)) =
          MonoidAlgebra.single (1 : Gam p) (sgn σ) := fun σ => by
        rw [gelt_permScale, aCoeff_permScale hodd σ (permScale p σ) (fun i j => rfl)]
      rw [Finset.sum_congr rfl (fun σ _ => e σ), ← single_sum', sum_sgn_four, MonoidAlgebra.single_zero]
    rw [hpP, zero_add, ← Finset.sum_filter_add_sum_filter_not _
      (fun M => (∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)]
    have hnr : ∑ M ∈ ((boxMatrices p 4).filter fun M => ¬ IsPermScale p M).filter
        (fun M => ¬ ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)),
        MonoidAlgebra.single (gelt p M) (aCoeff p M) = 0 := by
      refine Finset.sum_eq_zero fun M hM => ?_
      rw [aCoeff_eq_zero_of_not_regular M (Finset.mem_filter.mp hM).2, MonoidAlgebra.single_zero]
    rw [hnr, add_zero, Finset.filter_filter, hZ0, Finset.mul_sum]
    refine Finset.sum_congr (by ext M; simp only [Finset.mem_filter, hL]; tauto) fun M hM => ?_
    have hM' : ¬ IsPermScale p M := (Finset.mem_filter.mp hM).2.2
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul,
      Int.mul_ediv_cancel' (p_dvd_aCoeff M hM')]
  -- Step 2: `Z0^2 = p Z3`.
  obtain ⟨Z3, hZ3⟩ := hgr
  have h2 : Z0 ^ 2 = (p : R) * Z3 := by
    have e : ((p ^ 2 : ℕ) : R) * (Z0 ^ 2 - (p : R) * Z3) = 0 := by
      have : det3 p ^ (2 * p) = ((p : R) * Z0) ^ 2 := by rw [pow_mul', h1]
      rw [this] at hZ3
      push_cast
      linear_combination hZ3
    exact sub_eq_zero.mp (eq_zero_of_natCast_mul (pow_ne_zero 2 hp.out.ne_zero) e)
  -- Step 3: reduction modulo `p`.
  set ρ := MonoidAlgebra.mapRingHom (Gam p) (Int.castRingHom (ZMod p))
  have h3 : ρ Z0 ^ 2 = 0 := by
    rw [← map_pow, h2, map_mul, map_natCast, MonoidAlgebra.natCast_def, ZMod.natCast_self,
      MonoidAlgebra.single_zero, zero_mul]
  -- Step 4: `ρ Z0 = ∑_W A(W) Y^W`.
  set β : Matrix (Fin 4) (Fin 4) (ZMod p) → Gam p := fun W => Multiplicative.ofAdd (blk3 W)
  have h4 : ρ Z0 = ∑ W : Matrix (Fin 4) (Fin 4) (ZMod p), MonoidAlgebra.single (β W) (resWeight p W) := by
    rw [hZ0, map_sum]
    simp only [ρ, MonoidAlgebra.coe_mapRingHom, MonoidAlgebra.map_single]
    rw [← Finset.sum_fiberwise L (fun M => castMat p M)]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [resWeight, lifts_eq_filter, single_sum']
    refine Finset.sum_congr rfl fun M hM => ?_
    have hW : castMat p M = W := (Finset.mem_filter.mp hM).2
    simp only [β, gelt, hW]
    rfl
  -- Step 5: the coefficient of `Y^S` in the square.
  intro S hS
  have h5 := congr_arg (fun y : MonoidAlgebra (ZMod p) (Gam p) => y.coeff (β S)) h3
  simp only [h4, sq, Finset.sum_mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h5
  refine Eq.trans ?_ h5
  refine Finset.sum_congr rfl fun W _ => ?_
  have hβ : ∀ W' : Matrix (Fin 4) (Fin 4) (ZMod p), (β W * β W' = β S) ↔ blk3 W' = blk3 (S - W) := by
    intro W'
    simp only [β, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h; ext k l; have := congr_fun (congr_fun h k) l
      simp only [blk3, Matrix.add_apply, Matrix.sub_apply] at this ⊢; rw [← this]; ring
    · intro h; ext k l; have := congr_fun (congr_fun h k) l
      simp only [blk3, Matrix.add_apply, Matrix.sub_apply] at this ⊢; rw [this]; ring
  split_ifs with hW
  · rw [Finset.sum_eq_single (S - W)]
    · rw [if_pos ((hβ _).mpr rfl)]
    · intro W' _ hne
      split_ifs with hc
      · have hc' := (hβ W').mp hc
        by_cases hW' : InV p W'
        · exact absurd (InV_ext hW' (InV_sub hS hW) hc') hne
        · rw [resWeight_eq_zero_of_not_InV hW', mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · symm
    refine Finset.sum_eq_zero fun W' _ => ?_
    split_ifs
    · rw [resWeight_eq_zero_of_not_InV hW, zero_mul]
    · rfl

lemma Gam_pow_p (γ : Gam p) : γ ^ p = 1 := by
  rw [← ofAdd_toAdd γ, ← ofAdd_nsmul]
  have : p • Multiplicative.toAdd γ = 0 := by
    ext i j
    simp [ZMod.natCast_self]
  rw [this, ofAdd_zero]

/-- Lemma 6.1 from the statement of Proposition 2.4. -/
theorem square_zero_of_groupRing (hodd : p ≠ 2) (hgr : GroupRingStatement p) : SquareZero p := by
  apply square_zero_of hodd
  obtain ⟨Z, hZ⟩ := hgr hp.out (Gam p) Gam_pow_p 3 (2 * p) (Y3 p)
  have hB : B p 3 (2 * p) = 3 := by
    have h2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hodd)
    rw [B_dp h2 (by norm_num)]
    rfl
  rw [hB] at hZ
  exact ⟨Z, hZ⟩

/-- **Lemma 6.1.** For an odd prime `p` and every `S ∈ V`, `∑_{W ∈ V} A(W) A(S - W) = 0`. -/
theorem square_zero (hodd : p ≠ 2) : SquareZero p := square_zero_of_groupRing hodd (groupRing p)

end Proof

end AlonTarsiFourP
