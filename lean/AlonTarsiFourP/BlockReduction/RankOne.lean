/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.LowerBlockCoefficient
import AlonTarsiFourP.Basic.DegreeBounds

/-!
# The blocks of the upper part and Lemma 4.2

The upper rows are indexed by `Fin d' × Fin p` (row block, position), the columns by `(Fin d' × Fin p) ⊕ Fin p`, with
column blocks `1, …, d'` and `0`. The projection `Π` (`projB`) keeps the monomials of degree exactly `p^2` in each of the
`d'(d'+1)` blocks.

* **Lemma 4.2** (`lemma42`): if one block of an integer matrix `X` has the form `X_(r,c) = u_r w_c`, then
  `(Π F)(X) = 0`. Scaling each block by its own variable `λ_b`, `(Π F)(X)` is the coefficient of `∏_b λ_b^(p^2)`
  (`coeff_phi`); for a rank-one block, `det(X_λ ; Y)` has degree at most `1` in `λ_b` (`DegLE.det_add_C_smul`), so
  `F(X_λ)` has degree at most `N < p^2` in `λ_b`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {d' p : ℕ}

/-- The upper rows `(row block, position)`. -/
abbrev UB (d' p : ℕ) := Fin d' × Fin p

/-- The upper variables. -/
abbrev Vup (d' p : ℕ) := UB d' p × Idx (UB d' p) p

/-- The blocks `(row block, column block)`. -/
abbrev Blk (d' : ℕ) := Fin d' × Fin (d' + 1)

/-- The column block: `j+1` for the columns `(j, s)`, `0` for the last `p` columns. -/
def colBlock : Idx (UB d' p) p → Fin (d' + 1) := Sum.elim (fun c => c.1.succ) (fun _ => 0)

/-- The position of a column in its block. -/
def colPos : Idx (UB d' p) p → Fin p := Sum.elim Prod.snd id

/-- The block of an upper variable. -/
def blk (v : Vup d' p) : Blk d' := (v.1.1, colBlock v.2)

/-- The degree of a monomial in a block. -/
def bdeg (m : Vup d' p →₀ ℕ) (b : Blk d') : ℕ := ∑ v ∈ univ.filter (fun v => blk v = b), m v

/-- The projection `Π` onto the monomials of degree `p^2` in every block. -/
noncomputable def projB (P : MvPolynomial (Vup d' p) ℤ) : MvPolynomial (Vup d' p) ℤ :=
  ∑ m ∈ P.support, if ∀ b, bdeg m b = p ^ 2 then monomial m (P.coeff m) else 0

lemma coeff_projB (P : MvPolynomial (Vup d' p) ℤ) (m : Vup d' p →₀ ℕ) :
    (projB P).coeff m = if ∀ b, bdeg m b = p ^ 2 then P.coeff m else 0 := by
  classical
  rw [projB, coeff_sum]
  rw [Finset.sum_eq_single m]
  · split_ifs <;> simp
  · intro m' _ hm'
    split_ifs
    · rw [coeff_monomial, if_neg hm']
    · rfl
  · intro hm; rw [notMem_support_iff.mp hm]; split_ifs <;> simp

/-- The block-scaled point: `x_v λ_(blk v)`. -/
noncomputable def phiB (x : Vup d' p → ℤ) : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] MvPolynomial (Blk d') ℤ :=
  aeval fun v => C (x v) * X (blk v)

/-- The block degrees of a monomial. -/
noncomputable def bdegF (m : Vup d' p →₀ ℕ) : Blk d' →₀ ℕ := Finsupp.equivFunOnFinite.symm (bdeg m)

lemma phiB_monomial (x : Vup d' p → ℤ) (m : Vup d' p →₀ ℕ) (c : ℤ) :
    phiB x (monomial m c) = monomial (bdegF m) (c * ∏ v, x v ^ m v) := by
  classical
  rw [phiB, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  simp_rw [← map_pow]
  rw [← map_prod]
  rw [← Finset.prod_fiberwise univ blk (fun v => (X (blk v) : MvPolynomial (Blk d') ℤ) ^ m v)]
  have hfib : ∀ b : Blk d', ∏ v ∈ univ.filter (fun v => blk v = b), (X (blk v) : MvPolynomial (Blk d') ℤ) ^ m v =
      X b ^ bdeg m b := by
    intro b
    rw [Finset.prod_congr rfl (g := fun v => (X b : MvPolynomial (Blk d') ℤ) ^ m v) (fun v hv => by
      rw [(Finset.mem_filter.mp hv).2]), Finset.prod_pow_eq_pow_sum]
    rfl
  rw [Finset.prod_congr rfl fun b _ => hfib b, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    show algebraMap ℤ (MvPolynomial (Blk d') ℤ) c = C c from rfl, ← mul_assoc, ← C_mul]
  rfl

/-- The exponent `p^2` on every block. -/
noncomputable def expP2 (d' p : ℕ) : Blk d' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p ^ 2

lemma coeff_phiB (x : Vup d' p → ℤ) (P : MvPolynomial (Vup d' p) ℤ) :
    (phiB x P).coeff (expP2 d' p) = eval x (projB P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, projB, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [phiB_monomial, coeff_monomial]
  have hiff : bdegF m = expP2 d' p ↔ ∀ b, bdeg m b = p ^ 2 := by
    constructor
    · intro h b; have := congrArg (fun f : Blk d' →₀ ℕ => f b) h; simpa [bdegF, expP2] using this
    · intro h; ext b; simp [bdegF, expP2, h b]
  by_cases h : ∀ b, bdeg m b = p ^ 2
  · rw [if_pos (hiff.mpr h), if_pos h, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, map_zero]

/-! ### Lemma 4.2 -/

/-- A block of `x` of rank at most one: `x_v = u_r w_c` on the block `b0`. -/
def RankOneBlock (x : Vup d' p → ℤ) (b0 : Blk d') : Prop :=
  ∃ u w : Fin p → ℤ, ∀ v, blk v = b0 → x v = u v.1.2 * w (colPos v.2)

lemma degreeOf_phiB_Flow {x : Vup d' p → ℤ} {b0 : Blk d'} (hx : RankOneBlock x b0) :
    degreeOf b0 (phiB x (Flow (UB d' p) p)) ≤ Fintype.card (UB d' p) + p := by
  classical
  obtain ⟨u, w, huw⟩ := hx
  set φ := (phiB x : MvPolynomial (Vup d' p) ℤ →+* MvPolynomial (Blk d') ℤ)
  set N := Fintype.card (UB d' p) + p
  -- move `φ` inside the determinant
  have hmap : phiB x (Flow (UB d' p) p) =
      (((Zmat (UB d' p) p).map (MvPolynomial.map φ)).det ^ N).coeff (oneExp (Fin p × Idx (UB d' p) p)) := by
    rw [Flow]
    change φ _ = _
    rw [← coeff_map, map_pow, RingHom.map_det]
    rfl
  rw [hmap]
  -- the rank-one decomposition
  set A : Matrix (Idx (UB d' p) p) (Idx (UB d' p) p) (MvPolynomial (Fin p × Idx (UB d' p) p) (MvPolynomial (Blk d') ℤ)) :=
    Matrix.of fun r c => Sum.elim (fun u' => if blk (u', c) = b0 then 0 else C (C (x (u', c)) * X (blk (u', c))))
      (fun r' => X (r', c)) r
  set uu : Idx (UB d' p) p → MvPolynomial (Fin p × Idx (UB d' p) p) (MvPolynomial (Blk d') ℤ) :=
    Sum.elim (fun u' => if u'.1 = b0.1 then C (C (u u'.2)) else 0) (fun _ => 0)
  set ww : Idx (UB d' p) p → MvPolynomial (Fin p × Idx (UB d' p) p) (MvPolynomial (Blk d') ℤ) :=
    fun c => if colBlock c = b0.2 then C (C (w (colPos c))) else 0
  have hdec : (Zmat (UB d' p) p).map (MvPolynomial.map φ) =
      A + (C (X b0) : MvPolynomial (Fin p × Idx (UB d' p) p) (MvPolynomial (Blk d') ℤ)) • vecMulVec uu ww := by
    refine Matrix.ext fun r c => ?_
    rcases r with u' | r'
    · simp only [Matrix.map_apply, Zmat, Sum.elim_inl, map_C, Matrix.add_apply, Matrix.smul_apply,
        vecMulVec_apply, A, uu, ww, smul_eq_mul, Matrix.of_apply]
      by_cases hb : blk (u', c) = b0
      · have h1 : u'.1 = b0.1 := congrArg Prod.fst hb
        have h2 : colBlock c = b0.2 := congrArg Prod.snd hb
        rw [if_pos hb, if_pos h1, if_pos h2, zero_add]
        have hφ : φ (X (u', c)) = C (x (u', c)) * X (blk (u', c)) := by simp [φ, phiB]
        rw [hφ, huw _ hb, hb]
        simp only [map_mul]
        ring
      · rw [if_neg hb]
        have : (if u'.1 = b0.1 then C (C (u u'.2)) else 0) *
            (if colBlock c = b0.2 then C (C (w (colPos c))) else (0 : MvPolynomial (Fin p × Idx (UB d' p) p)
              (MvPolynomial (Blk d') ℤ))) = 0 := by
          by_cases h1 : u'.1 = b0.1
          · rw [if_pos h1, if_neg (show ¬ colBlock c = b0.2 from fun h2 => hb (Prod.ext h1 h2)), mul_zero]
          · rw [if_neg h1, zero_mul]
        rw [this, mul_zero, add_zero]
        simp [φ, phiB]
    · simp [Zmat, A, uu, vecMulVec_apply]
  rw [hdec]
  have hA : ∀ r c, DegLE b0 0 (A r c) := by
    intro r c m
    rcases r with u' | r'
    · simp only [A, Sum.elim_inl, Matrix.of_apply]
      split_ifs with hb
      · simp
      · rw [coeff_C]
        split_ifs
        · refine (degreeOf_mul_le _ _ _).trans ?_
          rw [degreeOf_C, degreeOf_X, if_neg (fun h => hb h.symm)]
        · simp
    · simp only [A, Sum.elim_inr, Matrix.of_apply]
      rw [coeff_X']
      split_ifs <;> simp
  have hu : ∀ r, DegLE b0 0 (uu r) := by
    intro r m
    rcases r with u' | r'
    · simp only [uu, Sum.elim_inl]
      split_ifs
      · rw [coeff_C]; split_ifs
        · exact (degreeOf_C _ _).le
        · simp
      · simp
    · simp [uu]
  have hw : ∀ c, DegLE b0 0 (ww c) := by
    intro c m
    simp only [ww]
    split_ifs
    · rw [coeff_C]; split_ifs
      · exact (degreeOf_C _ _).le
      · simp
    · simp
  have hdet := (DegLE.det_add_C_smul hA hu hw).pow N
  rw [mul_one] at hdet
  exact hdet _

/-- **Lemma 4.2.** If one block of `x` has rank at most one, then `(Π F)(x) = 0`. -/
theorem lemma42 (hp : d' + 1 < p) {x : Vup d' p → ℤ} {b0 : Blk d'} (hx : RankOneBlock x b0) :
    eval x (projB (Flow (UB d' p) p)) = 0 := by
  rw [← coeff_phiB]
  by_contra hne
  have hmem : expP2 d' p ∈ (phiB x (Flow (UB d' p) p)).support := MvPolynomial.mem_support_iff.mpr hne
  have h1 := monomial_le_degreeOf b0 hmem
  have h2 := degreeOf_phiB_Flow hx
  simp only [expP2, Finsupp.coe_equivFunOnFinite_symm] at h1
  have hcard : Fintype.card (UB d' p) = d' * p := by simp [UB]
  rw [hcard] at h2
  have : p ^ 2 ≤ d' * p + p := h1.trans h2
  nlinarith

end AlonTarsiFourP
