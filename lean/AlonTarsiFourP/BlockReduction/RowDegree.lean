/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.SeedProjections

/-!
# The row degree of `G(σZ)` and the evaluation of row `1`

* `sigmaZ_rowH`: every component of the seed `σZ` of `det M` has degree exactly `1` in the variables of row `1`.
* `psiOf G = G(σZ)`; for `G` homogeneous of degree `n` it has degree `n` in the variables of row `1`
  (`psiOf_rowH`), and `evS S (G(σZ)) = (-1)^n G(σ_S)` (`evS_psiOf`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {d' p : ℕ} [hp : Fact p.Prime]

/-- The weight counting the variables of row `1`. -/
def rowW (v : (Fin (d' + 1) × Fin (d' + 1)) × Fin p) : ℕ := if v.1.1 = 1 then 1 else 0

/-- All entries of a circulant are homogeneous of row degree `a`. -/
def EntH (a : ℕ) (M : CircA p (SeedQ d' p)) : Prop := ∀ r c, IsWeightedHomogeneous rowW (M.1 r c) a

lemma EntH_mul {a b : ℕ} {M N : CircA p (SeedQ d' p)} (hM : EntH a M) (hN : EntH b N) : EntH (a + b) (M * N) := by
  intro r c
  rw [Subring.coe_mul, Matrix.mul_apply]
  exact IsWeightedHomogeneous.sum (univ : Finset (Fin p)) _ (a + b) fun s _ => (hM r s).mul (hN s c)

lemma EntH_one : EntH 0 (1 : CircA p (SeedQ d' p)) := by
  intro r c
  rw [OneMemClass.coe_one, Matrix.one_apply]
  split_ifs
  · exact isWeightedHomogeneous_one (ZMod p) rowW
  · exact isWeightedHomogeneous_zero (ZMod p) rowW 0

lemma EntH_prod {ι : Type*} (s : Finset ι) (M : ι → CircA p (SeedQ d' p)) (n : ι → ℕ)
    (h : ∀ i ∈ s, EntH (n i) (M i)) : EntH (∑ i ∈ s, n i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EntH_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact EntH_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EntH_Zq (r j : Fin (d' + 1)) : EntH (if r = 1 then 1 else 0) (Zq d' p r j) := by
  intro a c
  simp only [Zq, circOf_apply]
  have := isWeightedHomogeneous_X (R := ZMod p) (rowW (d' := d') (p := p)) ((r, j), c - a)
  simpa [rowW] using this

lemma sigmaZ_rowH (t : Fin p) : IsWeightedHomogeneous rowW (sigmaZ d' p t) 1 := by
  classical
  rw [sigmaZ, Matrix.det_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine IsWeightedHomogeneous.sum univ _ 1 fun σ _ => ?_
  have hprod := EntH_prod univ (fun i => Zq d' p (σ i) i) (fun i => if σ i = 1 then 1 else 0)
    (fun i _ => EntH_Zq (σ i) i)
  have hsum : ∑ i, (if σ i = 1 then 1 else 0) = 1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.card_eq_one]
    exact ⟨σ.symm 1, by ext i; simp [Equiv.eq_symm_apply]⟩
  rw [hsum] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprod 0 t
  · rw [h, Units.neg_smul, one_smul]
    exact (hprod 0 t).neg

/-- `G(σZ)`. -/
noncomputable def psiOf (G : MvPolynomial (Fin p) (ZMod p)) : SeedQ d' p := aeval (sigmaZ d' p) G

lemma psiOf_rowH {G : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (hG : G.IsHomogeneous n) :
    IsWeightedHomogeneous rowW (psiOf (d' := d') G) n := by
  classical
  rw [psiOf, G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ n fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hdeg : ∑ i, m i = n := by
    have := hG (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [← hdeg]
  have hpr := IsWeightedHomogeneous.prod univ (fun i => sigmaZ d' p i ^ m i) (fun i => m i • 1)
    (fun i _ => (sigmaZ_rowH i).pow (m i))
  simp only [smul_eq_mul, mul_one] at hpr
  exact hpr.C_mul _

lemma aeval_neg_homog {R : Type*} [CommRing R] [Algebra (ZMod p) R] {G : MvPolynomial (Fin p) (ZMod p)} {n : ℕ}
    (hG : G.IsHomogeneous n) (v : Fin p → R) : aeval (fun i => -v i) G = (-1) ^ n * aeval v G := by
  classical
  rw [G.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hdeg : ∑ i, m i = n := by
    have := hG (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  simp only [neg_pow (v _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem evS_psiOf (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) {G : MvPolynomial (Fin p) (ZMod p)} {n : ℕ}
    (hG : G.IsHomogeneous n) : evS hd S (psiOf G) = (-1) ^ n * aeval (sigmaS S) G := by
  rw [psiOf, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [evS_sigmaZ]
  exact aeval_neg_homog hG _

lemma psiOf_row {G : MvPolynomial (Fin p) (ZMod p)} {n : ℕ} (hG : G.IsHomogeneous n) :
    ∀ m ∈ (psiOf (d' := d') G).support, ∑ j, ∑ t, m ((1, j), t) = n := by
  classical
  intro m hm
  have h := psiOf_rowH (d' := d') hG (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [rowW, smul_eq_mul, mul_ite, mul_one, mul_zero]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [eq_comm, Finset.sum_eq_single (1 : Fin (d' + 1))]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-! ### The evaluation of row `1` and the arrays -/

/-- The scaling of the positions outside row `1`. -/
def thetaX (hd : 1 ≤ d') (e : Fin (d' + 1) × Fin (d' + 1)) : Option (Blk d') :=
  if e.1 = 1 then none else some (xrowInv hd e.1, e.2)

lemma thetaX_bij (hd : 1 ≤ d') (b : Blk d') : ∃! e, thetaX hd e = some b := by
  refine ⟨((1 : Fin (d' + 1)).succAbove b.1, b.2), ?_, ?_⟩
  · simp [thetaX, succAbove_one_ne hd, xrowInv_succAbove_one]
  · rintro ⟨r, j⟩ h
    simp only [thetaX] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    rw [← h]
    simp only [succAbove_one_xrowInv hd hr]

/-- The array of a binary row `S` (row `1`) and upper seeds `x`. -/
def arrQ (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (x : Blk d' → Finset (Fin p))
    (e : Fin (d' + 1) × Fin (d' + 1)) : Finset (Fin p) :=
  if e.1 = 1 then univ.filter (fun t => idxOf e.2 t ∈ S) else x (xrowInv hd e.1, e.2)

lemma projSeed_eq_projP (Q : SeedP d' p) :
    projSeed p Q = projP (fun e : Blk d' => (some e : Option (Blk d')) ≠ none) Q := by
  ext m
  rw [coeff_projSeed, coeff_projP]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const]
  rfl

lemma psiT_evS (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (x : Blk d' → Finset (Fin p)) :
    (psiT (some : Blk d' → Option (Blk d')) x).comp (evS hd S) = psiT (thetaX hd) (arrQ hd S x) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨r, j⟩, t⟩
  by_cases hr : r = 1
  · subst hr
    simp only [AlgHom.comp_apply, evS_X_row1, psiT, aeval_X, arrQ, thetaX, if_true, Finset.mem_filter,
      Finset.mem_univ, true_and, Option.elim]
    split_ifs <;> simp
  · simp only [AlgHom.comp_apply, evS_X_ne hd S hr, psiT, aeval_X, arrQ, thetaX, hr, if_false, Option.elim]

theorem eval_projSeed_evS (hd : 1 ≤ d') (S : Finset (Idx (UB d' p) p)) (x : Blk d' → Finset (Fin p))
    (P : SeedQ d' p) :
    eval (seedPt x) (projSeed p (evS hd S P)) =
      eval (seedPtB (arrQ hd S x)) (projP (fun e => thetaX hd e ≠ none) P) := by
  rw [projSeed_eq_projP, show (seedPt x : Blk d' × Fin p → ZMod p) = seedPtB x from rfl,
    ← coeff_psiT (some : Blk d' → Option (Blk d')) (fun g => ⟨g, rfl, fun e h => Option.some_injective _ h⟩),
    ← AlgHom.comp_apply, psiT_evS, coeff_psiT _ (thetaX_bij hd)]

end AlonTarsiFourP
