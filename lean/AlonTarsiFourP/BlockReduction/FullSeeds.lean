/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.PthPowers
import AlonTarsiFourP.CyclicForms.Product

/-!
# Full seeds give zero for reduced moment forms

If `F` is a form in the moments with all exponents less than `p` (degree at most `b` in `Y_b`), then
`eval_A(projP (F(Y(σZ)))) = 0` whenever one seed `A_e` is the full seed `𝟙` (`eval_full_zero`). Scaling the seed at
`e` by `λ`, the entry `λ𝟙` contributes `λ · aug(minor) 𝟙` to `det M` (Laplace along the row of `e`), which changes
only the moment `Y_b`, so the result has degree at most `b < p` in `λ`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix
open scoped Nat

variable {d' p : ℕ} [hp : Fact p.Prime]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

/-- The polynomial ring of the scaling variables of all positions. -/
local notation "Lam" => MvPolynomial MPos (ZMod p)

/-- All entries of a circulant have degree at most `n` in the scaling variable at `e`. -/
def DegC (e : MPos) (n : ℕ) (M : CircA p Lam) : Prop := ∀ r c, degreeOf e (M.1 r c) ≤ n

lemma DegC_mul {e : MPos} {a b : ℕ} {M N : CircA p Lam} (hM : DegC e a M) (hN : DegC e b N) :
    DegC e (a + b) (M * N) := by
  intro r c
  rw [Subring.coe_mul, Matrix.mul_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => ?_)
  exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hM r s) (hN s c))

lemma DegC_one (e : MPos) : DegC e 0 (1 : CircA p Lam) := by
  intro r c
  rw [OneMemClass.coe_one, Matrix.one_apply]
  split_ifs <;> simp

lemma DegC_prod {e : MPos} {ι : Type*} (s : Finset ι) (M : ι → CircA p Lam) (h : ∀ i ∈ s, DegC e 0 (M i)) :
    DegC e 0 (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegC_one e
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using DegC_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma DegC_sum {e : MPos} {n : ℕ} {ι : Type*} (s : Finset ι) (M : ι → CircA p Lam) (h : ∀ i ∈ s, DegC e n (M i)) :
    DegC e n (∑ i ∈ s, M i) := by
  intro r c
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => h i hi r c)

lemma DegC_intCast_mul {e : MPos} {n : ℕ} (z : ℤ) {M : CircA p Lam} (h : DegC e n M) :
    DegC e n ((z : CircA p Lam) * M) := by
  intro r c
  rw [Subring.coe_mul, show ((z : CircA p Lam) : Matrix (Fin p) (Fin p) Lam) = Matrix.diagonal (fun _ => (z : Lam)) from by
    rw [Matrix.diagonal_intCast]; exact map_intCast (circSub p Lam).subtype _, Matrix.diagonal_mul]
  rw [← map_intCast (C : ZMod p →+* Lam)]
  exact (degreeOf_C_mul_le _ _ _).trans (h r c)

lemma DegC_det {e : MPos} {m : ℕ} (M : Matrix (Fin m) (Fin m) (CircA p Lam)) (h : ∀ i j, DegC e 0 (M i j)) :
    DegC e 0 M.det := by
  rw [Matrix.det_apply]
  refine DegC_sum _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact DegC_intCast_mul _ (DegC_prod _ _ fun i _ => h _ _)

lemma projP_congr {β K : Type*} [Fintype β] [DecidableEq β] [CommRing K] {W W' : β → Prop} [DecidablePred W]
    [DecidablePred W'] (h : ∀ e, W e ↔ W' e) (P : MvPolynomial (β × Fin p) K) : projP W P = projP W' P := by
  ext m; rw [coeff_projP, coeff_projP]; simp only [h]

/-- The evaluation at `A` with every seed scaled by its own variable. -/
noncomputable def psiA (A : MPos → Finset (Fin p)) : SeedQ d' p →ₐ[ZMod p] Lam :=
  psiT (some : MPos → Option MPos) A

lemma eval_projP_eq_coeff (A : MPos → Finset (Fin p)) (P : SeedQ d' p) :
    eval (seedPtB A) (projP (fun _ => True) P) = (psiA A P).coeff (constP MPos p) := by
  rw [psiA, coeff_psiT (some : MPos → Option MPos) (fun g => ⟨g, rfl, fun e h => Option.some_injective _ h⟩)]
  congr 1
  exact projP_congr (fun e => by simp) P

lemma sum_fin_pow {i : ℕ} (hi : i < p - 1) : ∑ t : Fin p, (((t : ℕ) : ZMod p)) ^ i = 0 := by
  have hbij : Function.Bijective (fun t : Fin p => ((t : ℕ) : ZMod p)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by rw [ZMod.card, Fintype.card_fin]⟩
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  rw [Fintype.sum_bijective _ hbij (fun t => (((t : ℕ) : ZMod p)) ^ i) (fun x => x ^ i) (fun _ => rfl)]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; exact hi)

lemma psiA_X (A : MPos → Finset (Fin p)) (v : MPos × Fin p) :
    psiA A (X v : SeedQ d' p) = if v.2 ∈ A v.1 then X v.1 else 0 := by
  simp [psiA, psiT]

lemma psiA_sigmaZ (A : MPos → Finset (Fin p)) {e : MPos} (he : A e = univ) :
    ∃ w : Lam, ∃ v : Fin p → Lam, degreeOf e w = 0 ∧ (∀ t, degreeOf e (v t) = 0) ∧
      ∀ t, psiA A (sigmaZ d' p t) = X e * w + v t := by
  classical
  set f : SeedQ d' p →+* Lam := (psiA A : SeedQ d' p →ₐ[ZMod p] Lam).toRingHom
  set N := (Zq d' p).map (circMap f)
  have hN : ∀ r j, N r j = circOf fun s => if s ∈ A (r, j) then X (r, j) else 0 := by
    intro r j
    refine Subtype.ext ?_
    ext a c
    simp only [N, Matrix.map_apply, circMap_apply, Zq, circOf_apply, f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      psiA_X]
  have hfree : ∀ r j, (r, j) ≠ e → DegC e 0 (N r j) := by
    intro r j hrj a c
    rw [hN, circOf_apply]
    split_ifs
    · rw [degreeOf_X_of_ne (Ne.symm hrj)]
    · simp
  have h1 : ∀ t, psiA A (sigmaZ d' p t) = (N.det).1 0 t := by
    intro t
    rw [sigmaZ, show (psiA A) ((Zq d' p).det.1 0 t) = (circMap f (Zq d' p).det).1 0 t from rfl, RingHom.map_det]
    rfl
  set D : Fin (d' + 1) → CircA p Lam := fun j => (N.submatrix e.1.succAbove j.succAbove).det
  have hD : ∀ j, DegC e 0 (D j) := by
    intro j
    refine DegC_det _ fun a b => hfree _ _ fun h => ?_
    exact Fin.succAbove_ne e.1 a (congrArg Prod.fst h)
  have hdet : N.det = (((-1 : ℤ) ^ ((e.1 : ℕ) + e.2) : ℤ) : CircA p Lam) * (N e.1 e.2 * D e.2) +
      ∑ j ∈ univ.erase e.2, (((-1 : ℤ) ^ ((e.1 : ℕ) + j) : ℤ) : CircA p Lam) * (N e.1 j * D j) := by
    rw [det_succ_row N e.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e.2)]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
  have hrest : DegC e 0 (∑ j ∈ univ.erase e.2, (((-1 : ℤ) ^ ((e.1 : ℕ) + j) : ℤ) : CircA p Lam) * (N e.1 j * D j)) := by
    refine DegC_sum _ _ fun j hj => DegC_intCast_mul _ ?_
    have := DegC_mul (hfree e.1 j fun h => (Finset.ne_of_mem_erase hj) (congrArg Prod.snd h)) (hD j)
    simpa using this
  set z : Lam := (((-1 : ℤ) ^ ((e.1 : ℕ) + e.2) : ℤ) : Lam)
  refine ⟨z * ∑ s, (D e.2).1 0 s, fun t => (∑ j ∈ univ.erase e.2,
      (((-1 : ℤ) ^ ((e.1 : ℕ) + j) : ℤ) : CircA p Lam) * (N e.1 j * D j)).1 0 t, ?_, fun t => ?_, fun t => ?_⟩
  · refine le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_mul_le _ _ _).trans ?_
    have hz : degreeOf e z = 0 := by
      simp only [z]; rw [← map_intCast (C : ZMod p →+* Lam), degreeOf_C]
    rw [hz, zero_add]
    exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => hD e.2 0 s)
  · exact le_antisymm (hrest 0 t) (Nat.zero_le _)
  · rw [h1, hdet]
    simp only [AddMemClass.coe_add, Matrix.add_apply]
    congr 1
    rw [Subring.coe_mul, show ((((-1 : ℤ) ^ ((e.1 : ℕ) + e.2) : ℤ) : CircA p Lam) : Matrix (Fin p) (Fin p) Lam) =
      Matrix.diagonal (fun _ => z) from by
        rw [Matrix.diagonal_intCast]; exact map_intCast (circSub p Lam).subtype _, Matrix.diagonal_mul,
      Subring.coe_mul, Matrix.mul_apply, hN, he]
    simp only [circOf_apply, Finset.mem_univ, if_true]
    rw [← Finset.mul_sum]
    have hcol : ∑ s, (D e.2).1 s t = ∑ s, (D e.2).1 0 s := by
      rw [Finset.sum_congr rfl fun s _ => circ_apply_eq (D e.2).2 s t]
      exact Fintype.sum_equiv ((Equiv.neg (Fin p)).trans (Equiv.addLeft t)) _ _ fun s => by
        simp [sub_eq_add_neg]
    rw [hcol]; ring

/-- **Full seeds give zero.** For `F` with all exponents less than `p`, `eval_A(projP ((ofMoments F)(σZ))) = 0`
if some seed of `A` is full. -/
theorem eval_full_zero {F : MvPolynomial (Fin p) (ZMod p)} (hF : ∀ m ∈ F.support, ∀ i, m i < p)
    (A : MPos → Finset (Fin p)) {e : MPos} (he : A e = univ) :
    eval (seedPtB A) (projP (fun _ => True) (psiOf (d' := d') (ofMoments p F))) = 0 := by
  classical
  rw [eval_projP_eq_coeff]
  obtain ⟨w, v, hw, hv, hσ⟩ := psiA_sigmaZ A he
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  set u : Fin p → Lam := fun i => psiA A (aeval (sigmaZ d' p) (momentY p (i : ℕ)))
  have hcomp : psiA A (psiOf (d' := d') (ofMoments p F)) = aeval u F := by
    rw [psiOf, ofMoments, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
    congr 2
    funext i
    simp only [u]
    rw [← AlgHom.comp_apply, comp_aeval]
  have hu : ∀ i : Fin p, degreeOf e (u i) ≤ if (i : ℕ) = p - 1 then 1 else 0 := by
    intro i
    have hui : u i = C (((i : ℕ)! : ZMod p)⁻¹) * (X e * w * C (∑ t : Fin p, (((t : ℕ) : ZMod p)) ^ (i : ℕ)) +
        ∑ t : Fin p, C ((((t : ℕ) : ZMod p)) ^ (i : ℕ)) * v t) := by
      simp only [u, momentY, momentX, map_mul, map_sum, aeval_C, aeval_X, algebraMap_eq]
      rw [show psiA A (C (((i : ℕ)! : ZMod p)⁻¹)) = C (((i : ℕ)! : ZMod p)⁻¹) from by simp [psiA, psiT]]
      congr 1
      simp only [hσ, map_sum, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [show psiA A (C ((((t : ℕ) : ZMod p)) ^ (i : ℕ))) = C ((((t : ℕ) : ZMod p)) ^ (i : ℕ)) from by
          simp [psiA, psiT]]
        ring
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [show psiA A (C ((((t : ℕ) : ZMod p)) ^ (i : ℕ))) = C ((((t : ℕ) : ZMod p)) ^ (i : ℕ)) from by
          simp [psiA, psiT]]
    have hrestv : degreeOf e (∑ t : Fin p, C ((((t : ℕ) : ZMod p)) ^ (i : ℕ)) * v t) = 0 := by
      refine le_antisymm ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)) (Nat.zero_le _)
      exact (degreeOf_C_mul_le _ _ _).trans (hv t).le
    split_ifs with hib
    · rw [hui]
      refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [hrestv]; omega)))
      refine (degreeOf_mul_C_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
      rw [hw, add_zero]
      rw [degreeOf_X]; split_ifs <;> simp
    · have hlt : (i : ℕ) < p - 1 := by have := i.isLt; omega
      rw [hui, sum_fin_pow hlt, map_zero, mul_zero, zero_add]
      exact (degreeOf_C_mul_le _ _ _).trans hrestv.le
  have hdeg : degreeOf e (aeval u F) ≤ p - 1 := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), algebraMap_eq]
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have hb : (⟨p - 1, by omega⟩ : Fin p) ∈ (univ : Finset (Fin p)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hb]
    have h0 : ∑ i ∈ univ.erase (⟨p - 1, by omega⟩ : Fin p), degreeOf e (u i ^ m i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => le_antisymm ((degreeOf_pow_le _ _ _).trans ?_) (Nat.zero_le _)
      have hne : (i : ℕ) ≠ p - 1 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
      have := hu i
      rw [if_neg hne] at this
      rw [Nat.le_zero.mp this, mul_zero]
    rw [h0, add_zero]
    refine (degreeOf_pow_le _ _ _).trans ?_
    have := hu ⟨p - 1, by omega⟩
    rw [if_pos rfl] at this
    have hmb := hF m hm ⟨p - 1, by omega⟩
    calc m ⟨p - 1, _⟩ * degreeOf e (u ⟨p - 1, _⟩) ≤ m ⟨p - 1, _⟩ * 1 := Nat.mul_le_mul_left _ this
      _ ≤ p - 1 := by omega
  rw [hcomp]
  by_contra hne
  have := monomial_le_degreeOf e (mem_support_iff.mpr hne)
  simp only [constP, Finsupp.coe_equivFunOnFinite_symm] at this
  omega

end AlonTarsiFourP
