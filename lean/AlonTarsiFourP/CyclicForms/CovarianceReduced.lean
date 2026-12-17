/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocks

/-!
# Lemma 3.1, first step: `𝒢(Y C(l)) = det(C(l))^s 𝒢(Y)` on the reduced exponents of `Y`

The variables are `Y_(a, i)` (as `Y_(a, ((), i))` of the block row of `CyclicForms/PhiInert.lean` with one block) and a seed `l`
of inert variables. The substitution `σ : W_ik ↦ ∑_j Y_ij l_(k-j)` is `W ↦ Y C(l)` (`sigma31_detX`:
`σ(det W) = det(Y) det(C(l))`), and it has the divided power property for the `Y`-variables. By `claimA_gen`,
modulo `p` and on every exponent `N` whose `Y`-part has entries `< p`, `σ(𝒢_s)` agrees with `𝒢_s(Y) det(C(l))^s`
(`claim31`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff Divided)

variable {p : ℕ} [hp : Fact p.Prime]

/-- The variables of Lemma 3.1: `Y_(a, ((), i))` and the seed `l`. -/
abbrev V31 (p : ℕ) := GV p Unit (Fin p)

/-- The variable `Y_(a, i)`. -/
def yv (w : Fin p × Fin p) : V31 p := Sum.inl (w.1, ((), w.2))

lemma yv_injective : Function.Injective (yv (p := p)) := by
  intro a b h
  simp only [yv, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

variable (p) in
/-- The `Y`-variables. -/
noncomputable def S31 : Finset (V31 p) := (univ : Finset (Fin p × Fin p)).map ⟨yv, yv_injective⟩

variable (p) in
/-- `W_ik ↦ ∑_j Y_ij l_(k-j)` over `ℤ`, that is `W ↦ Y C(l)`. -/
noncomputable def sigma31 : MvPolynomial (Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial (V31 p) ℤ :=
  aeval fun w => ∑ j : Fin p, X (yv (w.1, j)) * X (Sum.inr (w.2 - j))

variable (p) in
/-- `det C(l)` over `ℤ`. -/
noncomputable def detCl : MvPolynomial (Fin p) ℤ := (Matrix.of fun j k : Fin p => (X (k - j) : MvPolynomial (Fin p) ℤ)).det

lemma sigma31_X (w : Fin p × Fin p) :
    sigma31 p (X w) = ∑ j : Fin p, X (yv (w.1, j)) * X (Sum.inr (w.2 - j)) := by
  simp [sigma31]

lemma sigma31_detX : sigma31 p (detX p) = rename yv (detX p) * rename Sum.inr (detCl p) := by
  rw [AlonTarsiConstants.detX, detCl, AlgHom.map_det, AlgHom.map_det, AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, Matrix.of_apply, rename_X,
    sigma31_X]

lemma divided_sigma31 (w : Fin p × Fin p) (n : ℕ) : Divided (S31 p) (n ! : ℤ) (sigma31 p (X w) ^ n) := by
  rw [sigma31_X]
  exact divided_linear_pow univ (fun j => yv (w.1, j)) (fun j _ => mem_map_of_mem _ (mem_univ _))
    (fun j => X (Sum.inr (w.2 - j))) n

/-- The `Y`-part of an exponent. -/
noncomputable def NY (N : V31 p →₀ ℕ) : Fin p × Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm fun w => N (yv w)

/-- The embedding of the pairs into the block row. -/
def eY (w : Fin p × Fin p) : Fin p × (Unit × Fin p) := (w.1, ((), w.2))

lemma eY_injective : Function.Injective (eY (p := p)) := by
  intro a b h
  simp only [eY, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

lemma partL_eq_mapDomain (N : V31 p →₀ ℕ) : partL N = Finsupp.mapDomain eY (NY N) := by
  ext ⟨a, u, i⟩
  rw [show (a, (u, i)) = eY (a, i) from rfl, Finsupp.mapDomain_apply_of_injective eY_injective]
  rfl

lemma coeff_rename_yv_mul {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin p × Fin p) R) (Q : MvPolynomial (Fin p) R)
    (N : V31 p →₀ ℕ) :
    (rename yv F * rename Sum.inr Q).coeff N = F.coeff (NY N) * Q.coeff (partR N) := by
  have : rename (yv (p := p)) F = rename Sum.inl (rename eY F) := by rw [rename_rename]; rfl
  rw [this, coeff_rename_inl_mul_inr', partL_eq_mapDomain, coeff_rename_mapDomain _ eY_injective]

lemma prod_S31 (N : V31 p →₀ ℕ) : ∏ v ∈ S31 p, ((N v)! : ℤ) = ∏ w, ((NY N w)! : ℤ) := by
  rw [S31, prod_map]; rfl

/-- **`σ(𝒢_s) = 𝒢_s(Y) det(C(l))^s`** on every exponent whose `Y`-part has entries `< p`, for `s ≤ bp`. -/
theorem claim31 {s : ℕ} (hs : s ≤ (p - 1) * p) (N : V31 p →₀ ℕ) (hN : ∀ w, N (yv w) < p) :
    (substP (sigma31 p).toRingHom (Gform p s)).coeff N =
      (rename yv (Gform p s) * rename Sum.inr (MvPolynomial.map (Int.castRingHom (ZMod p)) (detCl p) ^ s)).coeff N := by
  classical
  obtain ⟨-, h2⟩ := claimA_gen hs (sigma31 p).toRingHom (S31 p) (fun w n => divided_sigma31 w n) N
  have hred : NY N ∈ redExps p := mem_redExps.2 fun w => hN w
  have hunit : (((∏ v ∈ S31 p, ((N v)! : ℤ) : ℤ)) : ZMod p) ≠ 0 := by
    rw [prod_S31, Int.cast_prod]
    simp only [Int.cast_natCast]
    exact prod_factorial_ne_zero hred
  apply mul_left_cancel₀ hunit
  rw [h2]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_pow, sigma31_detX, mul_pow, ← map_pow, ← map_pow, coeff_rename_yv_mul, prod_S31, ← mul_assoc,
    ← G_tabOf, coeff_rename_yv_mul, ← map_pow, MvPolynomial.coeff_map, coeff_Gform _ hred]
  obtain ⟨t, ht⟩ := pow_B_dvd_G (p := p) s (tabOf (NY N))
  rw [ht, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), gN, ht,
    Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))]
  have hne : (∏ w, (((NY N w)! : ℕ) : ZMod p)) ≠ 0 := prod_factorial_ne_zero hred
  push_cast
  field_simp
  rfl

end AlonTarsiFourP
