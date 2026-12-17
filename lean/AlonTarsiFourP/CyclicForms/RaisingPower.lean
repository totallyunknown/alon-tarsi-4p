/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Raising

/-!
# Powers of the raising operator (equation (3.5)) and Corollary 3.14

* `det_binom_recursion`: for `D(l) = det(binom(l_i - 1, j))` (`chDet`) and `l_i ≥ 1`,
  `∑_i (1 - l_i) D(l - e_i) = -(∑_i l_i - d - binom(d, 2)) D(l)`. It comes from the falling-factorial form
  `det((x_i)_j) = (∏_j j!) D` and the identity `∑_i x_i det((x - e_i)_j) = (∑_i x_i - ∑_j j) det((x_i)_j)`, whose proof
  uses `x (x-1)_j = (x)_(j+1) = (x)_j (x - j)` and the Jacobi-type identity
  `∑_i det(M with row i scaled by c) = (∑_j c_j) det M` (`sum_det_updateRow_mul`).
* `raisingT_iterate_Pprod` (**equation (3.5)**): `R^k 𝒫_l = (-1)^k k! D(l) Π` for `∑_i l_i = q + k`.
* `raisingT_top` (**Corollary 3.14** for `Π`): `R Π = 0`.

This replaces the paper's count of the allocations of the `k` steps by an induction on `k` with the determinant
recursion.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix
open scoped Nat

/-! ## Determinant identities -/

section Det

variable {R : Type*} [CommRing R]

/-- `∑_i det(M with row i multiplied entrywise by c) = (∑_j c_j) det M`. -/
lemma sum_det_updateRow_mul {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (c : Fin d → R) :
    ∑ i, (M.updateRow i (fun j => c j * M i j)).det = (∑ j, c j) * M.det := by
  classical
  simp only [det_apply']
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ i, ∏ k, (M.updateRow i (fun j => c j * M i j)) (σ k) k = c (σ.symm i) * ∏ k, M (σ k) k := by
    intro i
    have : ∀ k, (M.updateRow i (fun j => c j * M i j)) (σ k) k = (if σ k = i then c k else 1) * M (σ k) k := by
      intro k
      by_cases hk : σ k = i
      · rw [hk, updateRow_self, if_pos rfl]
      · rw [updateRow_ne hk, if_neg hk, one_mul]
    rw [prod_congr rfl fun k _ => this k, prod_mul_distrib]
    congr 1
    rw [prod_eq_single (σ.symm i)]
    · simp
    · intro k _ hk; rw [if_neg]; intro h; apply hk; rw [← h]; simp
    · simp
  simp only [h, Units.smul_def, zsmul_eq_mul]
  rw [← mul_sum, ← sum_mul, Equiv.sum_comp σ.symm c]
  ring

end Det

variable {p : ℕ} [hp : Fact p.Prime]

/-- The falling-factorial matrix `((x_i)_j)`. -/
def ffMat {d : ℕ} (x : Fin d → ℕ) : Matrix (Fin d) (Fin d) (ZMod p) :=
  Matrix.of fun i j => (((x i).descFactorial j : ℕ) : ZMod p)

/-- `D(l) = det(binom(l_i - 1, j))`. -/
noncomputable def chDet (p : ℕ) {d : ℕ} (l : Fin d → ℕ) : ZMod p :=
  (Matrix.of fun i j : Fin d => (((l i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det

lemma descFactorial_succ_cast (x j : ℕ) :
    ((x.descFactorial (j + 1) : ℕ) : ZMod p) = ((x.descFactorial j : ℕ) : ZMod p) * ((x : ZMod p) - j) := by
  rw [Nat.descFactorial_succ]
  by_cases h : j ≤ x
  · push_cast [Nat.cast_sub h]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

lemma ffMat_update_row {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    ((x i : ZMod p)) • (ffMat (p := p) (Function.update x i (x i - 1))) i =
      fun j : Fin d => (x i : ZMod p) * (ffMat (p := p) x) i j - ((j : ℕ) : ZMod p) * (ffMat (p := p) x) i j := by
  funext j
  simp only [ffMat, of_apply, Function.update_self, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (x i) with h0 | hpos
  · rw [h0]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [hj]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hj]; simp
  · have h1 := Nat.succ_descFactorial_succ (x i - 1) j
    rw [Nat.sub_add_cancel hpos] at h1
    have h2 := congrArg (fun n : ℕ => (n : ZMod p)) h1
    push_cast at h2
    rw [← h2, descFactorial_succ_cast]
    ring

/-- `∑_i x_i det((x - e_i)_j) = (∑_i x_i - ∑_j j) det((x_i)_j)`. -/
lemma ff_recursion {d : ℕ} (x : Fin d → ℕ) :
    ∑ i, (x i : ZMod p) * (ffMat (p := p) (Function.update x i (x i - 1))).det =
      (∑ i, (x i : ZMod p) - ∑ j : Fin d, ((j : ℕ) : ZMod p)) * (ffMat (p := p) x).det := by
  classical
  have hrow : ∀ i, (ffMat (p := p) (Function.update x i (x i - 1))) =
      (ffMat (p := p) x).updateRow i ((ffMat (p := p) (Function.update x i (x i - 1))) i) := by
    intro i
    ext a b
    by_cases ha : a = i
    · subst ha; simp
    · rw [updateRow_ne ha]; simp [ffMat, Function.update_of_ne ha]
  have h1 : ∀ i, (x i : ZMod p) * (ffMat (p := p) (Function.update x i (x i - 1))).det =
      (x i : ZMod p) * (ffMat (p := p) x).det -
        ((ffMat (p := p) x).updateRow i (fun j : Fin d => ((j : ℕ) : ZMod p) * (ffMat (p := p) x) i j)).det := by
    intro i
    rw [hrow i, ← det_updateRow_smul, ffMat_update_row]
    have : (fun j : Fin d => (x i : ZMod p) * (ffMat (p := p) x) i j - ((j : ℕ) : ZMod p) * (ffMat (p := p) x) i j) =
        (x i : ZMod p) • (ffMat (p := p) x) i + (-1 : ZMod p) • (fun j : Fin d => ((j : ℕ) : ZMod p) * (ffMat (p := p) x) i j) := by
      funext j; simp; ring
    rw [this, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, updateRow_eq_self]
    ring
  simp only [h1, sum_sub_distrib, ← sum_mul]
  rw [sum_det_updateRow_mul]
  ring

lemma factorial_ne_zero_zmod {j : ℕ} (hj : j < p) : ((j ! : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.Prime.dvd_factorial hp.out).1 h
  omega

lemma ffMat_det_eq {d : ℕ} (x : Fin d → ℕ) :
    (ffMat (p := p) x).det = (∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p)) *
      (Matrix.of fun i j : Fin d => (((x i).choose (j : ℕ) : ℕ) : ZMod p)).det := by
  rw [← det_mul_row]
  congr 1
  ext i j
  simp [ffMat, Nat.descFactorial_eq_factorial_mul_choose]

/-- **The determinant recursion.** For `l_i ≥ 1`,
`∑_i (1 - l_i) D(l - e_i) = -(∑_i l_i - d - ∑_j j) D(l)`. -/
lemma det_binom_recursion {d : ℕ} (hd : d ≤ p) (l : Fin d → ℕ) (hl : ∀ i, 1 ≤ l i) :
    ∑ i, ((1 : ZMod p) - (l i : ZMod p)) * chDet p (Function.update l i (l i - 1)) =
      -(∑ i, (l i : ZMod p) - d - ∑ j : Fin d, ((j : ℕ) : ZMod p)) * chDet p l := by
  classical
  set x : Fin d → ℕ := fun i => l i - 1
  have hc : (∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => factorial_ne_zero_zmod (by omega)
  have hD : ∀ l' : Fin d → ℕ, chDet p l' = (∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p))⁻¹ *
      (ffMat (p := p) (fun i => l' i - 1)).det := fun l' => by
    rw [ffMat_det_eq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]; rfl
  have hupd : ∀ i, (fun i' => Function.update l i (l i - 1) i' - 1) = Function.update x i (x i - 1) := by
    intro i; funext i'
    by_cases h : i' = i
    · subst h; simp [x]
    · simp [Function.update_of_ne h, x]
  have hxl : ∀ i, (1 : ZMod p) - (l i : ZMod p) = -((x i : ℕ) : ZMod p) := fun i => by
    simp only [x]; rw [Nat.cast_sub (hl i)]; ring
  simp only [hD, hupd, hxl]
  have := ff_recursion (p := p) x
  have hsum : ∑ i, ((x i : ℕ) : ZMod p) = ∑ i, (l i : ZMod p) - d := by
    simp only [x]
    rw [show (d : ZMod p) = ∑ _i : Fin d, (1 : ZMod p) by simp, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_sub (hl i), Nat.cast_one]
  rw [hsum] at this
  calc ∑ i, -((x i : ℕ) : ZMod p) * ((∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p))⁻¹ *
          (ffMat (p := p) (Function.update x i (x i - 1))).det)
      = -((∏ j : Fin d, (((j : ℕ) ! : ℕ) : ZMod p))⁻¹ *
          ∑ i, ((x i : ℕ) : ZMod p) * (ffMat (p := p) (Function.update x i (x i - 1))).det) := by
        rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [this]; ring

/-! ## The base case and the induction -/

variable (p) in
/-- `Π = 𝒫_(1,...,d)(A)` over the truncated moment ring. -/
noncomputable def PiT (d : ℕ) : TruncRing (Fin p) p := Pprod p (topIndex d) (momentSeriesT p)

lemma topIndex_bounds {d : ℕ} (hd : d ≤ p - 1) : ∀ i : Fin d, 1 ≤ topIndex d i ∧ topIndex d i ≤ p - 1 :=
  fun i => ⟨by simp [topIndex], by simp only [topIndex]; omega⟩

lemma strictMono_ge {d : ℕ} (f : Fin d → ℕ) (hf : StrictMono f) (h1 : ∀ i, 1 ≤ f i) :
    ∀ i : Fin d, (i : ℕ) + 1 ≤ f i := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact h1 _
  | succ n ih =>
    have := ih (by omega)
    have h2 : f ⟨n, by omega⟩ < f ⟨n + 1, hn⟩ := hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
    simp only at this ⊢; omega

lemma choose_succ_two (d : ℕ) : (d + 1).choose 2 = d.choose 2 + d := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring

lemma det_binom_id (d : ℕ) :
    (Matrix.of fun i j : Fin d => ((((i : ℕ)).choose (j : ℕ) : ℕ) : ZMod p)).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp
  · intro i j hij
    simp only [of_apply]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hij), Nat.cast_zero]

/-- The base case of (3.5): `𝒫_l = D(l) Π` when `∑_i l_i = q`. -/
lemma Pprod_eq_chDet_mul (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) (l : Fin d → ℕ)
    (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) (hsum : ∑ i, l i = (d + 1).choose 2) :
    Pprod p l (momentSeriesT p) = algebraMap (ZMod p) _ (chDet p l) * PiT p d := by
  classical
  by_cases hinj : Function.Injective l
  · set σ := Tuple.sort l
    set f := l ∘ σ
    have hmono : Monotone f := Tuple.monotone_sort l
    have hfinj : Function.Injective f := hinj.comp σ.injective
    have hsm : StrictMono f := hmono.strictMono_of_injective hfinj
    have hge := strictMono_ge f hsm fun i => (hl (σ i)).1
    have hsumf : ∑ i, f i = ∑ i : Fin d, ((i : ℕ) + 1) := by
      rw [show ∑ i, f i = ∑ i, l i from Equiv.sum_comp σ l, hsum, sum_add_distrib, sum_fin_val, choose_succ_two]
      simp
    have hfeq := (Finset.sum_eq_sum_iff_of_le (s := univ) fun i _ => hge i).1 hsumf.symm
    have hlσ : l = topIndex d ∘ σ.symm := by
      funext i
      have := hfeq (σ.symm i) (mem_univ _)
      simp only [f, Function.comp_apply, Equiv.apply_symm_apply] at this
      simp [topIndex, this]
    have halt := (nilpotentB p hp.out _ _ _ momentSeriesT_nilp d).2.1 (topIndex d) σ.symm (topIndex_bounds hd)
    have hdet : chDet p l = ((Equiv.Perm.sign σ.symm : ℤ) : ZMod p) := by
      rw [chDet, hlσ]
      have := det_permute σ.symm (Matrix.of fun i j : Fin d => ((((i : ℕ)).choose (j : ℕ) : ℕ) : ZMod p))
      rw [det_binom_id, mul_one] at this
      rw [← this]
      congr 1
    rw [PiT, hdet, hlσ, halt, zsmul_eq_mul, map_intCast]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, heq, hab⟩ := hinj
    rw [Pprod_eq_zero_of_eq momentSeriesT_nilp hp2 l hl hab heq]
    have : chDet p l = 0 := by
      rw [chDet]
      exact det_zero_of_row_eq hab (funext fun j => by simp [heq])
    rw [this, map_zero, zero_mul]

lemma raisingT_iterate_smul (k : ℕ) (c : ZMod p) (y : TruncRing (Fin p) p) :
    (raisingT p)^[k] (algebraMap (ZMod p) _ c * y) = algebraMap (ZMod p) _ c * (raisingT p)^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, Derivation.map_algebraMap,
      smul_zero, add_zero, smul_eq_mul, ih]

lemma raisingT_iterate_sum (k : ℕ) {ι : Type*} (s : Finset ι) (y : ι → TruncRing (Fin p) p) :
    (raisingT p)^[k] (∑ i ∈ s, y i) = ∑ i ∈ s, (raisingT p)^[k] (y i) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_sum, ih]; rfl

/-- **Equation (3.5).** For `1 ≤ l_i ≤ b` and `∑_i l_i = q + k`, `R^k 𝒫_l = (-1)^k k! D(l) Π` with
`D(l) = det(binom(l_i - 1, j - 1))`. -/
theorem raisingT_iterate_Pprod (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) :
    ∀ (k : ℕ) (l : Fin d → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) → ∑ i, l i = (d + 1).choose 2 + k →
      (raisingT p)^[k] (Pprod p l (momentSeriesT p)) =
        algebraMap (ZMod p) _ ((-1) ^ k * (k ! : ZMod p) * chDet p l) * PiT p d := by
  classical
  intro k
  induction k with
  | zero =>
    intro l hl hsum
    simpa using Pprod_eq_chDet_mul hp2 hd l hl hsum
  | succ k ih =>
    intro l hl hsum
    rw [Function.iterate_succ_apply, raisingT_Pprod l hl, raisingT_iterate_sum]
    have hterm : ∀ i : Fin d, (raisingT p)^[k] (algebraMap (ZMod p) _ ((1 : ZMod p) - (l i : ZMod p)) *
        Pprod p (Function.update l i (l i - 1)) (momentSeriesT p)) =
        algebraMap (ZMod p) _ (((1 : ZMod p) - (l i : ZMod p)) * ((-1) ^ k * (k ! : ZMod p) *
          chDet p (Function.update l i (l i - 1)))) * PiT p d := by
      intro i
      rw [raisingT_iterate_smul]
      by_cases h1 : l i = 1
      · rw [h1]; simp
      · have hl' : ∀ i', 1 ≤ Function.update l i (l i - 1) i' ∧ Function.update l i (l i - 1) i' ≤ p - 1 := by
          intro i'
          by_cases h : i' = i
          · subst h; simp; have := hl i'; omega
          · rw [Function.update_of_ne h]; exact hl i'
        have hsum' : ∑ i', Function.update l i (l i - 1) i' = (d + 1).choose 2 + k := by
          have := Finset.sum_update_of_mem (mem_univ i) l (l i - 1)
          rw [this]
          have h2 := Finset.add_sum_erase univ l (mem_univ i)
          rw [← Finset.sdiff_singleton_eq_erase] at h2
          have h3 : 1 ≤ l i := (hl i).1
          omega
        rw [ih _ hl' hsum', ← mul_assoc, ← map_mul]
    simp only [hterm, ← sum_mul, ← map_sum]
    congr 2
    have hrec := det_binom_recursion (p := p) (by omega) l fun i => (hl i).1
    have hs1 : ∑ i, (l i : ZMod p) = (((d + 1).choose 2 + (k + 1) : ℕ) : ZMod p) := by
      rw [← Nat.cast_sum, hsum]
    have hs2 : ∑ j : Fin d, ((j : ℕ) : ZMod p) = ((d.choose 2 : ℕ) : ZMod p) := by
      rw [← Nat.cast_sum, sum_fin_val]
    rw [hs1, hs2, choose_succ_two] at hrec
    calc ∑ i, ((1 : ZMod p) - (l i : ZMod p)) * ((-1) ^ k * (k ! : ZMod p) * chDet p (Function.update l i (l i - 1)))
        = (-1) ^ k * (k ! : ZMod p) * ∑ i, ((1 : ZMod p) - (l i : ZMod p)) *
            chDet p (Function.update l i (l i - 1)) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [hrec, Nat.factorial_succ]
        push_cast
        ring

/-- **Corollary 3.14** for `Π`: `R Π = 0`. -/
theorem raisingT_PiT (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) : raisingT p (PiT p d) = 0 := by
  classical
  rw [PiT, raisingT_Pprod _ (topIndex_bounds hd)]
  refine sum_eq_zero fun i _ => ?_
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · have : (1 : ZMod p) - (topIndex d i : ZMod p) = 0 := by simp [topIndex, h0]
    rw [this, map_zero, zero_mul]
  · have hb : ∀ i', 1 ≤ Function.update (topIndex d) i (topIndex d i - 1) i' ∧
        Function.update (topIndex d) i (topIndex d i - 1) i' ≤ p - 1 := by
      intro i'
      by_cases h : i' = i
      · subst h; simp [topIndex]; omega
      · rw [Function.update_of_ne h]; exact topIndex_bounds hd i'
    set i₀ : Fin d := ⟨(i : ℕ) - 1, by omega⟩
    have hne : i ≠ i₀ := by intro h; have := congrArg Fin.val h; simp [i₀] at this; omega
    rw [Pprod_eq_zero_of_eq momentSeriesT_nilp hp2 _ hb hne, mul_zero]
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    simp [topIndex, i₀]; omega

/-! ## The statements in the polynomial ring -/

lemma mkT_iterate_raising (k : ℕ) (F : MvPolynomial (Fin p) (ZMod p)) :
    mkT (Fin p) p ((⇑(raising p))^[k] F) = (raisingT p)^[k] (mkT (Fin p) p F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, raisingT, descend_mkT]

lemma mkT_C (c : ZMod p) : mkT (Fin p) p (C c) = algebraMap (ZMod p) (TruncRing (Fin p) p) c := by
  rw [← MvPolynomial.algebraMap_eq]; rfl

lemma trunc_C_mul_basisForm {d : ℕ} (c : ZMod p) (l : Fin d → ℕ) :
    trunc p (C c * basisForm p l) = C c * basisForm p l := by
  rw [← smul_eq_C_mul, map_smul, basisForm, trunc_trunc]

/-- **Equation (3.5)** in the form of `RaisingPowerStatement` (for odd `p` and `d ≤ b`). -/
theorem raisingPower (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) : RaisingPowerStatement p d := by
  intro l k hl hsum _
  rw [← trunc_C_mul_basisForm]
  refine (mkT_eq_iff _ _).1 ?_
  rw [mkT_iterate_raising, mkT_basisForm, raisingT_iterate_Pprod hp2 hd k l hl hsum,
    RingHom.map_mul (mkT (Fin p) p), mkT_C, mkT_basisForm]
  rfl

/-- **Corollary 3.14** for `Π` in the polynomial ring: `R Π = 0` in the truncated moment ring. -/
theorem trunc_raising_basisForm_top (hp2 : p ≠ 2) {d : ℕ} (hd : d ≤ p - 1) :
    trunc p (raising p (basisForm p (topIndex d))) = 0 := by
  rw [show (0 : MvPolynomial (Fin p) (ZMod p)) = trunc p 0 from (map_zero _).symm]
  refine (mkT_eq_iff _ _).1 ?_
  rw [show mkT (Fin p) p (raising p (basisForm p (topIndex d))) = raisingT p (mkT (Fin p) p (basisForm p (topIndex d)))
    from (descend_mkT _ _).symm, mkT_basisForm, ← PiT, raisingT_PiT hp2 hd, map_zero]

end AlonTarsiFourP
