/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourDivisibility

/-!
# Corollary 6.9 (equidistribution)

For `h, v ∈ V` let `C_p(h, v) = ∑_(a,c,d ∈ 𝔽_p) ∑ ∏_i A(W_i)`, the inner sum over `W_0 + ⋯ + W_3 = h` and
`a W_1 + c W_2 + d W_3 = v` (`Cpv`). Then `C_p(h, v) = C_p(h, 0)` (`cor69`), and `C_p(0, v) = c_p` (`cor69_cp`).

The proof follows the paper. For a phase pattern `ν` the polynomial
`P_(h,ν)(u) = ∑_(∑ W_i = h) ∏_i A(W_i) ∏_(e ∈ 𝖴) (∑_i u_i W_(i,e))^(ν_e)` (`patPoly`) is, up to a unit, the
functional "coefficient of `Y^h r^ν`" applied to `∏_i ℱ(u_i)` (`cmap_shift`), hence divisible by `Δ(u)^p`
(`patPoly_dvd`). The condition `L = v` is `∏_(e ∈ 𝖴) (1 - (L_e - v_e)^b)`; expanding, every pattern `ν ≠ b𝟏` has
degree `< 9b` and sums to zero over `(a, c, d)`, and the pattern `b𝟏` has coefficient `-1`, independent of `v`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "Mat" => Matrix (Fin 4) (Fin 4) (ZMod p)

open scoped Classical in
/-- `P_(h,ν)(u) = ∑_(∑ W_i = h) ∏_i A(W_i) ∏_(e ∈ 𝖴) (∑_i u_i W_(i,e))^(ν_e)`. -/
noncomputable def patPoly (h : Mat) (ν : Fin 3 × Fin 3 → ℕ) : MvPolynomial (Fin 4) (ZMod p) :=
  ∑ W : Fin 4 → Mat, if ∑ i, W i = h then C (∏ i, resWeight p (W i)) * ∏ u, linForm W (uPos u) ^ ν u else 0

lemma cmap_comp_mulLeft (ℓ : GA p →ₗ[ZMod p] ZMod p) (g : GA p) (F : MvPolynomial (Fin 4) (GA p)) :
    cmap (ℓ.comp (Algebra.lmul (ZMod p) (GA p) g)) F = cmap ℓ (C g * F) := by
  ext m
  rw [coeff_cmap, coeff_cmap, coeff_C_mul]
  simp

lemma gYW_neg_mul (h w : Mat) : (gYW (-h) : GA p) * gYW w = gYW (w - h) := by
  rw [gYW_mul, neg_add_eq_sub]

/-- The coefficient of `Y^h r^ν` in `∏_i ℱ(u_i)` is `P_(h,ν)` up to the unit `∏_u 1/ν_u!`. -/
theorem cmap_shift {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (h : Mat) :
    cmap ((gaPatLin hν).comp (Algebra.lmul (ZMod p) (GA p) (gYW (-h)))) (∏ i, Fu p i) =
      C (∏ u, (((ν u).factorial : ZMod p))⁻¹) * patPoly h ν := by
  classical
  rw [cmap_comp_mulLeft, prod_Fu, Finset.mul_sum, cmap_sum, patPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  have e1 : (C (gYW (-h)) : MvPolynomial (Fin 4) (GA p)) *
      (C (algebraMap (ZMod p) (GA p) (∏ i, resWeight p (W i)) * gYW (∑ i, W i)) *
        ∏ e : Fin 4 × Fin 4, expE p (map (algebraMap (ZMod p) (GA p)) (linForm W e) * C (gPh e))) =
      map (algebraMap (ZMod p) (GA p)) (C (∏ i, resWeight p (W i))) *
        (C (gYW (∑ i, W i - h)) * ∏ u : Fin 3 × Fin 3,
          expE p (map (algebraMap (ZMod p) (GA p)) (linForm W (uPos u)) * C (gR u))) := by
    rw [prod_expE_split (fun e => map (algebraMap (ZMod p) (GA p)) (linForm W e)), map_C, ← gYW_neg_mul, C_mul,
      C_mul]
    ring
  rw [e1, cmap_map_mul, cmap_pat]
  by_cases hW : ∑ i, W i = h
  · rw [if_pos (sub_eq_zero.mpr hW), if_pos hW, Finset.prod_mul_distrib, map_prod, map_prod]
    ring
  · rw [if_neg (fun h0 => hW (sub_eq_zero.mp h0)), if_neg hW]
    simp

/-- `Δ(u)^p` divides every `P_(h,ν)` with `ν < p`. -/
theorem patPoly_dvd (hodd : p ≠ 2) (hsq : SquareZero p) {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (h : Mat) :
    (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p ∣ patPoly h ν := by
  refine vandermonde_pow_dvd fun i j hij => ?_
  obtain ⟨Z, hZ⟩ := pair_dvd_prod_Fu hodd hsq (ne_of_lt hij)
  have hmap : (X j - X i : MvPolynomial (Fin 4) (GA p)) ^ p =
      map (algebraMap (ZMod p) (GA p)) ((X j - X i) ^ p) := by simp
  have hc := cmap_shift (p := p) hν h
  rw [hZ, hmap, cmap_map_mul] at hc
  have hu : (∏ u, (((ν u).factorial : ZMod p))⁻¹) * ∏ u, ((ν u).factorial : ZMod p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ => inv_mul_cancel₀ (factorial_ne_zero_of_lt_p (hν u))
  have : patPoly h ν = C (∏ u, ((ν u).factorial : ZMod p)) *
      ((X j - X i) ^ p * cmap ((gaPatLin hν).comp (Algebra.lmul (ZMod p) (GA p) (gYW (-h)))) Z) := by
    rw [hc, ← mul_assoc, ← C_mul, mul_comm (∏ u, ((ν u).factorial : ZMod p)), hu, C_1, one_mul]
  rw [this]
  exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

lemma totalDegree_patPoly (h : Mat) (ν : Fin 3 × Fin 3 → ℕ) :
    (patPoly h ν).totalDegree ≤ ∑ u, ν u := by
  classical
  refine totalDegree_finsetSum_le fun W _ => ?_
  split_ifs
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    exact Finset.sum_le_sum fun u _ => (totalDegree_pow _ _).trans (by
      have := totalDegree_linForm W (uPos u); nlinarith)
  · simp

/-- For `ν < p` other than `b𝟏`, the sum of `P_(h,ν)` over the points `(0, a, c, d)` vanishes. -/
theorem sum_patPoly_eq_zero (hp7 : 7 ≤ p) (hsq : SquareZero p) {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p)
    (hne : ν ≠ fun _ => p - 1) (h : Mat) :
    ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (patPoly h ν) = 0 := by
  obtain ⟨Q, hQ⟩ := patPoly_dvd (by omega) hsq hν h
  have hsum : ∑ u, ν u < 9 * (p - 1) := by
    have hle : ∀ u, ν u ≤ p - 1 := fun u => by have := hν u; omega
    obtain ⟨u0, hu0⟩ : ∃ u0, ν u0 ≠ p - 1 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hlt : ν u0 < p - 1 := lt_of_le_of_ne (hle u0) hu0
    calc ∑ u, ν u < ∑ _u : Fin 3 × Fin 3, (p - 1) :=
          Finset.sum_lt_sum (fun u _ => hle u) ⟨u0, Finset.mem_univ _, hlt⟩
      _ = 9 * (p - 1) := by simp
  rw [hQ]
  simp_rw [eval_vdm_pow]
  refine sum_eval_eq_zero_of_totalDegree _ ?_
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero, totalDegree_zero]; have := hp.out.two_le; omega
  · have hdeg := totalDegree_patPoly (p := p) h ν
    rw [hQ] at hdeg
    have hvne : (vandermonde 4 : MvPolynomial (Fin 4) (ZMod p)) ^ p ≠ 0 := pow_ne_zero _ vandermonde_ne_zero
    rw [totalDegree_mul_of_isDomain hvne hQ0, (vandermonde_isHomogeneous.pow p).totalDegree hvne] at hdeg
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [vandermonde_isHomogeneous.totalDegree vandermonde_ne_zero]
    omega

open scoped Classical in
/-- `C_p(h, v) = ∑_(a,c,d) ∑ ∏_i A(W_i)` over `W_0 + ⋯ + W_3 = h` and `a W_1 + c W_2 + d W_3 = v`. -/
noncomputable def Cpv (h v : Mat) : ZMod p :=
  ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ W : Fin 4 → Mat,
    if ∑ i, W i = h ∧ a • W 1 + c • W 2 + d • W 3 = v then ∏ i, resWeight p (W i) else 0

/-- The polynomial `1 - (x - w)^b`. -/
noncomputable def qPol (w : ZMod p) : Polynomial (ZMod p) := 1 - (Polynomial.X - Polynomial.C w) ^ (p - 1)

lemma qPol_eval (w x : ZMod p) : (qPol w).eval x = 1 - (x - w) ^ (p - 1) := by simp [qPol]

lemma qPol_natDegree (w : ZMod p) : (qPol w).natDegree < p := by
  have h1 : ((Polynomial.X - Polynomial.C w) ^ (p - 1)).natDegree = p - 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have := Polynomial.natDegree_sub_le (1 : Polynomial (ZMod p)) ((Polynomial.X - Polynomial.C w) ^ (p - 1))
  rw [Polynomial.natDegree_one, h1] at this
  have := hp.out.one_lt
  rw [qPol]
  omega

lemma qPol_coeff_top (w : ZMod p) : (qPol w).coeff (p - 1) = -1 := by
  have h1 : ((Polynomial.X - Polynomial.C w) ^ (p - 1)).coeff (p - 1) = 1 := by
    have hm := (Polynomial.monic_X_sub_C w).pow (p - 1)
    have hd : ((Polynomial.X - Polynomial.C w) ^ (p - 1)).natDegree = p - 1 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have := hm.coeff_natDegree
    rwa [hd] at this
  have h0 : (1 : Polynomial (ZMod p)).coeff (p - 1) = 0 := by
    rw [Polynomial.coeff_one]
    have := hp.out.two_le
    rw [if_neg (by omega)]
  rw [qPol, Polynomial.coeff_sub, h1, h0, zero_sub]

lemma qPol_eval_sum (w x : ZMod p) : (qPol w).eval x = ∑ k : Fin p, (qPol w).coeff k * x ^ (k : ℕ) := by
  rw [Polynomial.eval_eq_sum_range' (qPol_natDegree w), Fin.sum_univ_eq_sum_range (fun k => (qPol w).coeff k * x ^ k)]

lemma lin_eq (W : Fin 4 → Mat) (a c d : ZMod p) :
    ∑ i, (![0, a, c, d] : Fin 4 → ZMod p) i • W i = a • W 1 + c • W 2 + d • W 3 := by
  rw [Fin.sum_univ_four]; simp

open scoped Classical in
/-- The condition `a W_1 + c W_2 + d W_3 = v` as a product over `𝖴`. -/
lemma indicator_eq (W : Fin 4 → Mat) (hW : ∀ i, InV p (W i)) {v : Mat} (hv : InV p v) (a c d : ZMod p) :
    (if a • W 1 + c • W 2 + d • W 3 = v then (1 : ZMod p) else 0) =
      ∏ u : Fin 3 × Fin 3, (qPol (v u.1.succ u.2.succ)).eval (eval ![0, a, c, d] (linForm W (uPos u))) := by
  set L := a • W 1 + c • W 2 + d • W 3 with hL
  have hLV : InV p (L - v) := by
    refine ⟨fun r => ?_, fun c' => ?_⟩
    · simp only [hL, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, (hW 1).1 r, (hW 2).1 r, (hW 3).1 r, hv.1 r]
      ring
    · simp only [hL, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, (hW 1).2 c', (hW 2).2 c', (hW 3).2 c', hv.2 c']
      ring
  have hx : ∀ u : Fin 3 × Fin 3, eval ![0, a, c, d] (linForm W (uPos u)) = L u.1.succ u.2.succ := by
    intro u
    rw [eval_linForm, lin_eq]
    rfl
  simp_rw [hx, qPol_eval, one_sub_pow_eq_ite]
  have hcond : L = v ↔ ∀ u : Fin 3 × Fin 3, L u.1.succ u.2.succ - v u.1.succ u.2.succ = 0 := by
    constructor
    · intro h u; rw [h, sub_self]
    · intro h
      exact sub_eq_zero.mp (InV_eq_zero_of_U hLV fun u => by rw [Matrix.sub_apply]; exact h u)
  by_cases h : L = v
  · rw [if_pos h]
    exact (Finset.prod_eq_one fun u _ => if_pos (hcond.mp h u)).symm
  · rw [if_neg h]
    have : ¬ ∀ u : Fin 3 × Fin 3, L u.1.succ u.2.succ - v u.1.succ u.2.succ = 0 := fun h' => h (hcond.mpr h')
    push Not at this
    obtain ⟨u, hu⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)).symm

lemma sum_three_comm {ι : Type*} [Fintype ι] (F : ZMod p → ZMod p → ZMod p → ι → ZMod p) :
    ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, ∑ i, F a c d i = ∑ i, ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, F a c d i := by
  calc _ = ∑ a : ZMod p, ∑ c : ZMod p, ∑ i, ∑ d : ZMod p, F a c d i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : ZMod p, ∑ i, ∑ c : ZMod p, ∑ d : ZMod p, F a c d i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

open scoped Classical in
/-- `C_p(h, v)` is `-∑_(a,c,d) P_(h,b𝟏)(0, a, c, d)` for every `v ∈ V`. -/
theorem Cpv_eq (hp7 : 7 ≤ p) (hsq : SquareZero p) (h : Mat) {v : Mat} (hv : InV p v) :
    Cpv h v = -∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (patPoly h (fun _ => p - 1)) := by
  set q : Fin 3 × Fin 3 → Polynomial (ZMod p) := fun u => qPol (v u.1.succ u.2.succ)
  -- the termwise expansion
  have hterm : ∀ (a c d : ZMod p) (W : Fin 4 → Mat),
      (if ∑ i, W i = h ∧ a • W 1 + c • W 2 + d • W 3 = v then ∏ i, resWeight p (W i) else 0) =
        ∑ ν : Fin 3 × Fin 3 → Fin p, (∏ u, (q u).coeff (ν u)) *
          (if ∑ i, W i = h then (∏ i, resWeight p (W i)) *
            ∏ u, eval ![0, a, c, d] (linForm W (uPos u)) ^ ((ν u : ℕ)) else 0) := by
    intro a c d W
    by_cases hWh : ∑ i, W i = h
    · simp only [hWh, true_and, if_true]
      by_cases hV : ∀ i, InV p (W i)
      · have hi := indicator_eq W hV hv a c d
        have hexp : ∏ u : Fin 3 × Fin 3, (q u).eval (eval ![0, a, c, d] (linForm W (uPos u))) =
            ∑ ν : Fin 3 × Fin 3 → Fin p, ∏ u, (q u).coeff (ν u) * eval ![0, a, c, d] (linForm W (uPos u)) ^ (ν u : ℕ) := by
          simp_rw [q, qPol_eval_sum]
          rw [Fintype.prod_sum]
        calc (if a • W 1 + c • W 2 + d • W 3 = v then ∏ i, resWeight p (W i) else 0)
            = (∏ i, resWeight p (W i)) * (if a • W 1 + c • W 2 + d • W 3 = v then (1 : ZMod p) else 0) := by
              split_ifs <;> ring
          _ = _ := by
              rw [hi]
              change (∏ i, resWeight p (W i)) * ∏ u : Fin 3 × Fin 3,
                (q u).eval (eval ![0, a, c, d] (linForm W (uPos u))) = _
              rw [hexp, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.prod_mul_distrib]
              ring
      · push Not at hV
        obtain ⟨i, hi⟩ := hV
        have h0 : ∏ i, resWeight p (W i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (resWeight_eq_zero_of_not_InV hi)
        simp [h0]
    · simp [hWh]
  have hsum : Cpv h v = ∑ ν : Fin 3 × Fin 3 → Fin p, (∏ u, (q u).coeff (ν u)) *
      ∑ a : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p, eval ![0, a, c, d] (patPoly h (fun u => (ν u : ℕ))) := by
    rw [Cpv]
    simp_rw [hterm]
    have hsw : ∀ a c d : ZMod p, ∑ W : Fin 4 → Mat, ∑ ν : Fin 3 × Fin 3 → Fin p, (∏ u, (q u).coeff (ν u)) *
        (if ∑ i, W i = h then (∏ i, resWeight p (W i)) *
          ∏ u, eval ![0, a, c, d] (linForm W (uPos u)) ^ ((ν u : ℕ)) else 0) =
        ∑ ν : Fin 3 × Fin 3 → Fin p, (∏ u, (q u).coeff (ν u)) * eval ![0, a, c, d] (patPoly h (fun u => (ν u : ℕ))) := by
      intro a c d
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [patPoly, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      split_ifs <;> simp
    simp_rw [hsw]
    rw [sum_three_comm]
    simp_rw [← Finset.mul_sum]
  rw [hsum]
  set top : Fin 3 × Fin 3 → Fin p := fun _ => ⟨p - 1, by have := hp.out.one_lt; omega⟩
  rw [Finset.sum_eq_single top]
  · have hc : ∏ u, (q u).coeff (top u) = -1 := by
      simp only [top, q, qPol_coeff_top, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [hc, neg_one_mul]
  · intro ν _ hν
    rw [sum_patPoly_eq_zero hp7 hsq (fun u => (ν u).isLt) (fun he => hν (funext fun u => Fin.ext (congrFun he u))) h,
      mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Corollary 6.9**: `C_p(h, v) = C_p(h, 0)` for all `h, v ∈ V`. -/
theorem cor69 (hp7 : 7 ≤ p) (hsq : SquareZero p) (h : Mat) {v : Mat} (hv : InV p v) : Cpv h v = Cpv h 0 := by
  rw [Cpv_eq hp7 hsq h hv, Cpv_eq hp7 hsq h ⟨fun _ => by simp, fun _ => by simp⟩]

/-- `C_p(0, 0) = c_p`. -/
lemma Cpv_zero_zero : Cpv (0 : Mat) 0 = cp p := by
  rw [Cpv, cp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [colourSum_eq_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [lin_eq]

/-- **Corollary 6.9**, in particular: `C_p(0, v) = c_p` for every `v ∈ V`. -/
theorem cor69_cp (hp7 : 7 ≤ p) (hsq : SquareZero p) {v : Mat} (hv : InV p v) : Cpv (0 : Mat) v = cp p := by
  rw [cor69 hp7 hsq 0 hv, Cpv_zero_zero]

end AlonTarsiFourP
