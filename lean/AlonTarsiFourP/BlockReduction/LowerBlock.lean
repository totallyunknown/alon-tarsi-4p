/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.LowerBlockB
import AlonTarsiFourP.Basic.CyclicOrbits
import AlonTarsiFourP.WeightedCoefficients.Transport
import AlonTarsiFourP.WeightedCoefficients.ConstantTable

/-!
# Lemma 4.1 (c)

* `Uval_dvd`: for `N = dp`, `d ≥ 2` even, `p > d + 1`, `U(α)` is divisible by `p^(q+1)`, `q = binom(d+1, 2)`, for every
  `α`. Rotating the rows of the tables preserves `G_N(T)` and `∏_i α(T_i)`; tables with a free orbit contribute `p`
  times a multiple of `p^q` (Corollary 2.3), and the fixed tables have equal rows, hence are `d J_p`, with
  `p^(q+1) ∣ G_N(dJ_p)` (Lemma 2.6).
* `pow_dvd_of_mul` (Gauss): if `p^r ∣ g F` in `ℤ[x]` and `g ≢ 0 (mod p)`, then `p^r ∣ F`.
* `lemma41c`: `p^(q+1)` divides `F = [Y^J] det(X ; Y)^N` in the ring of the upper variables.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants
open Fin.NatCast

variable {p : ℕ} [hp : Fact p.Prime]

lemma G_eq_zero_of_not_regular {n s : ℕ} (T : Matrix (Fin n) (Fin n) ℕ) (h : ¬ IsRegular s T) : G s T = 0 := by
  rw [G]
  by_contra hne
  have hc : (detX n ^ s).coeff (expOf T) ≠ 0 := right_ne_zero_of_mul hne
  apply h
  constructor
  · intro i; simpa using coeff_detX_pow_rowSum hc i
  · intro j; simpa using coeff_detX_pow_colSum hc j

/-- The cyclic shift of the rows of a table with entries in `Fin (N+1)`. -/
def rowShift (n N : ℕ) : Equiv.Perm (Fin (n + 1) → Fin (n + 1) → Fin (N + 1)) where
  toFun f i := f (i + 1)
  invFun f i := f (i - 1)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

lemma rowShift_pow_apply (n N : ℕ) (j : ℕ) (f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1)) (i : Fin (n + 1)) :
    ((rowShift n N) ^ j) f i = f (i + (j : Fin (n + 1))) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    show f (i + (j : Fin (n + 1)) + 1) = _
    rw [Nat.cast_succ, add_assoc]

lemma rowShift_pow_card (n N : ℕ) (f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1)) :
    ((rowShift n N) ^ (n + 1)) f = f := by
  funext i
  rw [rowShift_pow_apply, Fin.natCast_self, add_zero]

lemma rowShift_fixed {n N : ℕ} {f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1)} (h : rowShift n N f = f) :
    ∀ i, f i = f 0 := by
  have h1 : ∀ i, f (i + 1) = f i := fun i => congrFun h i
  have : ∀ m : ℕ, f ((m : ℕ) : Fin (n + 1)) = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, h1, ih]
  intro i
  have := this i.val
  rwa [Fin.cast_val_eq_self] at this

/-- The table of a function. -/
def tabOfF {n N : ℕ} (f : Fin n → Fin n → Fin (N + 1)) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => (f i j : ℕ)

lemma Uval_eq_sum {R : Type*} [CommRing R] (N n : ℕ) (α : (Fin n → ℕ) → R) :
    Uval N n α = ∑ f : Fin n → Fin n → Fin (N + 1), (G N (tabOfF f) : R) * ∏ i, α (tabOfF f i) := by
  rw [Uval, boxMatrices, Finset.sum_image]
  · rfl
  · intro f _ g _ h
    funext i j
    exact Fin.ext (congrFun (congrFun h i) j)

/-- **`U` is divisible by `p^(q+1)`.** -/
theorem Uval_dvd {R : Type*} [CommRing R] {d : ℕ} (hd2 : 2 ≤ d) (hde : Even d) (hdp : d + 1 < p)
    (α : (Fin p → ℕ) → R) : ∃ β : R, Uval (d * p) p α = (p : R) ^ ((d + 1).choose 2 + 1) * β := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.pos).symm⟩
  set N := d * (n + 1)
  set q := (d + 1).choose 2
  -- `G = p^q G'`
  have hG : ∀ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ, (((n + 1 : ℕ) : ℤ) ^ q) ∣ G N T :=
    fun T => pow_q_dvd_G (by omega) (by omega) T
  set G' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ → ℤ := fun T => G N T / ((n + 1 : ℕ) : ℤ) ^ q
  have hGG' : ∀ T, G N T = ((n + 1 : ℕ) : ℤ) ^ q * G' T := fun T => (Int.mul_ediv_cancel' (hG T)).symm
  set φ : (Fin (n + 1) → Fin (n + 1) → Fin (N + 1)) → R := fun f => (G' (tabOfF f) : R) * ∏ i, α (tabOfF f i)
  have hinv : ∀ f, φ (rowShift n N f) = φ f := by
    intro f
    simp only [φ]
    have htab : tabOfF (rowShift n N f) = (tabOfF f).submatrix (Equiv.addRight (1 : Fin (n + 1))) id := rfl
    have hGs : G N (tabOfF (rowShift n N f)) = G N (tabOfF f) := by
      rw [htab, G_permRows]
      have : sgn (Equiv.addRight (1 : Fin (n + 1))) ^ N = 1 := by
        obtain ⟨e, he⟩ := hde
        rw [show N = 2 * (e * (n + 1)) by simp only [N, he]; ring, pow_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : Fin (n + 1)))) with h | h <;>
          simp [sgn, h]
      rw [this, one_mul]
    have hG's : G' (tabOfF (rowShift n N f)) = G' (tabOfF f) := by simp only [G', hGs]
    rw [hG's]
    congr 1
    exact Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => α (tabOfF f i))
  obtain ⟨c, hc⟩ := sum_invariant_modp (p := n + 1) (rowShift n N) (fun f => rowShift_pow_card n N f) φ hinv
  -- the fixed tables
  have hfix : ∀ f ∈ univ.filter (fun f => rowShift n N f = f), ∃ e : ℤ, G' (tabOfF f) = ((n + 1 : ℕ) : ℤ) * e := by
    intro f hf
    have hrows := rowShift_fixed (Finset.mem_filter.mp hf).2
    by_cases hreg : IsRegular N (tabOfF f)
    · have hconst : tabOfF f = constTable (n + 1) d := by
        have hcol := hreg.2
        ext i j
        have hj := hcol j
        simp only [tabOfF, Matrix.of_apply] at hj ⊢
        rw [Finset.sum_congr rfl fun i _ => by rw [hrows i]] at hj
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hj
        rw [hrows i]
        have : (f 0 j : ℕ) = d := by
          have h' : (n + 1) * (f 0 j : ℕ) = (n + 1) * d := by rw [hj]; simp only [N]; ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h'
        rw [this]; rfl
      have hdvd := pow_succ_dvd_G_constTable (p := n + 1) hd2 hde hdp
      rw [← hconst, hGG', pow_succ] at hdvd
      have hpq : (((n + 1 : ℕ) : ℤ) ^ q) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
      exact Int.dvd_of_mul_dvd_mul_left hpq hdvd
    · exact ⟨0, by simp [G', G_eq_zero_of_not_regular _ hreg]⟩
  choose e he using hfix
  refine ⟨∑ f ∈ (univ.filter (fun f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1) => rowShift n N f = f)).attach, (e f.1 f.2 : R) * ∏ i, α (tabOfF f.1 i) + c, ?_⟩
  have h1 : Uval N (n + 1) α = ((n + 1 : ℕ) : R) ^ q * ∑ f, φ f := by
    rw [Uval_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [φ]
    rw [hGG']
    push_cast; ring
  have h2 : ∑ f ∈ univ.filter (fun f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1) => rowShift n N f = f), φ f =
      ((n + 1 : ℕ) : R) * ∑ f ∈ (univ.filter (fun f : Fin (n + 1) → Fin (n + 1) → Fin (N + 1) =>
        rowShift n N f = f)).attach, (e f.1 f.2 : R) * ∏ i, α (tabOfF f.1 i) := by
    rw [← Finset.sum_attach, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [φ]
    rw [he f.1 f.2]
    push_cast; ring
  rw [h1, hc, h2, pow_succ]
  ring

/-- **Gauss's lemma, divisibility form.** If `p^r ∣ g F` in `ℤ[x]` and `g ≢ 0 (mod p)`, then `p^r ∣ F`. -/
theorem pow_dvd_of_mul {σ : Type*} {g F : MvPolynomial σ ℤ}
    (hg : MvPolynomial.map (Int.castRingHom (ZMod p)) g ≠ 0) :
    ∀ r : ℕ, (C (p : ℤ)) ^ r ∣ g * F → (C (p : ℤ)) ^ r ∣ F := by
  classical
  intro r
  induction r generalizing F with
  | zero => intro _; simp
  | succ r ih =>
    intro h
    -- `p ∣ F`
    have h1 : MvPolynomial.map (Int.castRingHom (ZMod p)) F = 0 := by
      have hz : MvPolynomial.map (Int.castRingHom (ZMod p)) (g * F) = 0 := by
        obtain ⟨c, hc⟩ := h
        rw [hc, map_mul, map_pow, map_C]
        simp
      rw [map_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hg
    have hdiv : ∀ m, (p : ℤ) ∣ F.coeff m := by
      intro m
      have := congrArg (fun G => G.coeff m) h1
      simp only [coeff_map, MvPolynomial.coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    set F₁ : MvPolynomial σ ℤ := ∑ m ∈ F.support, monomial m (F.coeff m / p)
    have hF : F = C (p : ℤ) * F₁ := by
      ext m
      rw [coeff_C_mul, coeff_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rw [Int.mul_ediv_cancel' (hdiv m)]
      · rw [notMem_support_iff.mp hm, mul_zero]
    have hp0 : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
      rw [Ne, C_eq_zero]; exact_mod_cast hp.out.ne_zero
    rw [hF, pow_succ'] at h ⊢
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left hp0).mp h))

lemma map_det_Bmat_ne_zero {U : Type} [Fintype U] [DecidableEq U] {k : ℕ} :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (Bmat U k).det ≠ 0 := by
  classical
  intro h
  have := congrArg (eval fun v : U × Idx U k => Sum.elim (fun j => if v.1 = j then (1 : ZMod p) else 0)
    (fun _ => 0) v.2) h
  rw [RingHom.map_det, RingHom.map_det, map_zero] at this
  have hone : (eval fun v : U × Idx U k => Sum.elim (fun j => if v.1 = j then (1 : ZMod p) else 0)
      (fun _ => 0) v.2).mapMatrix ((MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix (Bmat U k)) = 1 := by
    ext i j
    simp [Bmat, Matrix.one_apply]
  rw [hone, Matrix.det_one] at this
  exact one_ne_zero this

/-- `[Y^J] det(X;Y)^N`, a polynomial in the upper variables. -/
noncomputable def Flow (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Rup U k :=
  ((Zmat U k).det ^ (Fintype.card U + k)).coeff (oneExp (Fin k × Idx U k))

lemma coeff_lower_eq {U : Type} [Fintype U] [DecidableEq U] {k : ℕ} (ha : 1 ≤ Fintype.card U) (hk : 1 ≤ k) :
    Uval (Fintype.card U + k) k (aCoef (Ltil U k)) =
      (Bmat U k).det ^ ((Fintype.card U + k) * (k - 1)) * Flow U k := by
  have h := lemma41a (Ltil U k)
  have hc : Fintype.card (Idx U k) = Fintype.card U + k := by simp [Idx]
  rw [hc, det_YL_eq ha hk, mul_pow, ← pow_mul, ← map_pow, coeff_C_mul] at h
  rw [← h, Flow, mul_comm (k - 1)]

/-- **Lemma 4.1 (c).** For `d ≥ 2` even and `p > d + 1`, `p^(q+1)` divides `F = [Y^J] det(X ; Y)^(dp)` in the ring of
the upper variables (`a = (d-1) p` upper rows, `p` lower rows). -/
theorem lemma41c {U : Type} [Fintype U] [DecidableEq U] {d : ℕ} (hU : Fintype.card U = (d - 1) * p)
    (hd2 : 2 ≤ d) (hde : Even d) (hdp : d + 1 < p) :
    (C (p : ℤ)) ^ ((d + 1).choose 2 + 1) ∣ Flow U p := by
  have ha : 1 ≤ Fintype.card U := by
    rw [hU]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.out.ne_zero)
  have hk : 1 ≤ p := hp.out.pos
  have hN : Fintype.card U + p = d * p := by
    rw [hU, ← Nat.succ_pred_eq_of_pos (by omega : 0 < d)]; simp [Nat.succ_mul]
  obtain ⟨β, hβ⟩ := Uval_dvd (R := Rup U p) hd2 hde hdp (aCoef (Ltil U p))
  rw [← hN, coeff_lower_eq ha hk] at hβ
  refine pow_dvd_of_mul (g := (Bmat U p).det ^ ((Fintype.card U + p) * (p - 1)))
    (by rw [map_pow]; exact pow_ne_zero _ map_det_Bmat_ne_zero) _ ⟨β, ?_⟩
  rw [hβ, ← map_natCast C p, ← map_pow]

end AlonTarsiFourP
