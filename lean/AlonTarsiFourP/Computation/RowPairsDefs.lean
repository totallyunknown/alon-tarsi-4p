/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.WeightCases

/-!
# Lemma 7.3: definitions and determinant identities

Coordinates of `𝔽_p^4` are indexed by `Fin 4`; the paper's coordinates `1, 2, 3, 4` are `0, 1, 2, 3`.

* `adm x`: `x` is admissible (zero, or its representatives add up to `p`); `rW x = 1/∏_j x̄_j!` for admissible `x`.
* `piv s`: the first of the coordinates `0, 1, 2` with `s_h ≠ 0`; `vS s = -𝟙 + 4 e_h`;
  `aS s x y = x + (𝟙_(x=0) - 𝟙_(y=0)) v_s`; `qS s a = (s_h a_j - s_j a_h, s_h a_k - s_k a_h)` with `(h, j, k)` cyclic.
* `det3c a b c`: the determinant of the first three coordinates.
* `det2_qS`: `det(q_s(a), q_s(b)) = s_h det3c(s, a, b)`.
* `det3_eq_det4`: for `a, b, c` with coordinate sum zero, `det3c(a, b, c) = det(a; b; c; e_j)` for every `j`.
-/

namespace AlonTarsiFourP

open Finset Matrix
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The sum of the representatives. -/
def rsum (x : Fin 4 → ZMod p) : ℕ := ∑ j, (x j).val

/-- `x` is admissible. -/
def adm (x : Fin 4 → ZMod p) : Prop := x = 0 ∨ rsum x = p

open Classical in
/-- `r(x) = 1/∏_j x̄_j!` for admissible `x`, `0` otherwise. -/
noncomputable def rW (x : Fin 4 → ZMod p) : ZMod p :=
  if adm x then (∏ j, (((x j).val)! : ZMod p))⁻¹ else 0

/-- The pivot of `s`. -/
def piv (s : Fin 4 → ZMod p) : Fin 4 := if s 0 ≠ 0 then 0 else if s 1 ≠ 0 then 1 else 2

/-- `v_s = -𝟙 + 4 e_h`. -/
def vS (s : Fin 4 → ZMod p) : Fin 4 → ZMod p := fun t => if t = piv s then 3 else -1

open Classical in
/-- `a_s(x, y) = x + (𝟙_(x=0) - 𝟙_(y=0)) v_s`. -/
noncomputable def aS (s x y : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
  x + ((if x = 0 then 1 else 0) - (if y = 0 then 1 else 0) : ZMod p) • vS s

/-- The two other coordinates in cyclic order. -/
def cyc1 (h : Fin 4) : Fin 4 := if h = 0 then 1 else if h = 1 then 2 else 0
/-- The second of them. -/
def cyc2 (h : Fin 4) : Fin 4 := if h = 0 then 2 else if h = 1 then 0 else 1

/-- `q_s(a) = (s_h a_j - s_j a_h, s_h a_k - s_k a_h)`. -/
def qS (s a : Fin 4 → ZMod p) : ZMod p × ZMod p :=
  (s (piv s) * a (cyc1 (piv s)) - s (cyc1 (piv s)) * a (piv s),
    s (piv s) * a (cyc2 (piv s)) - s (cyc2 (piv s)) * a (piv s))

/-- `det(u, u')` of two vectors in `𝔽_p^2`. -/
def det2 (u u' : ZMod p × ZMod p) : ZMod p := u.1 * u'.2 - u.2 * u'.1

/-- The determinant of the first three coordinates. -/
noncomputable def det3c {K : Type*} [CommRing K] (a b c : Fin 4 → K) : K :=
  Matrix.det (Matrix.of ![![a 0, a 1, a 2], ![b 0, b 1, b 2], ![c 0, c 1, c 2]])

lemma det3_expand {K : Type*} [CommRing K] (a b c : Fin 4 → K) : det3c a b c =
    a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by
  rw [det3c, det_fin_three]; simp

lemma piv_lt (s : Fin 4 → ZMod p) : piv s ≠ 3 := by
  unfold piv; split_ifs <;> decide

lemma piv_cases (s : Fin 4 → ZMod p) : piv s = 0 ∨ piv s = 1 ∨ piv s = 2 := by
  unfold piv; split_ifs <;> simp

lemma det2_qS (s a b : Fin 4 → ZMod p) : det2 (qS s a) (qS s b) = s (piv s) * det3c s a b := by
  rw [det3_expand, det2, qS, qS]
  rcases piv_cases s with h | h | h <;> rw [h] <;> simp [cyc1, cyc2] <;> ring

lemma piv_ne_zero {s : Fin 4 → ZMod p} (hs : ∑ t, s t = 0) (hne : s ≠ 0) : s (piv s) ≠ 0 := by
  intro h
  apply hne
  unfold piv at h
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  split_ifs at h with h0 h1
  · exact absurd h h0
  · exact absurd h h1
  · push Not at h0 h1
    funext t
    fin_cases t <;> simp_all

lemma piv_zero_before {s : Fin 4 → ZMod p} : ∀ t : Fin 4, t.val < (piv s).val → s t = 0 := by
  intro t ht
  unfold piv at ht
  split_ifs at ht with h0 h1
  · simp at ht
  · fin_cases t <;> simp_all
  · fin_cases t <;> simp_all

lemma sum_vS (s : Fin 4 → ZMod p) : ∑ t, vS s t = 0 := by
  rw [Fin.sum_univ_four]
  unfold vS
  have := piv_lt s
  unfold piv at this ⊢
  split_ifs <;> simp_all <;> ring

lemma vS_of_ne {s : Fin 4 → ZMod p} {t : Fin 4} (ht : t ≠ piv s) : vS s t = -1 := by
  simp [vS, ht]

end AlonTarsiFourP
