/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.ResidueWeight

/-!
# The phase functional of the double star (Section 4.4, definitions)

Let `d = k + 1`. The positions of a `d × d` matrix are `Fin d × Fin d`; the double star `𝖳` consists of the positions
in row `0` or column `0`, and `𝖴 = {1, …, k}^2` of the others, indexed by `Fin k × Fin k`.

The paper defines, for normalised seeds `(B_e)` and a form `G` of degree `dp` in the moments,
`ℱ_G((B_e)) = ∑_{r ∈ 𝔽_p^𝖴} [y^p] G(det_𝖠(y_e δ_(r_e) B_e))`. After Lemma 4.7 the moment series of
`det_𝖠(y_e δ_(r_e) B_e)` is `det(y_e E(r_e u) B̂_e(u))` modulo `u^p`, with `E(u) = ∑_(j ≤ b) u^j/j!` and
`B̂_e(u) = 1 + ∑_(j=1)^b z_(e,j) u^j/j!`, where `z_(e,j) = X_j(B_e)`; the paper treats the `z_(e,j)` as independent
variables in Sections 4.4 and 5 (Lemma 4.7, Lemma 5.1, Proposition 5.2). This file defines `ℱ_G` in this form, as a
polynomial in the `z_(e,j)`:

* `PVar p k`: the variables of the coefficient ring, the phases `r_e` (`e ∈ 𝖴`, `Sum.inl`) and the moments
  `z_(e,j)` (`Sum.inr`; only `1 ≤ j ≤ b` occur).
* `phaseVar p k e`: `r_e` for `e ∈ 𝖴` and `0` on `𝖳`.
* `expSeries p c = E(c u)` and `normSeries p k e = B̂_e(u)`.
* `detSeries p k`: `det(y_e E(r_e u) B̂_e(u))`, a polynomial in `u` over the ring of the `y_e`, `r_e`, `z_(e,j)`.
* `momentEval p k G`: `G` evaluated at the scaled moments `Y_i = [u^i] det(...)`; here `G` is a polynomial in the
  moment variables of `Basic/Defs.lean` (`X i` is `Y_i`).
* `phaseFormal p k G = [y^p] G(...)`, a polynomial in the phases and the `z_(e,j)`.
* `phaseF p k G = ℱ_G`: the sum of `phaseFormal p k G` over the phases `r ∈ 𝔽_p^𝖴`.
* `seedMomentVal p a e j = X_j(B_(a_e))` for binary seeds `a_e ⊆ 𝔽_p` (as finite sets), `B_a = a/|a|`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section PhaseFunctional

variable (p k : ℕ)

/-- The variables of the coefficient ring: the phases `r_e`, `e ∈ 𝖴 = Fin k × Fin k`, and the moments `z_(e,j)` of the
normalised seeds. -/
abbrev PVar := (Fin k × Fin k) ⊕ (Fin (k + 1) × Fin (k + 1) × Fin p)

/-- The coefficient ring `𝔽_p[r_e, z_(e,j)]`. -/
abbrev CRing := MvPolynomial (PVar p k) (ZMod p)

/-- The ring of the scalars `y_e` over the coefficient ring. -/
abbrev YRing := MvPolynomial (Fin (k + 1) × Fin (k + 1)) (CRing p k)

/-- The phase `r_e` at a position `e`: a variable for `e ∈ 𝖴` and `0` on the double star `𝖳`. -/
noncomputable def phaseVar (e : Fin (k + 1) × Fin (k + 1)) : CRing p k :=
  if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then X (Sum.inl (e.1.pred h.1, e.2.pred h.2)) else 0

/-- `E(c u) = ∑_(j < p) c^j u^j / j!`. -/
noncomputable def expSeries {R : Type*} [CommRing R] [Algebra (ZMod p) R] (c : R) : Polynomial R :=
  ∑ j : Fin p, Polynomial.C (algebraMap (ZMod p) R (((j : ℕ)! : ZMod p)⁻¹) * c ^ (j : ℕ)) * Polynomial.X ^ (j : ℕ)

/-- The moment series `B̂_e(u) = 1 + ∑_(j=1)^b z_(e,j) u^j / j!` of the normalised seed at `e`. -/
noncomputable def normSeries (e : Fin (k + 1) × Fin (k + 1)) : Polynomial (CRing p k) :=
  1 + ∑ j : Fin p, if (j : ℕ) = 0 then 0 else
    Polynomial.C (C (((j : ℕ)! : ZMod p)⁻¹) * X (Sum.inr (e.1, e.2, j))) * Polynomial.X ^ (j : ℕ)

/-- The entry `y_e E(r_e u) B̂_e(u)`. -/
noncomputable def entrySeries (e : Fin (k + 1) × Fin (k + 1)) : Polynomial (YRing p k) :=
  Polynomial.C (X e) * (expSeries p (phaseVar p k e) * normSeries p k e).map (C : CRing p k →+* YRing p k)

/-- `det(y_e E(r_e u) B̂_e(u))`, a polynomial in `u`. -/
noncomputable def detSeries : Polynomial (YRing p k) :=
  (Matrix.of fun i j => entrySeries p k (i, j)).det

/-- `G` evaluated at the scaled moments `Y_i = [u^i] det(y_e E(r_e u) B̂_e(u))`, `0 ≤ i ≤ b`. -/
noncomputable def momentEval (G : MvPolynomial (Fin p) (ZMod p)) : YRing p k :=
  aeval (fun i : Fin p => (detSeries p k).coeff (i : ℕ)) G

/-- The exponent vector of `∏_e y_e^p`. -/
noncomputable def yTopExp : Fin (k + 1) × Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p

/-- `[y^p] G(det(y_e E(r_e u) B̂_e(u)))`, a polynomial in the phases and the moments of the normalised seeds. -/
noncomputable def phaseFormal (G : MvPolynomial (Fin p) (ZMod p)) : CRing p k :=
  (momentEval p k G).coeff (yTopExp p k)

/-- The substitution of field values `r` for the phases. -/
noncomputable def evalPhases (r : Fin k × Fin k → ZMod p) :
    CRing p k →ₐ[ZMod p] MvPolynomial (Fin (k + 1) × Fin (k + 1) × Fin p) (ZMod p) :=
  aeval (Sum.elim (fun e => C (r e)) X)

/-- The phase functional `ℱ_G = ∑_(r ∈ 𝔽_p^𝖴) [y^p] G(det(y_e E(r_e u) B̂_e(u)))`, as a polynomial in the moments
`z_(e,j)` of the normalised seeds (Section 4.4). -/
noncomputable def phaseF [Fact p.Prime] (G : MvPolynomial (Fin p) (ZMod p)) :
    MvPolynomial (Fin (k + 1) × Fin (k + 1) × Fin p) (ZMod p) :=
  ∑ r : Fin k × Fin k → ZMod p, evalPhases p k r (phaseFormal p k G)

/-- The moment `X_j(B_a)` of the normalised seed `B_a = a/|a|` of a binary seed `a ⊆ 𝔽_p`. -/
noncomputable def normMoment (a : Finset (Fin p)) (j : ℕ) : ZMod p :=
  (a.card : ZMod p)⁻¹ * ∑ t ∈ a, ((t : ℕ) : ZMod p) ^ j

/-- `ℱ_G((B_(a_e)))`: the phase functional at the normalised seeds of binary seeds `a_e`. -/
noncomputable def phaseFAt [Fact p.Prime] (G : MvPolynomial (Fin p) (ZMod p)) (a : Fin (k + 1) × Fin (k + 1) → Finset (Fin p)) :
    ZMod p :=
  eval (fun x => normMoment p (a (x.1, x.2.1)) (x.2.2 : ℕ)) (phaseF p k G)

/-- The weight `w(a) = (-1)^|a| |a|` of a binary seed. -/
def binWeight (a : Finset (Fin p)) : ZMod p := (-1) ^ a.card * (a.card : ZMod p)

/-- A binary seed is nonconstant if it is neither `0` nor `(1, …, 1)`. -/
def IsNonconst (a : Finset (Fin p)) : Prop := a.Nonempty ∧ a ≠ univ

/-- The translate `a + c` of a binary seed. -/
def translate {p : ℕ} (a : Finset (Fin p)) (c : Fin p) : Finset (Fin p) := a.image (· + c)

/-- `𝓑` is a set of representatives of the nonconstant binary seeds modulo translation. -/
def IsBinReps (𝓑 : Finset (Finset (Fin p))) : Prop :=
  (∀ b ∈ 𝓑, IsNonconst p b) ∧
    ∀ a : Finset (Fin p), IsNonconst p a → ∃! b, b ∈ 𝓑 ∧ ∃ c : Fin p, b = translate a c

end PhaseFunctional

end AlonTarsiFourP
