/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.PhaseWeights
import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Wilson

/-!
# A derivation on normalised seeds (Section 5.1)

For field values of the phases the construction of `ℱ_G` takes place over the ring `𝔽_p[z_(e,j)]` of the moments of the
normalised seeds.

* `phaseConst`, `normSeriesZ`, `entryZ`, `detZ`: the entries `E(r_e u) B̂_e(u)` and the determinant series for
  fixed phases `r`.
* `evalPhases_phaseFormal`: evaluating the phases in `[y^p] G(Y)` gives the same construction with constant phases.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

section Fixed

variable (p k : ℕ)

/-- The ring of the moments `z_(e,j)` of the normalised seeds. -/
abbrev ZRing := MvPolynomial (Fin (k + 1) × Fin (k + 1) × Fin p) (ZMod p)

/-- The scalars `y_e` over the moment ring. -/
abbrev SRing := MvPolynomial (Fin (k + 1) × Fin (k + 1)) (ZRing p k)

/-- The value of the phase at a position, for phases `r ∈ 𝔽_p^𝖴` (zero on the double star). -/
def phaseConst (r : Fin k × Fin k → ZMod p) (e : Fin (k + 1) × Fin (k + 1)) : ZMod p :=
  if h : e.1 ≠ 0 ∧ e.2 ≠ 0 then r (uIdx e h) else 0

/-- `B̂_e(u) = 1 + ∑_(j=1)^b z_(e,j) u^j / j!` over the moment ring. -/
noncomputable def normSeriesZ (e : Fin (k + 1) × Fin (k + 1)) : Polynomial (ZRing p k) :=
  1 + ∑ j : Fin p, if (j : ℕ) = 0 then 0 else
    Polynomial.C (C (((j : ℕ)! : ZMod p)⁻¹) * X (e.1, e.2, j)) * Polynomial.X ^ (j : ℕ)

/-- `E(r_e u) B̂_e(u)` for constant phases. -/
noncomputable def entryZ (r : Fin k × Fin k → ZMod p) (e : Fin (k + 1) × Fin (k + 1)) : Polynomial (ZRing p k) :=
  expSeries p (C (phaseConst p k r e) : ZRing p k) * normSeriesZ p k e

/-- `det(y_e E(r_e u) B̂_e(u))` for constant phases. -/
noncomputable def detZ (r : Fin k × Fin k → ZMod p) : Polynomial (SRing p k) :=
  (Matrix.of fun i j => Polynomial.C (X (i, j)) * (entryZ p k r (i, j)).map (C : ZRing p k →+* SRing p k)).det

variable {p k} [Fact p.Prime]

/-- Mapping the coefficients commutes with evaluating a polynomial with coefficients in `𝔽_p`. -/
lemma map_aeval_eq {R R' σ : Type*} [CommRing R] [Algebra (ZMod p) R] [CommRing R'] [Algebra (ZMod p) R']
    (f : R →ₐ[ZMod p] R') (Z : Fin p → MvPolynomial σ R) (G : MvPolynomial (Fin p) (ZMod p)) :
    MvPolynomial.map (f : R →+* R') (aeval Z G) = aeval (fun i => MvPolynomial.map (f : R →+* R') (Z i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
    congr 1
    exact f.commutes a
  | add G G' h h' => rw [map_add, map_add, h, h', map_add]
  | mul_X G i h => rw [map_mul, aeval_X, map_mul, h, map_mul, aeval_X]

lemma map_normSeries_evalPhases (r : Fin k × Fin k → ZMod p) (e : Fin (k + 1) × Fin (k + 1)) :
    (normSeries p k e).map (evalPhases p k r : CRing p k →+* ZRing p k) = normSeriesZ p k e := by
  simp only [normSeries, normSeriesZ, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · simp [Polynomial.map_mul, Polynomial.map_pow, evalPhases]

lemma evalPhases_phaseVar (r : Fin k × Fin k → ZMod p) (e : Fin (k + 1) × Fin (k + 1)) :
    evalPhases p k r (phaseVar p k e) = C (phaseConst p k r e) := by
  by_cases h : e.1 ≠ 0 ∧ e.2 ≠ 0
  · rw [phaseVar_of_mem h, phaseConst, dif_pos h]; simp [evalPhases]
  · rw [phaseVar_of_not_mem h, phaseConst, dif_neg h, map_zero, map_zero]

lemma map_detSeries_evalPhases (r : Fin k × Fin k → ZMod p) :
    (detSeries p k).map (MvPolynomial.map (evalPhases p k r : CRing p k →+* ZRing p k)) = detZ p k r := by
  rw [detSeries, detZ, ← Polynomial.coe_mapRingHom]
  refine (RingHom.map_det (R := Polynomial (YRing p k)) (S := Polynomial (SRing p k))
    (Polynomial.mapRingHom (MvPolynomial.map (evalPhases p k r : CRing p k →+* ZRing p k))) _).trans
    (congr_arg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial (SRing p k)) => M.det) ?_)
  have hcomp : (MvPolynomial.map (evalPhases p k r : CRing p k →+* ZRing p k)).comp (C : CRing p k →+* YRing p k) =
      (C : ZRing p k →+* SRing p k).comp (evalPhases p k r : CRing p k →+* ZRing p k) := by
    ext <;> simp
  ext i j : 2
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom, entrySeries,
    entryZ, Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_X, Polynomial.map_map, hcomp]
  rw [← Polynomial.map_map, ← Polynomial.map_map, map_expSeries, evalPhases_phaseVar, map_normSeries_evalPhases]

/-- Evaluating the phases in `[y^p] G(Y)` gives the construction with constant phases. -/
lemma evalPhases_phaseFormal (r : Fin k × Fin k → ZMod p) (G : MvPolynomial (Fin p) (ZMod p)) :
    evalPhases p k r (phaseFormal p k G) =
      (aeval (fun i : Fin p => (detZ p k r).coeff (i : ℕ)) G).coeff (yTopExp p k) := by
  have h1 : evalPhases p k r ((momentEval p k G).coeff (yTopExp p k)) =
      (MvPolynomial.map (evalPhases p k r : CRing p k →+* ZRing p k) (momentEval p k G)).coeff (yTopExp p k) := by
    rw [MvPolynomial.coeff_map]; rfl
  have h2 : (fun i : Fin p => MvPolynomial.map (evalPhases p k r : CRing p k →+* ZRing p k)
      ((detSeries p k).coeff (i : ℕ))) = fun i : Fin p => (detZ p k r).coeff (i : ℕ) := by
    funext i
    rw [← map_detSeries_evalPhases, Polynomial.coeff_map]
  rw [phaseFormal, h1, momentEval, map_aeval_eq, h2]

end Fixed

section Derivation

/-- The commutative ring structure of the dual numbers over the moment ring (registered once, so that instance
search for polynomial rings over it stays short). -/
noncomputable instance instCommRingDualZRing (p k : ℕ) : CommRing (DualNumber (ZRing p k)) := inferInstance

variable {p k : ℕ} [hp : Fact p.Prime]

/-- The index `1 : Fin p`. -/
def oneFin (p : ℕ) [hp : Fact p.Prime] : Fin p := ⟨1, hp.out.one_lt⟩

/-- `z_(e,j+1)`, with `z_(e,p) = z_(e,1)`. -/
noncomputable def zNext (x : Fin (k + 1) × Fin (k + 1) × Fin p) : ZRing p k :=
  if h : (x.2.2 : ℕ) + 1 < p then X (x.1, x.2.1, ⟨(x.2.2 : ℕ) + 1, h⟩) else X (x.1, x.2.1, oneFin p)

/-- The values `ℰ z_(e,j) = z_(e,j+1) - z_(e,1) z_(e,j)` (`1 ≤ j ≤ b`, `z_(e,p) = z_(e,1)`), and `0` for `j = 0`. -/
noncomputable def calEval (x : Fin (k + 1) × Fin (k + 1) × Fin p) : ZRing p k :=
  if (x.2.2 : ℕ) = 0 then 0 else zNext x - X (x.1, x.2.1, oneFin p) * X x

/-- The derivation `ℰ` of Section 5.1 on the polynomial ring of the moments of the normalised seeds. -/
noncomputable def calE (p k : ℕ) [Fact p.Prime] : Derivation (ZMod p) (ZRing p k) (ZRing p k) :=
  MvPolynomial.mkDerivation (ZMod p) calEval

open DualNumber TrivSqZeroExt

/-- The infinitesimal substitution `z ↦ z + ε ℰ z`. -/
noncomputable def calPhi : ZRing p k →ₐ[ZMod p] DualNumber (ZRing p k) :=
  aeval fun x => inl (X x) + ε * inl (calEval x)

lemma calPhi_fst (P : ZRing p k) : (calPhi P).fst = P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [calPhi, aeval_C, TrivSqZeroExt.algebraMap_eq_inl', fst_inl, MvPolynomial.algebraMap_eq]
  | add P Q h h' => rw [map_add, fst_add, h, h']
  | mul_X P x h => simp [calPhi, h] at *

lemma calPhi_snd (P : ZRing p k) : (calPhi P).snd = calE p k P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [calPhi, aeval_C, TrivSqZeroExt.algebraMap_eq_inl', snd_inl, ← MvPolynomial.algebraMap_eq,
      Derivation.map_algebraMap]
  | add P Q h h' => rw [map_add, snd_add, h, h', map_add]
  | mul_X P x h =>
    rw [map_mul, DualNumber.snd_mul, h, calPhi_fst, Derivation.leibniz]
    simp [calPhi, calE, MvPolynomial.mkDerivation_X]
    ring

end Derivation

section EntryIdentity

variable {p k : ℕ} [hp : Fact p.Prime]

open DualNumber TrivSqZeroExt

/-- `F ≡ G` modulo `u^p`. -/
def ModU (p : ℕ) {R : Type*} [CommRing R] (F G : Polynomial R) : Prop := (Polynomial.X : Polynomial R) ^ p ∣ F - G

/-- The operator `𝒟 F = F' - F'(0) u^b`, which describes the action of `R + T` on moment series. -/
noncomputable def Dop (p : ℕ) {R : Type*} [CommRing R] (F : Polynomial R) : Polynomial R :=
  Polynomial.derivative F - Polynomial.C ((Polynomial.derivative F).coeff 0) * Polynomial.X ^ (p - 1)

lemma normSeriesZ_coeff (e : Fin (k + 1) × Fin (k + 1)) (n : ℕ) :
    (normSeriesZ p k e).coeff n = if n = 0 then 1 else if h : n < p then
      MvPolynomial.C (((n ! : ℕ) : ZMod p)⁻¹) * MvPolynomial.X (e.1, e.2, ⟨n, h⟩) else 0 := by
  classical
  rw [normSeriesZ, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_zero, add_zero]
    intro j _
    split_ifs with hj
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
  · rw [if_neg h0, if_neg h0, zero_add]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · rw [if_neg h0, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro j _ hj
        split_ifs
        · simp
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h'; exact hj (Fin.ext h'.symm)
      · simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · simp
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro h'; exact hn (h' ▸ j.isLt)

lemma calPhi_eq (P : ZRing p k) : calPhi P = inl P + ε * inl (calE p k P) := by
  ext
  · simp [calPhi_fst]
  · simp [calPhi_snd]


/-- The series `W = B̂' - z_1 B̂ + (z_1/b!) u^b`, the coefficientwise image of `B̂` under `ℰ`. -/
noncomputable def Wser (e : Fin (k + 1) × Fin (k + 1)) : Polynomial (ZRing p k) :=
  Polynomial.derivative (normSeriesZ p k e) -
    Polynomial.C (MvPolynomial.X (e.1, e.2, oneFin p)) * normSeriesZ p k e +
    Polynomial.C (MvPolynomial.C (((p - 1)! : ZMod p)⁻¹) * MvPolynomial.X (e.1, e.2, oneFin p)) *
      Polynomial.X ^ (p - 1)

lemma calE_C_mul_X (a : ZMod p) (x : Fin (k + 1) × Fin (k + 1) × Fin p) :
    calE p k (MvPolynomial.C a * MvPolynomial.X x) = MvPolynomial.C a * calEval x := by
  rw [Derivation.leibniz, calE, MvPolynomial.mkDerivation_X, ← MvPolynomial.algebraMap_eq,
    Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

lemma factorial_ne_zero_of_lt {n : ℕ} (hn : n < p) : ((n ! : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)

lemma calE_normSeriesZ_coeff (e : Fin (k + 1) × Fin (k + 1)) (n : ℕ) :
    calE p k ((normSeriesZ p k e).coeff n) = (Wser e).coeff n := by
  classical
  have hp1 := hp.out.one_lt
  rw [Wser, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul_X_pow, normSeriesZ_coeff, normSeriesZ_coeff]
  by_cases h0 : n = 0
  · subst h0
    have h1 : (0 : ℕ) + 1 ≠ 0 := by omega
    rw [if_pos rfl, if_neg h1, dif_pos (by omega), if_neg (by omega : ¬ (0 = p - 1))]
    rw [show ((⟨0 + 1, by omega⟩ : Fin p)) = oneFin p from rfl]
    simp
  · rw [if_neg h0, if_neg (by omega : n + 1 ≠ 0)]
    by_cases hn : n + 1 < p
    · rw [dif_pos hn, dif_pos (by omega), if_neg (by omega), calE_C_mul_X, calEval, if_neg h0, zNext,
        dif_pos hn]
      have hf := factorial_ne_zero_of_lt (p := p) hn
      have hf' := factorial_ne_zero_of_lt (p := p) (n := n) (by omega)
      have hfac : (((n + 1)! : ℕ) : ZMod p)⁻¹ * ((n : ZMod p) + 1) = ((n ! : ℕ) : ZMod p)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n : ZMod p) + 1) ≠ 0 := by
          have := hf
          rw [Nat.factorial_succ, Nat.cast_mul] at this
          exact_mod_cast left_ne_zero_of_mul this
        push_cast
        field_simp
      simp only [mul_sub]
      rw [← hfac]
      simp only [map_mul, map_add, map_one, map_natCast]
      ring
    · by_cases hb : n = p - 1
      · rw [dif_neg hn, dif_pos (by omega), if_pos hb, calE_C_mul_X, calEval, if_neg h0, zNext, dif_neg hn]
        have : (⟨n, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext hb
        subst hb
        simp only [zero_mul, zero_sub, mul_sub]
        ring
      · rw [dif_neg hn, dif_neg (by omega), if_neg hb]
        simp


lemma expSeries_C_coeff (c : ZMod p) (n : ℕ) : (expSeries p (MvPolynomial.C c : ZRing p k)).coeff n =
    if n < p then MvPolynomial.C (((n ! : ℕ) : ZMod p)⁻¹ * c ^ n) else 0 := by
  rw [expSeries_coeff]
  split_ifs
  · rw [MvPolynomial.algebraMap_eq, ← map_pow, ← map_mul]
  · rfl

lemma inv_factorial_pred : (((p - 1)! : ℕ) : ZMod p)⁻¹ = -1 := by
  rw [ZMod.wilsons_lemma, inv_neg, inv_one]

/-- `E(cu)' = c E(cu) + c u^b` for `c ∈ 𝔽_p` (since `c^p = c` and `1/b! = -1`). -/
lemma expSeries_derivative (c : ZMod p) :
    Polynomial.derivative (expSeries p (MvPolynomial.C c : ZRing p k)) =
      Polynomial.C (MvPolynomial.C c) * expSeries p (MvPolynomial.C c : ZRing p k) +
        Polynomial.C (MvPolynomial.C c) * Polynomial.X ^ (p - 1) := by
  have hp1 := hp.out.one_lt
  ext n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, expSeries_C_coeff, expSeries_C_coeff]
  by_cases hn : n + 1 < p
  · rw [if_pos hn, if_pos (by omega), if_neg (by omega), mul_zero, add_zero]
    have hf := factorial_ne_zero_of_lt (p := p) hn
    have hn1 : ((n : ZMod p) + 1) ≠ 0 := by
      have := hf
      rw [Nat.factorial_succ, Nat.cast_mul] at this
      exact_mod_cast left_ne_zero_of_mul this
    rw [← map_natCast (MvPolynomial.C : ZMod p →+* ZRing p k), ← map_one (MvPolynomial.C : ZMod p →+* ZRing p k),
      ← map_add, ← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp
  · by_cases hb : n = p - 1
    · subst hb
      rw [if_neg (by omega), if_pos (by omega), if_pos rfl, zero_mul, mul_one, inv_factorial_pred]
      rw [← map_mul, ← map_add]
      have : c * (-1 * c ^ (p - 1)) + c = 0 := by
        have h := ZMod.pow_card c
        have : c ^ p = c * c ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp1.le]
        linear_combination this - h
      rw [this, map_zero]
    · rw [if_neg hn, if_neg (by omega), if_neg hb]
      simp

lemma normSeriesZ_coeff_zero (e : Fin (k + 1) × Fin (k + 1)) : (normSeriesZ p k e).coeff 0 = 1 := by
  rw [normSeriesZ_coeff, if_pos rfl]

lemma normSeriesZ_coeff_one (e : Fin (k + 1) × Fin (k + 1)) :
    (normSeriesZ p k e).coeff 1 = MvPolynomial.X (e.1, e.2, oneFin p) := by
  rw [normSeriesZ_coeff, if_neg one_ne_zero, dif_pos hp.out.one_lt]
  simp [oneFin]

lemma expSeries_C_coeff_zero (c : ZMod p) : (expSeries p (MvPolynomial.C c : ZRing p k)).coeff 0 = 1 := by
  rw [expSeries_C_coeff, if_pos hp.out.pos]; simp

lemma expSeries_C_coeff_one (c : ZMod p) :
    (expSeries p (MvPolynomial.C c : ZRing p k)).coeff 1 = MvPolynomial.C c := by
  rw [expSeries_C_coeff, if_pos hp.out.one_lt]; simp

/-- The key identity behind Lemma 5.1, for one entry: with `L = E(cu) B̂(u)` and `s = c + z_1`,
`s L + E W - 𝒟 L = -u^b (z_1 (E - 1) + c (B̂ - 1))`, a multiple of `u^p`. -/
lemma entry_key (c : ZMod p) (e : Fin (k + 1) × Fin (k + 1)) :
    Polynomial.C (MvPolynomial.C c + MvPolynomial.X (e.1, e.2, oneFin p)) *
        (expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e) +
      expSeries p (MvPolynomial.C c : ZRing p k) * Wser e -
        Dop p (expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e) =
      Polynomial.X ^ (p - 1) * (Polynomial.C (-MvPolynomial.X (e.1, e.2, oneFin p)) *
        (expSeries p (MvPolynomial.C c : ZRing p k) - 1) +
          Polynomial.C (MvPolynomial.C (-c)) * (normSeriesZ p k e - 1)) := by
  have h1 : (Polynomial.derivative (expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e)).coeff 0 =
      MvPolynomial.C c + MvPolynomial.X (e.1, e.2, oneFin p) := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp only [zero_add, Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map,
      expSeries_C_coeff_zero, expSeries_C_coeff_one, normSeriesZ_coeff_one]
    rw [show (Function.Embedding.refl ℕ) 0 = 0 from rfl, normSeriesZ_coeff_zero]
    push_cast
    ring
  rw [Dop, h1, Polynomial.derivative_mul, expSeries_derivative, Wser, inv_factorial_pred]
  simp only [map_mul, map_neg, map_one, map_add, Polynomial.C_neg, Polynomial.C_1]
  ring


lemma calPhi_C (a : ZMod p) : calPhi (MvPolynomial.C a : ZRing p k) = inl (MvPolynomial.C a) := by
  rw [calPhi_eq, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  simp

/-- `B̂^Φ = B̂ + ε W`. -/
lemma map_calPhi_normSeriesZ (e : Fin (k + 1) × Fin (k + 1)) :
    (normSeriesZ p k e).map ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k)) =
      (normSeriesZ p k e).map (algebraMap (ZRing p k) (DualNumber (ZRing p k))) +
        Polynomial.C ε * (Wser e).map (algebraMap (ZRing p k) (DualNumber (ZRing p k))) := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, AlgHom.coe_toRingHom, calPhi_eq, calE_normSeriesZ_coeff,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- `E(cu)^Φ = E(cu)`. -/
lemma map_calPhi_expSeries (c : ZMod p) :
    (expSeries p (MvPolynomial.C c : ZRing p k)).map ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k)) =
      (expSeries p (MvPolynomial.C c : ZRing p k)).map (algebraMap (ZRing p k) (DualNumber (ZRing p k))) := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_map, expSeries_C_coeff]
  split_ifs
  · rw [AlgHom.coe_toRingHom, calPhi_C, TrivSqZeroExt.algebraMap_eq_inl]
  · simp

/-- **The entry identity behind Lemma 5.1**: with `L = E(cu) B̂(u)` and `s = c + z_1`,
`(1 + ε s) L^Φ ≡ L + ε 𝒟 L` modulo `u^p`. -/
theorem entry_identity (c : ZMod p) (e : Fin (k + 1) × Fin (k + 1)) :
    ModU p (Polynomial.C (1 + ε * inl (MvPolynomial.C c + MvPolynomial.X (e.1, e.2, oneFin p))) *
        (expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e).map
          ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k)))
      ((expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e).map
          (algebraMap (ZRing p k) (DualNumber (ZRing p k))) +
        Polynomial.C ε * (Dop p (expSeries p (MvPolynomial.C c : ZRing p k) * normSeriesZ p k e)).map
          (algebraMap (ZRing p k) (DualNumber (ZRing p k)))) := by
  set ι := algebraMap (ZRing p k) (DualNumber (ZRing p k))
  set E := expSeries p (MvPolynomial.C c : ZRing p k)
  set N := normSeriesZ p k e
  set s := MvPolynomial.C c + MvPolynomial.X (e.1, e.2, oneFin p)
  have hεε : (Polynomial.C ε : Polynomial (DualNumber (ZRing p k))) * Polynomial.C ε = 0 := by
    rw [← Polynomial.C_mul, eps_mul_eps, map_zero]
  have hs : Polynomial.C (1 + ε * inl s) = 1 + Polynomial.C ε * (Polynomial.C s).map ι := by
    rw [Polynomial.map_C, map_add, map_one, map_mul, TrivSqZeroExt.algebraMap_eq_inl]
  rw [ModU, Polynomial.map_mul, map_calPhi_expSeries, map_calPhi_normSeriesZ, hs]
  have : (1 + Polynomial.C ε * (Polynomial.C s).map ι) * (E.map ι * (N.map ι + Polynomial.C ε * (Wser e).map ι)) -
      ((E * N).map ι + Polynomial.C ε * (Dop p (E * N)).map ι) =
      Polynomial.C ε * (Polynomial.C s * (E * N) + E * Wser e - Dop p (E * N)).map ι := by
    have h : (1 + Polynomial.C ε * (Polynomial.C s).map ι) * (E.map ι * (N.map ι + Polynomial.C ε * (Wser e).map ι)) -
        ((E * N).map ι + Polynomial.C ε * (Dop p (E * N)).map ι) =
        Polynomial.C ε * (Polynomial.C s * (E * N) + E * Wser e - Dop p (E * N)).map ι +
          (Polynomial.C ε * Polynomial.C ε) * ((Polynomial.C s).map ι * E.map ι * (Wser e).map ι) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add]
      ring
    rw [h, hεε, zero_mul, add_zero]
  rw [this, entry_key]
  apply Dvd.dvd.mul_left
  rw [show (Polynomial.X : Polynomial (DualNumber (ZRing p k))) ^ p =
    ((Polynomial.X : Polynomial (ZRing p k)) ^ p).map ι by simp]
  apply Polynomial.map_dvd
  have hp1 := hp.out.one_lt
  have hX : (Polynomial.X : Polynomial (ZRing p k)) ^ p = Polynomial.X ^ (p - 1) * Polynomial.X := by
    rw [← pow_succ, Nat.sub_add_cancel hp1.le]
  rw [hX]
  apply mul_dvd_mul_left
  apply dvd_add
  · apply Dvd.dvd.mul_left
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, expSeries_C_coeff_zero, Polynomial.coeff_one_zero, sub_self]
  · apply Dvd.dvd.mul_left
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, normSeriesZ_coeff_zero, Polynomial.coeff_one_zero, sub_self]

end EntryIdentity

section Tmap

variable {p : ℕ} [hp : Fact p.Prime]

open DualNumber TrivSqZeroExt

lemma ModU.refl {R : Type*} [CommRing R] (F : Polynomial R) : ModU p F F := by simp [ModU]

lemma ModU.symm {R : Type*} [CommRing R] {F G : Polynomial R} (h : ModU p F G) : ModU p G F := by
  rw [ModU] at *; rw [← neg_sub]; exact (dvd_neg).mpr h

lemma ModU.trans {R : Type*} [CommRing R] {F G H : Polynomial R} (h : ModU p F G) (h' : ModU p G H) :
    ModU p F H := by
  rw [ModU] at *
  have := dvd_add h h'
  rwa [sub_add_sub_cancel] at this

lemma ModU.add {R : Type*} [CommRing R] {F F' G G' : Polynomial R} (h : ModU p F F') (h' : ModU p G G') :
    ModU p (F + G) (F' + G') := by
  rw [ModU] at *
  rw [show F + G - (F' + G') = (F - F') + (G - G') by ring]
  exact dvd_add h h'

lemma ModU.mul {R : Type*} [CommRing R] {F F' G G' : Polynomial R} (h : ModU p F F') (h' : ModU p G G') :
    ModU p (F * G) (F' * G') := by
  rw [ModU] at *
  rw [show F * G - F' * G' = (F - F') * G + F' * (G - G') by ring]
  exact dvd_add (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_left h' _)

lemma ModU.sum {R ι : Type*} [CommRing R] (s : Finset ι) {F F' : ι → Polynomial R}
    (h : ∀ i ∈ s, ModU p (F i) (F' i)) : ModU p (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  rw [ModU, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi => h i hi

lemma ModU.prod {R ι : Type*} [CommRing R] (s : Finset ι) {F F' : ι → Polynomial R}
    (h : ∀ i ∈ s, ModU p (F i) (F' i)) : ModU p (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ModU.refl _
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ModU.coeff_eq {R : Type*} [CommRing R] {F G : Polynomial R} (h : ModU p F G) {n : ℕ} (hn : n < p) :
    F.coeff n = G.coeff n := by
  rw [ModU, Polynomial.X_pow_dvd_iff] at h
  have := h n hn
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-- Congruent matrices have congruent determinants. -/
lemma ModU.det {R : Type*} [CommRing R] {m : ℕ} {M M' : Matrix (Fin m) (Fin m) (Polynomial R)}
    (h : ∀ i j, ModU p (M i j) (M' i j)) : ModU p M.det M'.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact ModU.sum _ fun σ _ => (ModU.refl _).mul (ModU.prod _ fun i _ => h _ _)

lemma Dop_add {R : Type*} [CommRing R] (F G : Polynomial R) : Dop p (F + G) = Dop p F + Dop p G := by
  simp only [Dop, Polynomial.derivative_add, Polynomial.coeff_add, map_add]
  ring

lemma Dop_C_mul {R : Type*} [CommRing R] (a : R) (F : Polynomial R) :
    Dop p (Polynomial.C a * F) = Polynomial.C a * Dop p F := by
  simp only [Dop, Polynomial.derivative_C_mul, Polynomial.coeff_C_mul, map_mul]
  ring

lemma Dop_one {R : Type*} [CommRing R] : Dop p (1 : Polynomial R) = 0 := by
  simp [Dop]

lemma Dop_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (F : Polynomial R) :
    Dop p (F.map f) = (Dop p F).map f := by
  simp only [Dop, Polynomial.derivative_map, Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- `𝒟` is a derivation modulo `u^p`. -/
lemma Dop_mul {R : Type*} [CommRing R] (F G : Polynomial R) :
    ModU p (Dop p (F * G)) (Dop p F * G + F * Dop p G) := by
  have hp1 := hp.out.one_lt
  have h0 : (Polynomial.derivative (F * G)).coeff 0 =
      (Polynomial.derivative F).coeff 0 * G.coeff 0 + F.coeff 0 * (Polynomial.derivative G).coeff 0 := by
    rw [Polynomial.derivative_mul, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
  have hX : (Polynomial.X : Polynomial R) ^ p = Polynomial.X ^ (p - 1) * Polynomial.X := by
    rw [← pow_succ, Nat.sub_add_cancel hp1.le]
  rw [ModU, Dop, Dop, Dop, h0, Polynomial.derivative_mul]
  have : Polynomial.derivative F * G + F * Polynomial.derivative G -
      Polynomial.C ((Polynomial.derivative F).coeff 0 * G.coeff 0 + F.coeff 0 * (Polynomial.derivative G).coeff 0) *
        Polynomial.X ^ (p - 1) -
      ((Polynomial.derivative F - Polynomial.C ((Polynomial.derivative F).coeff 0) * Polynomial.X ^ (p - 1)) * G +
        F * (Polynomial.derivative G - Polynomial.C ((Polynomial.derivative G).coeff 0) * Polynomial.X ^ (p - 1))) =
      Polynomial.X ^ (p - 1) * (Polynomial.C ((Polynomial.derivative F).coeff 0) * (G - Polynomial.C (G.coeff 0)) +
        Polynomial.C ((Polynomial.derivative G).coeff 0) * (F - Polynomial.C (F.coeff 0))) := by
    simp only [map_add, map_mul]
    ring
  rw [this, hX]
  apply mul_dvd_mul_left
  apply dvd_add
  · apply Dvd.dvd.mul_left
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  · apply Dvd.dvd.mul_left
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]


section Generic

variable {R R' : Type*} [CommRing R] [CommRing R'] (ι : R →+* R') (ε' : R')

/-- `T F = F + ε' 𝒟 F` (after the coefficient map `ι`); with `ε'^2 = 0` this is a ring homomorphism modulo
`u^p`. -/
noncomputable def Tmap (p : ℕ) (F : Polynomial R) : Polynomial R' :=
  F.map ι + Polynomial.C ε' * (Dop p F).map ι

lemma Tmap_add (F G : Polynomial R) : Tmap ι ε' p (F + G) = Tmap ι ε' p F + Tmap ι ε' p G := by
  simp only [Tmap, Polynomial.map_add, Dop_add]
  ring

lemma Tmap_C_mul (a : R) (F : Polynomial R) :
    Tmap ι ε' p (Polynomial.C a * F) = Polynomial.C (ι a) * Tmap ι ε' p F := by
  simp only [Tmap, Polynomial.map_mul, Dop_C_mul, Polynomial.map_C]
  ring

lemma Tmap_one : Tmap ι ε' p (1 : Polynomial R) = 1 := by
  simp [Tmap, Dop_one]

variable {ι ε'}

lemma Tmap_mul (hε : ε' * ε' = 0) (F G : Polynomial R) :
    ModU p (Tmap ι ε' p (F * G)) (Tmap ι ε' p F * Tmap ι ε' p G) := by
  have h : Tmap ι ε' p (F * G) - Tmap ι ε' p F * Tmap ι ε' p G =
      Polynomial.C ε' * (Dop p (F * G) - (Dop p F * G + F * Dop p G)).map ι -
        Polynomial.C (ε' * ε') * ((Dop p F).map ι * (Dop p G).map ι) := by
    simp only [Tmap, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, map_mul]
    ring
  rw [ModU, h, hε, map_zero, zero_mul, sub_zero]
  apply Dvd.dvd.mul_left
  rw [show (Polynomial.X : Polynomial R') ^ p = ((Polynomial.X : Polynomial R) ^ p).map ι by simp]
  exact Polynomial.map_dvd _ (Dop_mul F G)

lemma Tmap_prod (hε : ε' * ε' = 0) {κ : Type*} (s : Finset κ) (F : κ → Polynomial R) :
    ModU p (Tmap ι ε' p (∏ i ∈ s, F i)) (∏ i ∈ s, Tmap ι ε' p (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Tmap_one]; exact ModU.refl _
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (Tmap_mul hε _ _).trans ((ModU.refl _).mul ih)

lemma Tmap_sum {κ : Type*} (s : Finset κ) (F : κ → Polynomial R) :
    Tmap ι ε' p (∑ i ∈ s, F i) = ∑ i ∈ s, Tmap ι ε' p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tmap, Dop]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Tmap_add, ih]

/-- `T` commutes with determinants modulo `u^p`. -/
lemma Tmap_det (hε : ε' * ε' = 0) {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    ModU p (Matrix.of fun i j => Tmap ι ε' p (M i j)).det (Tmap ι ε' p M.det) := by
  rw [Matrix.det_apply', Matrix.det_apply', Tmap_sum]
  refine ModU.sum _ fun σ _ => ?_
  have hc : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial R)) = Polynomial.C (((Equiv.Perm.sign σ : ℤ) : R)) := by
    simp
  rw [hc, Tmap_C_mul, map_intCast, ← Polynomial.C_eq_intCast]
  exact (ModU.refl _).mul (Tmap_prod hε _ _).symm

end Generic

end Tmap

section Lemma51

variable {p k : ℕ} [hp : Fact p.Prime]

open DualNumber TrivSqZeroExt

/-- The coefficient map `ι : 𝔽_p[y, z] → (𝔽_p[z][ε])[y]`. -/
noncomputable abbrev iotaS : SRing p k →+* MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)) :=
  MvPolynomial.map (algebraMap (ZRing p k) (DualNumber (ZRing p k)))

/-- The coefficient map `z ↦ z + ε ℰ z` on `𝔽_p[z][y]`. -/
noncomputable abbrev phiS : SRing p k →+* MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)) :=
  MvPolynomial.map ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k))

/-- The scalar `s_e = r_e + z_(e,1)`. -/
noncomputable def sScal (r : Fin k × Fin k → ZMod p) (e : Fin (k + 1) × Fin (k + 1)) : ZRing p k :=
  MvPolynomial.C (phaseConst p k r e) + MvPolynomial.X (e.1, e.2, oneFin p)

/-- The rescaling `y_e ↦ (1 + ε s_e) y_e`. -/
noncomputable def rescale (r : Fin k × Fin k → ZMod p) :
    MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)) →ₐ[DualNumber (ZRing p k)]
      MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)) :=
  aeval fun e => MvPolynomial.C (1 + ε * inl (sScal r e)) * X e

lemma one_add_eps_pow (x : ZRing p k) (n : ℕ) : (1 + ε * inl x : DualNumber (ZRing p k)) ^ n = 1 + (n : DualNumber (ZRing p k)) * (ε * inl x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have : (ε * inl x) * (ε * inl x) = (0 : DualNumber (ZRing p k)) := by
      rw [mul_mul_mul_comm, eps_mul_eps, zero_mul]
    push_cast
    linear_combination (n : DualNumber (ZRing p k)) * this

lemma natCast_p_dual : ((p : ℕ) : DualNumber (ZRing p k)) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (DualNumber (ZRing p k))), ZMod.natCast_self, map_zero]

lemma rescale_monomial (r : Fin k × Fin k → ZMod p) (m : Fin (k + 1) × Fin (k + 1) →₀ ℕ)
    (a : DualNumber (ZRing p k)) :
    rescale r (monomial m a) = monomial m (a * ∏ e, (1 + ε * inl (sScal r e)) ^ m e) := by
  rw [rescale, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, MvPolynomial.algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_mul]
  ring

/-- The rescaling does not change the coefficient of `∏_e y_e^p`. -/
lemma coeff_rescale_top (r : Fin k × Fin k → ZMod p) (F : MvPolynomial (Fin (k + 1) × Fin (k + 1))
    (DualNumber (ZRing p k))) : (rescale r F).coeff (yTopExp p k) = F.coeff (yTopExp p k) := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [rescale_monomial, coeff_monomial]
  rw [Finset.sum_eq_single (yTopExp p k)]
  · rw [if_pos rfl]
    have : ∀ e, (1 + ε * inl (sScal r e) : DualNumber (ZRing p k)) ^ (yTopExp p k) e = 1 := by
      intro e
      rw [show (yTopExp p k) e = p from rfl, one_add_eps_pow, natCast_p_dual, zero_mul, add_zero]
    simp [this]
  · intro m _ hm; rw [if_neg hm]
  · intro h; rw [if_pos rfl, Finsupp.notMem_support_iff.mp h, zero_mul]


lemma ModU.map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {F G : Polynomial R} (h : ModU p F G) :
    ModU p (F.map f) (G.map f) := by
  rw [ModU] at *
  rw [← Polynomial.map_sub, show (Polynomial.X : Polynomial R') ^ p = ((Polynomial.X : Polynomial R) ^ p).map f by
    simp]
  exact Polynomial.map_dvd f h

/-- The matrix of `y_e E(r_e u) B̂_e(u)` over `𝔽_p[z][y]`; its determinant is `detZ r`. -/
noncomputable def MmatD (r : Fin k × Fin k → ZMod p) : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial (SRing p k)) :=
  Matrix.of fun i j => Polynomial.C (X (i, j)) * (entryZ p k r (i, j)).map (C : ZRing p k →+* SRing p k)

/-- The matrix of `(1 + ε s_e) y_e (E(r_e u) B̂_e(u))^Φ`. -/
noncomputable def Nmat (r : Fin k × Fin k → ZMod p) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial (MvPolynomial (Fin (k + 1) × Fin (k + 1))
      (DualNumber (ZRing p k)))) :=
  Matrix.of fun i j => Polynomial.C (MvPolynomial.C (1 + ε * inl (sScal r (i, j))) * X (i, j)) *
    (entryZ p k r (i, j)).map ((MvPolynomial.C : DualNumber (ZRing p k) →+* _).comp
      ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k)))

lemma detZ_eq_det_Mmat (r : Fin k × Fin k → ZMod p) : detZ p k r = (MmatD r).det := rfl

lemma epsS_sq : (MvPolynomial.C ε : MvPolynomial (Fin (k + 1) × Fin (k + 1))
    (DualNumber (ZRing p k))) * MvPolynomial.C ε = 0 := by
  rw [← MvPolynomial.C_mul, eps_mul_eps, map_zero]

/-- (E6) The rescaled `Φ`-entries are `T` of the entries modulo `u^p`, hence so are the determinants. -/
lemma Nmat_det_modU (r : Fin k × Fin k → ZMod p) :
    ModU p (Nmat r).det (Tmap (iotaS (p := p) (k := k)) (MvPolynomial.C ε) p (detZ p k r)) := by
  rw [detZ_eq_det_Mmat]
  refine (ModU.det fun i j => ?_).trans (Tmap_det epsS_sq (MmatD r))
  simp only [Nmat, MmatD, Matrix.of_apply]
  rw [Tmap_C_mul, iotaS, MvPolynomial.map_X]
  have hent := ModU.map (MvPolynomial.C : DualNumber (ZRing p k) →+*
    MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)))
    (entry_identity (p := p) (k := k) (phaseConst p k r (i, j)) (i, j))
  have hT : Tmap (iotaS (p := p) (k := k)) (MvPolynomial.C ε) p
      ((entryZ p k r (i, j)).map (C : ZRing p k →+* SRing p k)) =
      ((entryZ p k r (i, j)).map (algebraMap (ZRing p k) (DualNumber (ZRing p k))) +
        Polynomial.C ε * (Dop p (entryZ p k r (i, j))).map (algebraMap (ZRing p k) (DualNumber (ZRing p k)))).map
          (MvPolynomial.C : DualNumber (ZRing p k) →+* _) := by
    rw [Tmap, Dop_map, Polynomial.map_map, Polynomial.map_map, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map, Polynomial.map_map]
    have : (iotaS (p := p) (k := k)).comp (C : ZRing p k →+* SRing p k) =
        (MvPolynomial.C : DualNumber (ZRing p k) →+* _).comp (algebraMap (ZRing p k) (DualNumber (ZRing p k))) := by
      ext a <;> simp
    rw [this]
  rw [hT]
  have hN : Polynomial.C (MvPolynomial.C (1 + ε * inl (sScal r (i, j))) * X (i, j)) *
      (entryZ p k r (i, j)).map ((MvPolynomial.C : DualNumber (ZRing p k) →+* _).comp
        ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k))) =
      Polynomial.C (X (i, j)) * (Polynomial.C (1 + ε * inl (sScal r (i, j))) *
        (entryZ p k r (i, j)).map ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k))).map
          (MvPolynomial.C : DualNumber (ZRing p k) →+* _) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, Polynomial.C_mul]
    ring
  rw [hN]
  exact (ModU.refl _).mul hent


/-- (E7) Rescaling the `Φ`-image of the determinant series gives the determinant of the rescaled `Φ`-entries. -/
lemma rescale_phiS_detZ (r : Fin k × Fin k → ZMod p) (n : ℕ) :
    rescale r (phiS (p := p) (k := k) ((detZ p k r).coeff n)) = (Nmat r).det.coeff n := by
  set g : SRing p k →+* MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)) :=
    ((rescale r : _ →ₐ[DualNumber (ZRing p k)] _) : _ →+* _).comp (phiS (p := p) (k := k)) with hg
  have h1 : rescale r (phiS (p := p) (k := k) ((detZ p k r).coeff n)) = ((detZ p k r).map g).coeff n := by
    rw [Polynomial.coeff_map]; rfl
  rw [h1, detZ_eq_det_Mmat]
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det (R := Polynomial (SRing p k))
    (S := Polynomial (MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k))))]
  suffices hM : (Polynomial.mapRingHom g).mapMatrix (MmatD r) = Nmat r by rw [hM]
  refine Matrix.ext fun i j => ?_
  have hgX : g (X (i, j)) = MvPolynomial.C (1 + ε * inl (sScal r (i, j))) * X (i, j) := by
    simp [hg, phiS, rescale]
  have hgC : g.comp (C : ZRing p k →+* SRing p k) = (MvPolynomial.C : DualNumber (ZRing p k) →+* _).comp
      ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k)) := by
    refine RingHom.ext fun a => ?_
    simp [hg, phiS, rescale, MvPolynomial.algebraMap_eq]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MmatD, Nmat, Matrix.of_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hgX, hgC]


lemma natCast_p_SRing : ((p : ℕ) : SRing p k) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (SRing p k)), ZMod.natCast_self, map_zero]

/-- (E10) `R + T` acts on the scaled moments of the determinant series as `𝒟`. -/
lemma aeval_raising_opT_X (r : Fin k × Fin k → ZMod p) (i : Fin p) :
    aeval (fun j : Fin p => (detZ p k r).coeff (j : ℕ)) ((raising p + opT p) (X i)) =
      (Dop p (detZ p k r)).coeff (i : ℕ) := by
  have hp1 := hp.out.one_lt
  rw [Derivation.add_apply, raising, opT, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X, Dop,
    Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_derivative]
  by_cases hi : (i : ℕ) + 1 < p
  · rw [dif_pos hi, dif_neg (by omega), add_zero, if_neg (by omega), mul_zero, sub_zero, map_mul, aeval_C, aeval_X,
      map_natCast]
    push_cast
    ring
  · have hi' : (i : ℕ) + 1 = p := by have := i.isLt; omega
    rw [dif_neg hi, dif_pos ⟨hi', hp1⟩, zero_add, if_pos (by omega), mul_one, map_mul, aeval_C, aeval_X,
      inv_factorial_pred, map_neg, map_one]
    have hc : (((i : ℕ) : SRing p k) + 1) = 0 := by
      rw [show ((i : ℕ) : SRing p k) + 1 = (((i : ℕ) + 1 : ℕ) : SRing p k) by push_cast; ring, hi',
        natCast_p_SRing]
    rw [hc, mul_zero, zero_sub]
    simp only [Fin.val_mk, zero_add, Nat.cast_zero, mul_one]
    ring

lemma iotaS_algebraMap (a : ZMod p) :
    iotaS (p := p) (k := k) (algebraMap (ZMod p) (SRing p k) a) =
      algebraMap (ZMod p) (MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k))) a := by
  simp [iotaS, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  rfl

/-- (E9) Evaluation at `Y + ε Q` with `Q = (R + T) Y`. -/
lemma aeval_dual (Y Q : Fin p → SRing p k) (hQ : ∀ i, Q i = aeval Y ((raising p + opT p) (X i)))
    (G : MvPolynomial (Fin p) (ZMod p)) :
    aeval (fun i => iotaS (p := p) (k := k) (Y i) + MvPolynomial.C ε * iotaS (p := p) (k := k) (Q i)) G =
      iotaS (p := p) (k := k) (aeval Y G) + MvPolynomial.C ε * iotaS (p := p) (k := k) (aeval Y ((raising p + opT p) G)) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    have hD : (raising p + opT p) (C a : MvPolynomial (Fin p) (ZMod p)) = 0 := (raising p + opT p).map_algebraMap a
    rw [hD, map_zero, map_zero, mul_zero, add_zero, aeval_C, aeval_C, iotaS_algebraMap]
  | add G G' h h' =>
    simp only [map_add]
    rw [h, h']
    ring
  | mul_X G i h =>
    rw [map_mul, h, aeval_X, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X]
    rw [← hQ i]
    have he := epsS_sq (p := p) (k := k)
    linear_combination (iotaS (p := p) (k := k) (aeval Y ((raising p + opT p) G)) *
      iotaS (p := p) (k := k) (Q i)) * he


/-- An algebra map over the dual numbers commutes with evaluating a polynomial with coefficients in `𝔽_p`. -/
lemma rescale_aeval (r : Fin k × Fin k → ZMod p)
    (Z : Fin p → MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k)))
    (G : MvPolynomial (Fin p) (ZMod p)) : rescale r (aeval Z G) = aeval (fun i => rescale r (Z i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rw [show (algebraMap (ZMod p) (MvPolynomial (Fin (k + 1) × Fin (k + 1)) (DualNumber (ZRing p k))) a) =
      MvPolynomial.C (algebraMap (ZMod p) (DualNumber (ZRing p k)) a) from rfl, rescale, aeval_C]
    rfl
  | add G G' h h' => rw [map_add, map_add, h, h', map_add]
  | mul_X G i h => rw [map_mul, aeval_X, map_mul, h, map_mul, aeval_X]

/-- (E11) For fixed phases, `ℰ [y^p] G(Y) = [y^p] ((R + T) G)(Y)`. -/
theorem calE_coeff_aeval (r : Fin k × Fin k → ZMod p) (G : MvPolynomial (Fin p) (ZMod p)) :
    calE p k ((aeval (fun i : Fin p => (detZ p k r).coeff (i : ℕ)) G).coeff (yTopExp p k)) =
      (aeval (fun i : Fin p => (detZ p k r).coeff (i : ℕ)) ((raising p + opT p) G)).coeff (yTopExp p k) := by
  set Y : Fin p → SRing p k := fun i => (detZ p k r).coeff (i : ℕ) with hY
  set Q : Fin p → SRing p k := fun i => aeval Y ((raising p + opT p) (X i)) with hQ
  have hcoeffs : ∀ i : Fin p, rescale r (phiS (p := p) (k := k) (Y i)) =
      iotaS (p := p) (k := k) (Y i) + MvPolynomial.C ε * iotaS (p := p) (k := k) (Q i) := by
    intro i
    rw [hY, rescale_phiS_detZ, (Nmat_det_modU r).coeff_eq i.isLt, Tmap, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map, hQ]
    simp only
    rw [aeval_raising_opT_X]
  have hmain : calPhi ((aeval Y G).coeff (yTopExp p k)) =
      inl ((aeval Y G).coeff (yTopExp p k)) + ε * inl ((aeval Y ((raising p + opT p) G)).coeff (yTopExp p k)) := by
    rw [show calPhi ((aeval Y G).coeff (yTopExp p k)) = (phiS (p := p) (k := k) (aeval Y G)).coeff (yTopExp p k) from
      (MvPolynomial.coeff_map _ _ _).symm]
    rw [phiS, map_aeval_eq, ← coeff_rescale_top r, rescale_aeval]
    rw [show (fun i => rescale r (MvPolynomial.map ((calPhi (p := p) (k := k)) : ZRing p k →+* DualNumber (ZRing p k))
      (Y i))) = fun i =>
      iotaS (p := p) (k := k) (Y i) + MvPolynomial.C ε * iotaS (p := p) (k := k) (Q i) from funext hcoeffs,
      aeval_dual Y Q (fun i => rfl), MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, iotaS, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map, TrivSqZeroExt.algebraMap_eq_inl]
  have := congr_arg TrivSqZeroExt.snd hmain
  rw [calPhi_snd] at this
  rw [this]
  simp

/-- **Lemma 5.1.** `ℰ ℱ_G = ℱ_((R+T) G)` for every form `G` in the moments. -/
theorem calE_phaseF (G : MvPolynomial (Fin p) (ZMod p)) :
    calE p k (phaseF p k G) = phaseF p k ((raising p + opT p) G) := by
  rw [phaseF, phaseF, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalPhases_phaseFormal, evalPhases_phaseFormal, calE_coeff_aeval]

end Lemma51

end AlonTarsiFourP
