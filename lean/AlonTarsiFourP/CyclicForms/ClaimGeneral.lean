/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceFirstStep

/-!
# Claim A for an arbitrary substitution

Let `σ` substitute polynomials for the entries `W_ij` of the generic `p × p` matrix, such that `n!` divides the
weighted coefficients (with respect to a set `S` of variables) of every `σ(W_ij)^n` (`AlonTarsiConstants.Divided`).
For `s ≤ bp` and every exponent `N` whose `S`-part has all entries `< p` (`claimA_gen`):
`p^B ∣ N_S! [N] σ(det(W)^s)` and, modulo `p`, `N_S! [N] σ(𝒢) = N_S! [N] σ(det(W)^s) / p^B`.
This is the first step of the proofs of Lemma 3.1 and Lemma 3.8.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff Divided)

variable {p : ℕ} [hp : Fact p.Prime]

section General

variable {V : Type*} [DecidableEq V]

/-- The reduction modulo `p` of a substitution over `ℤ`. -/
noncomputable def substP (σ : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial V ℤ) :
    MvPolynomial (Fin p × Fin p) (ZMod p) →+* MvPolynomial V (ZMod p) :=
  eval₂Hom C fun w => MvPolynomial.map (Int.castRingHom (ZMod p)) (σ (X w))

lemma substP_map (σ : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial V ℤ) (F : MvPolynomial (Fin p × Fin p) ℤ) :
    substP σ (MvPolynomial.map (Int.castRingHom (ZMod p)) F) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (σ F) := by
  have : (substP σ).comp (MvPolynomial.map (Int.castRingHom (ZMod p))) =
      (MvPolynomial.map (Int.castRingHom (ZMod p))).comp σ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun w => ?_)
    · simp only [RingHom.comp_apply, map_C, substP, eval₂Hom_C]
      rw [show (C r : MvPolynomial (Fin p × Fin p) ℤ) = ((r : ℤ) : MvPolynomial (Fin p × Fin p) ℤ) by simp,
        map_intCast, map_intCast]
      simp
    · simp [substP]
  exact congrArg (fun f => f F) this

lemma ringHom_eq_aeval (σ : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial V ℤ) (F : MvPolynomial (Fin p × Fin p) ℤ) :
    σ F = aeval (fun w => σ (X w)) F := by
  have : σ = (aeval (fun w => σ (X w)) : MvPolynomial (Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial V ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun w => by simp)
  rw [this]; simp

/-- **Claim A** for a substitution `σ` with the divided power property. -/
theorem claimA_gen {s : ℕ} (hs : s ≤ (p - 1) * p) (σ : MvPolynomial (Fin p × Fin p) ℤ →+* MvPolynomial V ℤ)
    (S : Finset V) (hσ : ∀ w n, Divided S (n ! : ℤ) (σ (X w) ^ n)) (N : V →₀ ℕ) :
    (p : ℤ) ^ B p p s ∣ (∏ v ∈ S, ((N v)! : ℤ)) * (σ (detX p ^ s)).coeff N ∧
    ((∏ v ∈ S, ((N v)! : ℤ) : ℤ) : ZMod p) * (substP σ (Gform p s)).coeff N =
      ((((∏ v ∈ S, ((N v)! : ℤ)) * (σ (detX p ^ s)).coeff N) / (p : ℤ) ^ B p p s : ℤ) : ZMod p) := by
  classical
  have hdiv : ∀ {d : ℤ} {f : MvPolynomial (Fin p × Fin p) ℤ}, Divided univ d f → Divided S d (σ f) := by
    intro d f hf
    rw [ringHom_eq_aeval σ f]
    exact Divided.aeval hf _ hσ
  set wE : ℤ := ∏ v ∈ S, ((N v)! : ℤ) with hwE
  set fZ := detX p ^ s with hfZ
  have hc : (p : ℤ) ^ (B p p s + 1) ∣ wE * (σ (fZ - fLo p s)).coeff N := hdiv (divided_fHi hs) N
  have hmono : ∀ N' : Fin p × Fin p →₀ ℕ, (∏ w, ((N' w)! : ℤ)) ∣ wE * (σ (monomial N' 1)).coeff N := by
    intro N'
    exact hdiv (Divided.monomial N' 1 (by rw [mul_one])) N
  choose M hM using hmono
  choose q hq using fun N' : Fin p × Fin p →₀ ℕ => pow_B_dvd_G (p := p) s (tabOf N')
  have hlo : wE * (σ (fLo p s)).coeff N = ∑ N' ∈ redExps p, (p : ℤ) ^ B p p s * (q N' * M N') := by
    rw [fLo, map_sum, MvPolynomial.coeff_sum, mul_sum]
    refine sum_congr rfl fun N' _ => ?_
    rw [show monomial N' (fZ.coeff N') = C (fZ.coeff N') * monomial N' 1 by rw [C_mul_monomial, mul_one],
      map_mul, show σ (C (fZ.coeff N')) = C (fZ.coeff N') by
        rw [show (C (fZ.coeff N') : MvPolynomial (Fin p × Fin p) ℤ) = ((fZ.coeff N' : ℤ) : MvPolynomial _ ℤ) by
          simp, map_intCast]; simp,
      MvPolynomial.coeff_C_mul, mul_left_comm, hM N']
    have := G_tabOf (p := p) s N'
    rw [hq N'] at this
    rw [← mul_assoc, mul_comm (fZ.coeff N'), ← this]
    ring
  obtain ⟨k, hk⟩ := hc
  have htot : wE * (σ fZ).coeff N = wE * (σ (fLo p s)).coeff N + wE * (σ (fZ - fLo p s)).coeff N := by
    rw [← mul_add, ← MvPolynomial.coeff_add, ← map_add, add_sub_cancel]
  rw [hlo, hk, ← mul_sum, pow_succ] at htot
  have hpB : ((p : ℤ) ^ B p p s) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hdvd : (p : ℤ) ^ B p p s ∣ wE * (σ fZ).coeff N :=
    ⟨∑ N' ∈ redExps p, q N' * M N' + p * k, by rw [htot]; ring⟩
  refine ⟨hdvd, ?_⟩
  have hquot : wE * (σ fZ).coeff N / (p : ℤ) ^ B p p s = ∑ N' ∈ redExps p, q N' * M N' + p * k := by
    rw [htot, show (p : ℤ) ^ B p p s * ∑ N' ∈ redExps p, q N' * M N' + (p : ℤ) ^ B p p s * p * k =
      (p : ℤ) ^ B p p s * (∑ N' ∈ redExps p, q N' * M N' + p * k) by ring, Int.mul_ediv_cancel_left _ hpB]
  rw [hquot]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]
  -- the `ZMod p` side
  have hgN : ∀ N', gN p s N' = (q N' : ZMod p) := fun N' => by
    rw [gN, hq N', Int.mul_ediv_cancel_left _ hpB]
  rw [Gform, map_sum, MvPolynomial.coeff_sum, mul_sum]
  refine sum_congr rfl fun N' hN' => ?_
  rw [map_mul, substP, eval₂Hom_C, ← substP, MvPolynomial.coeff_C_mul, hgN]
  have h1 : (substP σ (monomial N' 1)).coeff N = (((σ (monomial N' 1)).coeff N : ℤ) : ZMod p) := by
    rw [show (monomial N' (1 : ZMod p)) = MvPolynomial.map (Int.castRingHom (ZMod p)) (monomial N' 1) by
      rw [MvPolynomial.map_monomial, (Int.castRingHom (ZMod p)).map_one], substP_map, coeff_map]
    rfl
  have h2 := congrArg (Int.cast : ℤ → ZMod p) (hM N')
  push_cast at h2
  rw [h1]
  have hf := prod_factorial_ne_zero hN'
  calc ((∏ v ∈ S, ((N v)! : ℤ) : ℤ) : ZMod p) * ((q N' : ZMod p) * (∏ w, ((N' w)! : ZMod p))⁻¹ *
        (((σ (monomial N' 1)).coeff N : ℤ) : ZMod p))
      = (q N' : ZMod p) * (∏ w, ((N' w)! : ZMod p))⁻¹ *
        (((∏ v ∈ S, ((N v)! : ℤ) : ℤ) : ZMod p) * (((σ (monomial N' 1)).coeff N : ℤ) : ZMod p)) := by ring
    _ = (q N' : ZMod p) * (∏ w, ((N' w)! : ZMod p))⁻¹ * ((∏ w, ((N' w)! : ZMod p)) * (M N' : ZMod p)) := by
        rw [← h2]
    _ = (q N' : ZMod p) * (M N' : ZMod p) := by field_simp

end General

end AlonTarsiFourP
