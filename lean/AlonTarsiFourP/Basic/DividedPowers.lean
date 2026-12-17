/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.BlockCirculants

/-!
# Divided powers of linear forms and a cancellation lemma

* `divided_add_pow`, `divided_sum_pow`, `divided_linear_pow`: if `n!` divides the weighted coefficients of `f^n`
  and of `g^n` for all `n`, the same holds for `(f + g)^n`; hence for linear forms `∑_j X_(s_j) c_j` in the weighted
  variables with coefficients `c_j` free of them.
* `divided_cancel`: if `P` is free of the weighted variables and nonzero modulo `p`, then `p^q` dividing the weighted
  coefficients of `P f` implies the same for `f` (the substitute for Gauss's lemma in the proof of Lemma 3.8).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (Divided)

section DivPow

variable {V : Type*} [DecidableEq V] {S : Finset V}

lemma divided_add_pow {f g : MvPolynomial V ℤ} (hf : ∀ m, Divided S (m ! : ℤ) (f ^ m))
    (hg : ∀ m, Divided S (m ! : ℤ) (g ^ m)) (n : ℕ) : Divided S (n ! : ℤ) ((f + g) ^ n) := by
  rw [add_pow]
  refine Divided.sum _ fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h2 := ((hf m).mul (hg (n - m))).C_mul (n.choose m : ℤ)
  rw [show f ^ m * g ^ (n - m) * ((n.choose m : ℕ) : MvPolynomial V ℤ) = C ((n.choose m : ℕ) : ℤ) *
      (f ^ m * g ^ (n - m)) by rw [← map_natCast (C : ℤ →+* MvPolynomial V ℤ)]; push_cast; ring]
  refine h2.of_dvd ⟨1, ?_⟩
  rw [mul_one, ← Nat.choose_mul_factorial_mul_factorial hmn]
  push_cast; ring

lemma divided_sum_pow {τ : Type*} (s : Finset τ) (f : τ → MvPolynomial V ℤ)
    (hf : ∀ j ∈ s, ∀ m, Divided S (m ! : ℤ) (f j ^ m)) (n : ℕ) : Divided S (n ! : ℤ) ((∑ j ∈ s, f j) ^ n) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [sum_empty]
    cases n with
    | zero => simpa using Divided.one_left (S := S) (1 : MvPolynomial V ℤ)
    | succ n => rw [zero_pow (by omega)]; exact Divided.zero _
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact divided_add_pow (hf a (mem_insert_self a s)) (fun m => ih (fun j hj => hf j (mem_insert_of_mem hj)) m) n

lemma divided_X_mul_pow {v : V} (hv : v ∈ S) (c : MvPolynomial V ℤ) (m : ℕ) :
    Divided S (m ! : ℤ) ((X v * c) ^ m) := by
  rw [mul_pow]
  simpa using (Divided.X_pow hv m).mul (Divided.one_left (S := S) (c ^ m))

/-- `n!` divides the weighted coefficients of the `n`-th power of a linear form in the weighted variables. -/
lemma divided_linear_pow {τ : Type*} (s : Finset τ) (v : τ → V) (hv : ∀ j ∈ s, v j ∈ S) (c : τ → MvPolynomial V ℤ)
    (n : ℕ) : Divided S (n ! : ℤ) ((∑ j ∈ s, X (v j) * c j) ^ n) :=
  divided_sum_pow s _ (fun j hj m => divided_X_mul_pow (hv j hj) (c j) m) n

end DivPow

section Cancel

variable {V : Type*} [DecidableEq V] {p : ℕ} [hp : Fact p.Prime]

/-- The weighted transform `f ↦ ∑_N N_S! f_N X^N`. -/
noncomputable def wTrans (S : Finset V) (f : MvPolynomial V ℤ) : MvPolynomial V ℤ :=
  ∑ N ∈ f.support, monomial N ((∏ v ∈ S, ((N v)! : ℤ)) * f.coeff N)

lemma coeff_wTrans (S : Finset V) (f : MvPolynomial V ℤ) (N : V →₀ ℕ) :
    (wTrans S f).coeff N = (∏ v ∈ S, ((N v)! : ℤ)) * f.coeff N := by
  classical
  rw [wTrans, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]

lemma wTrans_mul (S : Finset V) {P : MvPolynomial V ℤ} (hP : ∀ m ∈ P.support, ∀ v ∈ S, m v = 0)
    (f : MvPolynomial V ℤ) : wTrans S (P * f) = P * wTrans S f := by
  classical
  ext N
  rw [coeff_wTrans, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [coeff_wTrans]
  by_cases h : P.coeff x.1 = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  have hx' := (mem_antidiagonal.1 hx)
  have hw : ∏ v ∈ S, ((N v)! : ℤ) = ∏ v ∈ S, ((x.2 v)! : ℤ) := by
    refine prod_congr rfl fun v hv => ?_
    rw [← hx', Finsupp.add_apply, hP _ (MvPolynomial.mem_support_iff.2 h) v hv, zero_add]
  rw [hw]; ring

lemma coeff_dvd_of_map_mul {P g : MvPolynomial V ℤ} (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0)
    (q : ℕ) (h : ∀ N, (p : ℤ) ^ q ∣ (P * g).coeff N) : ∀ N, (p : ℤ) ^ q ∣ g.coeff N := by
  induction q generalizing g with
  | zero => intro N; simp
  | succ q ih =>
    -- first `p ∣ g`
    have hp1 : ∀ N, (p : ℤ) ∣ g.coeff N := by
      have h1 : MvPolynomial.map (Int.castRingHom (ZMod p)) (P * g) = 0 := by
        ext N
        rw [coeff_map, MvPolynomial.coeff_zero]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (dvd_trans (dvd_pow_self _ (by omega)) (h N))
      rw [map_mul] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hP
      intro N
      have := congrArg (fun F => F.coeff N) h2
      simp only [coeff_map, MvPolynomial.coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
    choose g' hg' using hp1
    set G : MvPolynomial V ℤ := ∑ N ∈ g.support, monomial N (g' N) with hG
    have hgG : g = C (p : ℤ) * G := by
      ext N
      rw [MvPolynomial.coeff_C_mul, hG, MvPolynomial.coeff_sum]
      simp only [coeff_monomial]
      rw [sum_ite_eq']
      split_ifs with hN
      · exact hg' N
      · rw [MvPolynomial.notMem_support_iff.1 hN, mul_zero]
    have hG' : ∀ N, (p : ℤ) ^ q ∣ (P * G).coeff N := by
      intro N
      have := h N
      rw [hgG, mul_left_comm, MvPolynomial.coeff_C_mul, pow_succ, mul_comm ((p : ℤ) ^ q)] at this
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).1 this
    intro N
    rw [hgG, MvPolynomial.coeff_C_mul, pow_succ, mul_comm]
    exact mul_dvd_mul_left _ (ih hG' N)

/-- **Cancellation**: `P` free of the weighted variables and nonzero modulo `p`. -/
theorem divided_cancel (S : Finset V) {P f : MvPolynomial V ℤ} (hP : ∀ m ∈ P.support, ∀ v ∈ S, m v = 0)
    (hP0 : MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0) (q : ℕ)
    (h : Divided S ((p : ℤ) ^ q) (P * f)) : Divided S ((p : ℤ) ^ q) f := by
  intro N
  rw [← coeff_wTrans]
  refine coeff_dvd_of_map_mul hP0 q (fun N => ?_) N
  rw [← wTrans_mul S hP, coeff_wTrans]
  exact h N

end Cancel

end AlonTarsiFourP
