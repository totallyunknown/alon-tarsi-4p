/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SharpSupport

/-!
# Theorem 3.17 (b) and Corollary 3.18

* `nonsharp_succ`: if `p^(B_k(r)+1)` divides `G_r(C)` for all regular `k × k` tables `C`, then `p^(B_(k+1)(r)+1)`
  divides `G_r(T)` for all `(k+1) × (k+1)` tables `T`. This is the transport recursion of Lemma 2.1 along row `0`
  (in the form of `AlonTarsiConstants.divided_detX_pow`): the children carry `p^(B_k(r)+1)`, the factorials of row `0`
  carry `p^(g_(k+1)(r))`, and `B_(k+1) = B_k + g_(k+1)`.
* `sharp_b` (**Theorem 3.17 (b)**): for odd `p`, `1 ≤ s ≤ bp` and `n ≥ 1`, `p^(B_n(s))` divides every `G_s(T)`, and
  some regular `n × n` table `T` with border `s` has `p^(B_n(s)+1) ∤ G_s(T)`. Start from `C_(p^n)(m)` for a profile `m`
  of Theorem 3.17 (a) (Corollary 3.9, `B_(p^n)(s) = B_p(s)`) and descend with `nonsharp_succ`.
* `schaperNumber_eq` (**Corollary 3.18**, combinatorial form): the `p`-adic valuation of the greatest common
  divisor of the numbers `G_s(T)` over the regular `n × n` tables `T` with border `s` is `B_n(s)`; for `s = dp`,
  `1 ≤ d < p`, `n ≥ d`, it is `binom(d+1, 2)`. (The identification of this number with the Schaper number of the
  Specht lattice `S^((n^s))` is the cited result of Fayers and Ercan and is not formalised.)
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff Divided)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The descent -/

lemma G_eq_coeff {n : ℕ} (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) :
    G s T = (∏ w, ((expOf T w)! : ℤ)) * (detX n ^ s).coeff (expOf T) := by
  rw [G_eq, AlonTarsiConstants.detCoeff, ← Fintype.prod_prod_type']
  rfl

lemma isRegular_of_G_ne_zero {n s : ℕ} {T : Matrix (Fin n) (Fin n) ℕ} (h : G s T ≠ 0) : IsRegular s T := by
  rw [G_eq_coeff] at h
  have hc := right_ne_zero_of_mul h
  exact ⟨fun i => AlonTarsiConstants.coeff_detX_pow_rowSum hc i, fun j => AlonTarsiConstants.coeff_detX_pow_colSum hc j⟩

/-- **The descent step.** -/
theorem nonsharp_succ (k r : ℕ)
    (h : ∀ C : Matrix (Fin k) (Fin k) ℕ, IsRegular r C → (p : ℤ) ^ (B p k r + 1) ∣ G r C) :
    ∀ T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ, (p : ℤ) ^ (B p (k + 1) r + 1) ∣ G r T := by
  classical
  have hdiv : Divided (univ : Finset (Fin k × Fin k)) ((p : ℤ) ^ (B p k r + 1)) (detX k ^ r) := by
    intro M
    by_cases hc : (detX k ^ r).coeff M = 0
    · rw [hc, mul_zero]; exact dvd_zero _
    set C : Matrix (Fin k) (Fin k) ℕ := fun i j => M (i, j)
    have hCM : expOf C = M := by ext w; rfl
    have hreg : IsRegular r C := ⟨fun i => AlonTarsiConstants.coeff_detX_pow_rowSum hc i,
      fun j => AlonTarsiConstants.coeff_detX_pow_colSum hc j⟩
    have := h C hreg
    rwa [G_eq_coeff, hCM] at this
  intro T
  rw [G_eq_coeff]
  set N := expOf T
  set f := detX (k + 1) ^ r with hf
  by_cases hc : f.coeff N = 0
  · rw [hc, mul_zero]; exact dvd_zero _
  have hrow : ∑ j, N (0, j) = r := AlonTarsiConstants.coeff_detX_pow_rowSum hc 0
  have hsig : Divided (AlonTarsiConstants.lowerCells k) ((p : ℤ) ^ (B p k r + 1)) (AlonTarsiConstants.psi k f) := by
    have e1 : AlonTarsiConstants.psi k f = aeval (AlonTarsiConstants.sigmaVal k) (detX k ^ r) := by
      rw [hf, map_pow, AlonTarsiConstants.psi_detX, map_pow]
      congr 1
      exact (AlonTarsiConstants.sigma_detX k).symm
    rw [e1]
    exact AlonTarsiConstants.Divided.aeval hdiv (AlonTarsiConstants.sigmaVal k)
      AlonTarsiConstants.divided_sigmaVal_pow
  have h1 := hsig (N.erase (0, 0))
  rw [AlonTarsiConstants.coeff_psi_detX_pow N hrow] at h1
  have hprod : ∏ w ∈ AlonTarsiConstants.lowerCells k, (((N.erase (0, 0)) w)! : ℤ) =
      ∏ w ∈ AlonTarsiConstants.lowerCells k, ((N w)! : ℤ) :=
    prod_congr rfl fun w hw => by
      have : w ≠ (0, 0) := fun h => by simp [AlonTarsiConstants.lowerCells, h] at hw
      rw [Finsupp.erase_ne this]
  rw [hprod] at h1
  set sg : ℤ := (-1) ^ (∑ j : Fin k, N (0, j.succ))
  have hs : sg * sg = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have h1' : (p : ℤ) ^ (B p k r + 1) ∣ (∏ w ∈ AlonTarsiConstants.lowerCells k, ((N w)! : ℤ)) * f.coeff N := by
    have := h1.mul_right sg
    rwa [mul_assoc, mul_assoc, hs, mul_one] at this
  have h2 : (p : ℤ) ^ g p (k + 1) r ∣ ∏ j, ((N (0, j))! : ℤ) := by
    have := AlonTarsiConstants.pow_factorialMin_dvd (p := p) (fun j => N (0, j)) hrow
    have h3 : (p : ℤ) ^ AlonTarsiConstants.factorialMin p r (k + 1) ∣ ∏ j, ((N (0, j))! : ℤ) := by
      exact_mod_cast this
    exact (pow_dvd_pow _ (g_le_factorialMin (by omega) r)).trans h3
  rw [AlonTarsiConstants.prod_row_zero_mul_lower, B_succ, show B p k r + g p (k + 1) r + 1 =
    g p (k + 1) r + (B p k r + 1) by ring, pow_add, mul_assoc]
  exact mul_dvd_mul h2 h1'

/-- The tables of size `n` whose `G_r` is not divisible by `p^(B_n(r)+1)` exist (`Sharp p r n`). -/
def SharpAt (p r n : ℕ) : Prop := ∃ T : Matrix (Fin n) (Fin n) ℕ, ¬ (p : ℤ) ^ (B p n r + 1) ∣ G r T

lemma sharpAt_pred {k r : ℕ} (h : SharpAt p r (k + 1)) : SharpAt p r k := by
  by_contra hk
  obtain ⟨T, hT⟩ := h
  refine hT (nonsharp_succ k r (fun C _ => ?_) T)
  by_contra hC
  exact hk ⟨C, hC⟩

lemma sharpAt_desc {r : ℕ} (t : ℕ) : ∀ n, SharpAt p r (n + t) → SharpAt p r n := by
  induction t with
  | zero => intro n h; exact h
  | succ t ih =>
    intro n h
    exact sharpAt_pred (ih (n + 1) (by rwa [show n + 1 + t = n + (t + 1) by ring]))

lemma g_eq_zero_of_ge {j s : ℕ} (hj : p ≤ j) (hs : s ≤ (p - 1) * p) : g p j s = 0 := by
  have hp1 := hp.out.one_lt
  unfold g
  have : s ≤ j * (p - 1) := by
    calc s ≤ (p - 1) * p := hs
      _ = p * (p - 1) := by ring
      _ ≤ j * (p - 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.sub_eq_zero_of_le this, zero_add]
  exact Nat.div_eq_of_lt (by omega)

lemma B_eq_of_ge {N s : ℕ} (hN : p ≤ N) (hs : s ≤ (p - 1) * p) : B p N s = B p p s := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [B_succ, ih, g_eq_zero_of_ge (by omega) hs, add_zero]

/-- **Theorem 3.17 (b).** For odd `p`, `1 ≤ s ≤ bp` and `n ≥ 1`, `B_n(s)` is the minimum of `v_p(G_s(T))` over the
regular `n × n` tables `T` with border `s`: `p^(B_n(s))` divides every `G_s(T)`, and some regular `T` has
`p^(B_n(s)+1) ∤ G_s(T)`. -/
theorem sharp_b (hp2 : p ≠ 2) {s : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ (p - 1) * p) {n : ℕ} (hn : 1 ≤ n) :
    (∀ T : Matrix (Fin n) (Fin n) ℕ, (p : ℤ) ^ B p n s ∣ G s T) ∧
      ∃ T : Matrix (Fin n) (Fin n) ℕ, IsRegular s T ∧ ¬ (p : ℤ) ^ (B p n s + 1) ∣ G s T := by
  have hp1 := hp.out.one_lt
  refine ⟨fun T => pow_B_dvd_G s T, ?_⟩
  -- a profile with `h_s(m) ≠ 0`
  obtain ⟨d, hd⟩ : ∃ d, d = (s - 1) / (p - 1) := ⟨_, rfl⟩
  have h1 : d * (p - 1) ≤ s - 1 := hd ▸ Nat.div_mul_le_self _ _
  have h2 : s - 1 < d * (p - 1) + (p - 1) := hd ▸ Nat.lt_div_mul_add (a := s - 1) (b := p - 1) (by omega)
  have hlo : d * (p - 1) < s := by omega
  have hhi : s ≤ (d + 1) * (p - 1) := by rw [Nat.succ_mul]; omega
  have hdb : d ≤ p - 1 := by
    have : d < p := by
      rw [hd, Nat.div_lt_iff_lt_mul (by omega)]
      have : (p - 1) * p = p * (p - 1) := by ring
      omega
    omega
  obtain ⟨S, hS⟩ := exists_card_eq (p := p) (d + 1) (by omega)
  obtain ⟨m, hm, -, hmne⟩ := sharp_a hp2 hdb hlo hhi S hS
  have hmp : ∀ j, m j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hm).1 j)
  have hms : ∑ j, m j = s := (mem_filter.1 hm).2
  -- the long cycles at `p^n`
  have hlong := longCycles hp2 hn hsb m hmp hms
  have hpn : n < p ^ n := Nat.lt_pow_self (by omega)
  have hpN : p ≤ p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hsharp : SharpAt p s (p ^ n) := by
    refine ⟨cycT (p ^ n) m, fun hdvd => hmne ?_⟩
    rw [← hlong, B_eq_of_ge hpN hsb] at *
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)),
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  obtain ⟨T, hT⟩ := sharpAt_desc (p ^ n - n) n (by rwa [Nat.add_sub_cancel' hpn.le])
  exact ⟨T, isRegular_of_G_ne_zero fun h0 => hT (by rw [h0]; exact dvd_zero _), hT⟩

/-! ## Corollary 3.18 -/

/-- The regular `n × n` tables with border `s`. -/
noncomputable def regTables (n s : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => range (s + 1)).filter (IsRegular s)

variable (p) in
/-- The `p`-adic valuation of `gcd {G_s(T) : T regular n × n with border s}` (for the rectangle `(n^s)` this is the
Schaper number `ν_p((n^s))`, by the identification of Fayers and Ercan). -/
noncomputable def schaperNumber (n s : ℕ) : ℕ := padicValInt p ((regTables n s).gcd fun T => G s T)

lemma mem_regTables {n s : ℕ} {T : Matrix (Fin n) (Fin n) ℕ} (hT : IsRegular s T) : T ∈ regTables n s := by
  classical
  unfold regTables
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, hT⟩
  have := hT.1 i
  have : T i j ≤ ∑ j', T i j' := single_le_sum (f := fun j' => T i j') (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

/-- **Corollary 3.18** (combinatorial form): for odd `p`, `1 ≤ s ≤ bp` and `n ≥ 1`,
`v_p(gcd {G_s(T)}) = B_n(s)`. -/
theorem schaperNumber_eq (hp2 : p ≠ 2) {s : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ (p - 1) * p) {n : ℕ} (hn : 1 ≤ n) :
    schaperNumber p n s = B p n s := by
  obtain ⟨hall, T0, hreg, hT0⟩ := sharp_b hp2 hs1 hsb hn
  set gd := (regTables n s).gcd fun T => G s T
  have h1 : (p : ℤ) ^ B p n s ∣ gd := Finset.dvd_gcd fun T _ => hall T
  have h2 : ¬ (p : ℤ) ^ (B p n s + 1) ∣ gd := fun h => hT0 (h.trans (Finset.gcd_dvd (mem_regTables hreg)))
  have hg0 : gd ≠ 0 := fun h => h2 (by rw [h]; exact dvd_zero _)
  have e1 := (padicValInt_dvd_iff (p := p) (B p n s) gd).1 h1
  have e2 : ¬ (B p n s + 1 ≤ padicValInt p gd) := fun h =>
    h2 ((padicValInt_dvd_iff (p := p) (B p n s + 1) gd).2 (Or.inr h))
  rcases e1 with h | h
  · exact absurd h hg0
  · show padicValInt p gd = B p n s; omega

/-- **Corollary 3.18** for `s = dp`: `v_p(gcd {G_dp(T)}) = binom(d+1, 2)` for `1 ≤ d < p` and `n ≥ d`. -/
theorem schaperNumber_dp (hp2 : p ≠ 2) {d n : ℕ} (hd1 : 1 ≤ d) (hd : d < p) (hn : d ≤ n) :
    schaperNumber p n (d * p) = (d + 1).choose 2 := by
  rw [schaperNumber_eq hp2 (by nlinarith [hp.out.one_lt]) (Nat.mul_le_mul_right _ (by omega)) (by omega),
    B_dp hd hn]

end AlonTarsiFourP
