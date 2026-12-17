/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Defs
import AlonTarsiConstants.Transport
import AlonTarsiConstants.TransportRecursion

/-!
# The common factor of the weighted coefficients (Proposition 2.2, Corollary 2.3)

* Lemma 2.1 (transport recursion) is `AlonTarsiConstants.detCoeff_transport_cell` in the binomial form
  `c_s(T) = ± ∑_U ∏ binom(C + U, U) c_s(C + U)`, which is the lemma after multiplication by `T!`.
* **Proposition 2.2** (`pow_B_dvd_G`, `pow_B_succ_dvd_G_of_row`, `pow_B_succ_dvd_G_of_col`): `p^B_n(s)` divides
  `G_s(T)`, and `p^(B_n(s)+1)` divides it if some row or column has `∑_i v_p(x_i!) > g_n(s)`.
* **Corollary 2.3** (`B_dp`, `pow_q_dvd_G`, `pow_q_succ_dvd_G`, `pow_ten_dvd_D`): for `1 ≤ d < p` and `n ≥ d`,
  `B_n(dp) = binom(d+1, 2) = q`, so `p^q ∣ G_dp(T)`; if `n ≥ d + 1` and some entry is at least `p`, then
  `p^(q+1) ∣ G_dp(T)`; in particular `p^10 ∣ D_4p` for `p ≥ 5`.

The first part of Proposition 2.2 follows from Theorem 2.4 of the paper on the orders 11 to 16
(`AlonTarsiConstants.dvd_factorial_mul_detCoeff`), whose exponent is at least `B_n(s)`: `g_j(s)` is the first term
of the closed form of the factorial minimum (`g_eq_fmTerm`). For the second part the row in question is moved to
row `0` (and the table transposed for a column); then the inner step of that proof gives `p^(B_(n-1)(s))` for the
factorials outside row `0` times the coefficient, and the factorials of row `0` give `p^(g_n(s)+1)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial AlonTarsiConstants
open scoped Nat

variable {p : ℕ}

/-! ## The exponents `g_j(s)` and `B_n(s)` -/

/-- `g_j(s)` is the first term of the closed form of the factorial minimum. -/
lemma g_eq_fmTerm (hp : 1 < p) {j : ℕ} (hj : 1 ≤ j) (s : ℕ) : g p j s = fmTerm p s j 1 := by
  unfold g fmTerm
  rw [pow_one]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases h : j * q ≤ s
  · obtain ⟨c, rfl⟩ : ∃ c, s = j * q + c := ⟨s - j * q, by omega⟩
    have e1 : j * q + c - j * q + q = c + q := by omega
    have e2 : j * q + c + j - 1 = (c + q) + (j - 1) * (q + 1) := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf; omega
    rw [e1, e2, Nat.add_mul_div_right _ _ (by omega), Nat.add_sub_cancel]
  · have e1 : s - j * q + q = q := by omega
    rw [e1, Nat.div_eq_of_lt (by omega)]
    symm
    apply Nat.sub_eq_zero_of_le
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
    have h3 : (j' + 1) * (q + 1) = (j' + 1) * q + j' + 1 := by ring
    omega

lemma g_zero_right (p j : ℕ) : g p j 0 = 0 := by
  unfold g
  simp only [Nat.zero_sub, zero_add]
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · exact Nat.div_eq_of_lt (by omega)

/-- `g_j(s) ≤ μ_p(s, j)`. -/
lemma g_le_factorialMin [hp : Fact p.Prime] {j : ℕ} (hj : 1 ≤ j) (s : ℕ) : g p j s ≤ factorialMin p s j := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs, g_zero_right]; exact Nat.zero_le _
  rw [factorialMin_eq hj, factorialMinFormula, g_eq_fmTerm hp.out.one_lt hj]
  exact single_le_sum (f := fun h => fmTerm p s j h) (fun _ _ => Nat.zero_le _)
    (by simp only [mem_Ico]; omega)

@[simp] lemma B_zero (p s : ℕ) : B p 0 s = 0 := by simp [B]

lemma B_succ (p n s : ℕ) : B p (n + 1) s = B p n s + g p (n + 1) s := by
  rw [B, B, Finset.sum_Icc_succ_top (by omega)]

/-- `B_n(s)` is at most the exponent of Theorem 2.4 of the paper on the orders 11 to 16. -/
lemma B_le_transportExp [Fact p.Prime] (n s : ℕ) : B p n s ≤ transportExp p s n := by
  induction n with
  | zero => simp [transportExp]
  | succ n ih =>
    rw [B_succ, transportExp, sum_range_succ]
    exact add_le_add ih (g_le_factorialMin (by omega) s)

/-! ## Proposition 2.2 -/

section Content

variable {n : ℕ}

lemma G_eq (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) :
    G s T = (∏ i, ∏ j, ((T i j)! : ℤ)) * detCoeff s T := by
  simp [G, tableFactorial]

/-- **Proposition 2.2**, first part. For a prime `p`, `p^B_n(s)` divides `G_s(T)` for every `n × n` table `T` (for
a table that is not regular with border `s` the coefficient is zero). -/
theorem pow_B_dvd_G [Fact p.Prime] (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) : (p : ℤ) ^ B p n s ∣ G s T := by
  rw [G_eq]
  exact (pow_dvd_pow _ (B_le_transportExp n s)).trans (dvd_factorial_mul_detCoeff p s T)

/-- The inner step of the proof of Theorem 2.4: if row `0` sums to `s`, then `p^(B_k(s))` divides the product of
the factorials outside row `0` times the coefficient. -/
lemma lower_dvd [Fact p.Prime] {k s : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (hrow : ∑ j, T 0 j = s) :
    (p : ℤ) ^ transportExp p s k ∣ (∏ w ∈ lowerCells k, ((T w.1 w.2)! : ℤ)) * detCoeff s T := by
  classical
  have ih := divided_detX_pow p s k
  set f := detX (k + 1) ^ s with hf
  have hsig : Divided (lowerCells k) ((p : ℤ) ^ transportExp p s k) (psi k f) := by
    have e1 : psi k f = aeval (sigmaVal k) (detX k ^ s) := by
      rw [hf, map_pow, psi_detX, map_pow]
      congr 1
      exact (sigma_detX k).symm
    rw [e1]
    exact Divided.aeval ih (sigmaVal k) divided_sigmaVal_pow
  have hrow' : ∑ j, (expOf T) (0, j) = s := by simpa using hrow
  have h1 := hsig ((expOf T).erase (0, 0))
  rw [coeff_psi_detX_pow (expOf T) hrow'] at h1
  have hprod : ∏ w ∈ lowerCells k, ((((expOf T).erase (0, 0)) w)! : ℤ) =
      ∏ w ∈ lowerCells k, ((T w.1 w.2)! : ℤ) :=
    prod_congr rfl fun w hw => by
      have : w ≠ (0, 0) := fun h => by simp [lowerCells, h] at hw
      rw [Finsupp.erase_ne this, expOf_apply]
  rw [hprod] at h1
  set σ' : ℤ := (-1) ^ (∑ j : Fin k, (expOf T) (0, j.succ))
  have hs : σ' * σ' = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have := h1.mul_right σ'
  rwa [mul_assoc, mul_assoc, hs, mul_one] at this

/-- Proposition 2.2, second part, for row `0`. -/
lemma pow_B_succ_dvd_G_row_zero [Fact p.Prime] {k s : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (hrow : ∑ j, T 0 j = s) (hv : g p (k + 1) s < ∑ j, padicValNat p (T 0 j)!) :
    (p : ℤ) ^ (B p (k + 1) s + 1) ∣ G s T := by
  have h1 := lower_dvd (p := p) T hrow
  have h2 : (p : ℤ) ^ (g p (k + 1) s + 1) ∣ ∏ j, ((T 0 j)! : ℤ) := by
    have : p ^ (g p (k + 1) s + 1) ∣ ∏ j, (T 0 j)! :=
      (padicValNat_dvd_iff_le (prod_ne_zero_iff.2 fun j _ => Nat.factorial_ne_zero _)).2
        (by rw [padicValNat_prod_factorial]; omega)
    exact_mod_cast this
  have hG : G s T = (∏ j, ((T 0 j)! : ℤ)) * ((∏ w ∈ lowerCells k, ((T w.1 w.2)! : ℤ)) * detCoeff s T) := by
    rw [G_eq, ← mul_assoc]
    congr 1
    rw [← prod_row_zero_mul_lower (fun w => ((T w.1 w.2)! : ℤ)), Fintype.prod_prod_type]
  rw [hG, B_succ, show B p k s + g p (k + 1) s + 1 = (g p (k + 1) s + 1) + B p k s by ring, pow_add]
  exact mul_dvd_mul h2 ((pow_dvd_pow _ (B_le_transportExp k s)).trans h1)

lemma tableFactorial_permRows (T : Matrix (Fin n) (Fin n) ℕ) (π : Equiv.Perm (Fin n)) :
    tableFactorial (T.submatrix π id) = tableFactorial T := by
  unfold tableFactorial
  exact Equiv.prod_comp π (fun i => ∏ j, (T i j)!)

lemma G_permRows (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) (π : Equiv.Perm (Fin n)) :
    G s (T.submatrix π id) = sgn π ^ s * G s T := by
  rw [G, G, tableFactorial_permRows, detCoeff_permRows]; ring

lemma isUnit_sgn_pow (π : Equiv.Perm (Fin n)) (s : ℕ) : IsUnit (sgn π ^ s) :=
  (Units.isUnit _).pow s

/-- The transposition of the generic matrix fixes its determinant. -/
lemma rename_swap_detX (n : ℕ) : rename Prod.swap (detX n) = detX n := by
  rw [detX, AlgHom.map_det]
  conv_rhs => rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

lemma detCoeff_transpose (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) : detCoeff s T.transpose = detCoeff s T := by
  classical
  have hm : Finsupp.mapDomain Prod.swap (expOf T) = expOf T.transpose := by
    ext ⟨a, b⟩
    have := Finsupp.mapDomain_apply_of_injective Prod.swap_injective (expOf T) (b, a)
    simpa using this
  have := coeff_rename_mapDomain Prod.swap Prod.swap_injective (detX n ^ s) (expOf T)
  rw [map_pow, rename_swap_detX, hm] at this
  exact this

lemma G_transpose (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) : G s T.transpose = G s T := by
  rw [G, G, detCoeff_transpose]
  congr 2
  unfold tableFactorial
  exact Finset.prod_comm

/-- **Proposition 2.2**, second part, for a row. If `T` is regular with border `s` and some row has entries
`x_1, ..., x_n` with `∑_i v_p(x_i!) > g_n(s)`, then `p^(B_n(s)+1)` divides `G_s(T)`. -/
theorem pow_B_succ_dvd_G_of_row [Fact p.Prime] {s : ℕ} (T : Matrix (Fin n) (Fin n) ℕ) (hreg : IsRegular s T)
    (u : Fin n) (hv : g p n s < ∑ j, padicValNat p (T u j)!) : (p : ℤ) ^ (B p n s + 1) ∣ G s T := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := u.pos; omega⟩
  set π := Equiv.swap 0 u
  have h := pow_B_succ_dvd_G_row_zero (p := p) (T.submatrix π id) (by simpa [π] using hreg.1 u)
    (by simpa [π] using hv)
  rw [G_permRows] at h
  exact (isUnit_sgn_pow π s).dvd_mul_left.1 h

/-- **Proposition 2.2**, second part, for a column. -/
theorem pow_B_succ_dvd_G_of_col [Fact p.Prime] {s : ℕ} (T : Matrix (Fin n) (Fin n) ℕ) (hreg : IsRegular s T)
    (v : Fin n) (hv : g p n s < ∑ i, padicValNat p (T i v)!) : (p : ℤ) ^ (B p n s + 1) ∣ G s T := by
  rw [← G_transpose]
  exact pow_B_succ_dvd_G_of_row T.transpose ⟨hreg.2, hreg.1⟩ v (by simpa using hv)

end Content

/-! ## Corollary 2.3 -/

lemma g_dp {d j : ℕ} (hd : d < p) (hj1 : 1 ≤ j) (hjd : j ≤ d) : g p j (d * p) = d + 1 - j := by
  unfold g
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, d = j + a := ⟨d - j, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : (j' + 1 + a) * (q + 1) - (j' + 1) * q + q = j' + (a + 1) * (q + 1) := by
    have : (j' + 1) * q ≤ (j' + 1 + a) * (q + 1) := by nlinarith
    have h2 : (j' + 1 + a) * (q + 1) - (j' + 1) * q = j' + 1 + a * (q + 1) := by
      rw [Nat.sub_eq_iff_eq_add this]; ring
    rw [h2]; ring
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

lemma g_dp_eq_zero {d j : ℕ} (hd : d < p) (hj : d + 1 ≤ j) : g p j (d * p) = 0 := by
  unfold g
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : d * (q + 1) ≤ j * q := by nlinarith
  rw [Nat.sub_eq_zero_of_le this, zero_add, Nat.div_eq_of_lt (by omega)]

lemma sum_Icc_sub (d : ℕ) : ∑ j ∈ Icc 1 d, (d + 1 - j) = (d + 1).choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.choose_succ_succ (d + 1), Nat.choose_one_right, ← ih]
    have : ∑ j ∈ Icc 1 d, (d + 1 + 1 - j) = ∑ j ∈ Icc 1 d, ((d + 1 - j) + 1) :=
      sum_congr rfl fun j hj => by have := (mem_Icc.1 hj).2; omega
    rw [this, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega

/-- **Corollary 2.3**, the exponent: `B_n(dp) = d + (d - 1) + ⋯ + 1 = binom(d+1, 2)` for `1 ≤ d < p` and
`n ≥ d`. -/
theorem B_dp {d n : ℕ} (hd : d < p) (hn : d ≤ n) : B p n (d * p) = (d + 1).choose 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [B, ← sum_Icc_sub]
    exact sum_congr rfl fun j hj => g_dp hd (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
  | succ n hn ih => rw [B_succ, ih, g_dp_eq_zero hd (by omega), add_zero]

/-- **Corollary 2.3**, first part: `p^q ∣ G_dp(T)` with `q = binom(d+1, 2)`, for `1 ≤ d < p`, `n ≥ d` and every
`n × n` table `T`. -/
theorem pow_q_dvd_G [Fact p.Prime] {d n : ℕ} (hd : d < p) (hn : d ≤ n) (T : Matrix (Fin n) (Fin n) ℕ) :
    (p : ℤ) ^ (d + 1).choose 2 ∣ G (d * p) T := by
  rw [← B_dp hd hn]
  exact pow_B_dvd_G _ T

/-- **Corollary 2.3**, second part: if `n ≥ d + 1`, `T` is regular with border `dp` and some entry is at least `p`,
then `p^(q+1) ∣ G_dp(T)`. -/
theorem pow_q_succ_dvd_G [hp : Fact p.Prime] {d n : ℕ} (hd : d < p) (hn : d + 1 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℕ) (hreg : IsRegular (d * p) T) (u v : Fin n) (huv : p ≤ T u v) :
    (p : ℤ) ^ ((d + 1).choose 2 + 1) ∣ G (d * p) T := by
  rw [← B_dp hd (by omega : d ≤ n)]
  refine pow_B_succ_dvd_G_of_row T hreg u ?_
  rw [g_dp_eq_zero hd hn]
  have h1 : 1 ≤ padicValNat p (T u v)! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.out.pos huv)
  exact lt_of_lt_of_le h1 (single_le_sum (f := fun j => padicValNat p (T u j)!) (fun _ _ => Nat.zero_le _)
    (mem_univ v))

/-- **Corollary 2.3**, last part: `p^10 ∣ D_4p` for every prime `p ≥ 5`. -/
theorem pow_ten_dvd_D [Fact p.Prime] (hp : 5 ≤ p) : (p : ℤ) ^ 10 ∣ D (4 * p) := by
  have := pow_q_dvd_G (p := p) (d := 4) (n := 4 * p) (by omega) (by omega) (constTable (4 * p) 1)
  simp only [show (4 : ℕ) + 1 = 5 from rfl, show Nat.choose 5 2 = 10 from rfl] at this
  simpa [D] using this

end AlonTarsiFourP
