/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormLongCycle

/-!
# Proposition 3.10 (the norm reduction)

`normProp`: for `s = dp`, `q = C(d+1, 2)` and every identity `(x_0 + ⋯ + x_d)^s = B_0 + ∑_j Ψ_j B_j^*` with `B_0`
reduced, and every `m` with `|m| = s` and all entries less than `p`: `p^q ∣ b_m` and `h_s(m) ≡ m! b_m/p^q (mod p)`.

Proof as in the paper: with `n = p^q` substitute the windings `z_w` of `det Z_n(t)`; the coefficient `d_m` of
`∏ x_(i,k)^(m_k)` in `det Z_n(1)^s` satisfies `(m!)^n d_m = G_s(C_n(m))` (`G_cycT`), the multiples of `Ψ_j(z)` contribute
multiples of `p^(q+1)` (`claimA_norm`), and `[∏ x_(i,k)^(m_k)] F(z) ≡ [x^m] F (mod p)` (`claimB_int`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

lemma sum_mext (hdp : d < p) (m : Fin (d + 1) → ℕ) : ∑ j, mext (p := p) m j = ∑ k, m k := by
  have h1 : ∑ j, mext (p := p) m j = ∑ j ∈ range p, (if h : j < d + 1 then m ⟨j, h⟩ else 0) :=
    Fin.sum_univ_eq_sum_range (fun j => if h : j < d + 1 then m ⟨j, h⟩ else 0) p
  have h2 : ∑ k, m k = ∑ j ∈ range (d + 1), (if h : j < d + 1 then m ⟨j, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < d + 1 then m ⟨j, h⟩ else 0) (d + 1)]
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [dif_pos k.isLt]
  rw [h1, h2]
  symm
  apply sum_subset (range_subset_range.2 (show d + 1 ≤ p by omega))
  intro j _ hj
  rw [mem_range, not_lt] at hj
  rw [dif_neg (by omega)]

lemma rename_eval₂Hom_zW {n : ℕ} [NeZero n] (hd : d < n) (g : Fin n) (F : MvPolynomial (Fin (d + 1)) ℤ) :
    rename (shN g) (eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F) = eval₂Hom (Int.castRingHom (RX n d)) (zW n d) F := by
  have : (rename (shN g)).toRingHom.comp (eval₂Hom (Int.castRingHom (RX n d)) (zW n d)) =
      eval₂Hom (Int.castRingHom (RX n d)) (zW n d) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun k => by
      simp only [RingHom.comp_apply, eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, zW]
      exact rename_shN_coeff_det hd _ g)
  exact congrArg (fun f => f F) this

lemma coeff_intCast_mul {σ : Type*} (c : ℤ) (G : MvPolynomial σ ℤ) (μ : σ →₀ ℕ) :
    ((c : MvPolynomial σ ℤ) * G).coeff μ = c * G.coeff μ := by
  rw [show (c : MvPolynomial σ ℤ) = C c by rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id],
    coeff_C_mul]

lemma not_dvd_prod_factorial {α : Fin (d + 1) → ℕ} (hα : ∀ k, α k < p) (n : ℕ) :
    ¬ (p : ℤ) ∣ (∏ k, ((α k)! : ℤ)) ^ n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => factorial_ne_zero_zmod (hα k))

/-- The quotient of a polynomial with coefficients divisible by `c`. -/
noncomputable def divPoly (B : MvPolynomial (Fin (d + 1)) ℤ) (c : ℤ) : MvPolynomial (Fin (d + 1)) ℤ :=
  ∑ β ∈ B.support, monomial β (B.coeff β / c)

lemma coeff_divPoly (B : MvPolynomial (Fin (d + 1)) ℤ) (c : ℤ) (β : Fin (d + 1) →₀ ℕ) :
    (divPoly B c).coeff β = B.coeff β / c := by
  classical
  rw [divPoly, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, Int.zero_ediv]

lemma C_mul_divPoly {B : MvPolynomial (Fin (d + 1)) ℤ} {c : ℤ} (h : ∀ β ∈ B.support, c ∣ B.coeff β) :
    C c * divPoly B c = B := by
  ext β
  rw [coeff_C_mul, coeff_divPoly]
  by_cases hβ : β ∈ B.support
  · exact Int.mul_ediv_cancel' (h β hβ)
  · rw [MvPolynomial.notMem_support_iff.1 hβ, Int.zero_ediv, mul_zero]

/-- **Proposition 3.10.** -/
theorem normProp (hp2 : p ≠ 2) (hd1 : 1 ≤ d) (hdp : d < p) {B0 : MvPolynomial (Fin (d + 1)) ℤ}
    {Bst : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ}
    (hid : (∑ k, X k : MvPolynomial (Fin (d + 1)) ℤ) ^ (d * p) = B0 + ∑ j : Fin (d + 1), Psi p d j * Bst j)
    (hred : IsRedP (p := p) B0) (m : Fin (d + 1) → ℕ) (hm : ∀ k, m k < p) (hsum : ∑ k, m k = d * p) :
    (p : ℤ) ^ (d + 1).choose 2 ∣ B0.coeff (toExp m) ∧
    hcoef p (d * p) (mext m) =
      (∏ k, ((m k)! : ZMod p)) * ((B0.coeff (toExp m) / (p : ℤ) ^ (d + 1).choose 2 : ℤ) : ZMod p) := by
  classical
  set q := (d + 1).choose 2 with hq
  have hq1 : 1 ≤ q := Nat.choose_pos (by omega)
  set n := p ^ q with hn
  haveI : NeZero n := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hpn : p ≤ n := Nat.le_self_pow (by omega) p
  have hdn : d < n := by omega
  have hodd : Odd n := (hp.out.odd_of_ne_two hp2).pow
  set ev := eval₂Hom (Int.castRingHom (RX n d)) (zW n d) with hev
  have hEv : (∑ k, zW n d k) ^ (d * p) = ev B0 + ∑ j : Fin (d + 1), ev (Psi p d j) * ev (Bst j) := by
    have := congrArg ev hid
    simpa [map_sum, map_pow, map_add, map_mul, hev] using this
  -- the error terms
  have hE : ∀ α : Fin (d + 1) →₀ ℕ, (∀ k, α k < p) → (p : ℤ) ^ (q + 1) ∣
      (∑ j : Fin (d + 1), ev (Psi p d j) * ev (Bst j)).coeff (unpsiT α) := by
    intro α hα
    rw [MvPolynomial.coeff_sum]
    refine dvd_sum fun j _ => ?_
    have h1 := rename_coeff_det_Zt_pn (p := p) (n := n) (d := d) hdn hdp j
    rw [show ev (Psi p d j) = rename specY (((Zt (p * n) d).det).coeff j) from h1.symm, mul_comm]
    exact claimA_norm hn hdn (ev (Bst j)) (fun g => rename_eval₂Hom_zW hdn g _) α hα j
  -- `p^q ∣ d_α`
  have hD : ∀ α : Fin (d + 1) →₀ ℕ, (∀ k, α k < p) → (p : ℤ) ^ q ∣
      ((∑ k, zW n d k) ^ (d * p)).coeff (unpsiT α) := by
    intro α hα
    have hG := G_cycT (p := p) hdn hdp (d * p) (fun k => α k)
    have hdvd := pow_q_dvd_G (p := p) hdp (show d ≤ n by omega) (cycT n (mext (p := p) (fun k => α k)))
    have hα' : toExp (fun k => α k) = α := by ext; rfl
    rw [hG, hα'] at hdvd
    exact (Nat.prime_iff_prime_int.mp hp.out).pow_dvd_of_dvd_mul_left q
      (not_dvd_prod_factorial (fun k => hα k) n) (by simpa using hdvd)
  -- `p^k ∣ b_α` for all `k ≤ q`
  have hstep : ∀ k, k ≤ q → ∀ α ∈ B0.support, (p : ℤ) ^ k ∣ B0.coeff α := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro hk α hα
      have ih' := ih (by omega)
      have hαr : ∀ i, α i < p := hred α hα
      have hB := C_mul_divPoly ih'
      set D := divPoly B0 ((p : ℤ) ^ k) with hD'
      have hcB := claimB_int (p := p) hn hdn hodd D α
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcB
      obtain ⟨t, ht⟩ := hcB
      have e1 : (ev B0).coeff (unpsiT α) = (p : ℤ) ^ k * (ev D).coeff (unpsiT α) := by
        conv_lhs => rw [← hB]
        rw [map_mul, eval₂Hom_C, eq_intCast, coeff_intCast_mul]
      have e2 : B0.coeff α = (p : ℤ) ^ k * D.coeff α := by
        conv_lhs => rw [← hB]
        rw [coeff_C_mul]
      have e3 := congrArg (fun F => F.coeff (unpsiT α)) hEv
      simp only [MvPolynomial.coeff_add] at e3
      have hdα := hD α hαr
      have hEα := hE α hαr
      have h1 : (p : ℤ) ^ (k + 1) ∣ ((∑ k, zW n d k) ^ (d * p)).coeff (unpsiT α) :=
        (pow_dvd_pow _ hk).trans hdα
      have h2 : (p : ℤ) ^ (k + 1) ∣ (∑ j : Fin (d + 1), ev (Psi p d j) * ev (Bst j)).coeff (unpsiT α) :=
        (pow_dvd_pow _ (by omega)).trans hEα
      have : B0.coeff α = ((∑ k, zW n d k) ^ (d * p)).coeff (unpsiT α) -
          (∑ j : Fin (d + 1), ev (Psi p d j) * ev (Bst j)).coeff (unpsiT α) + (p : ℤ) ^ (k + 1) * t := by
        rw [e2, e3, e1]
        have : D.coeff α = (ev D).coeff (unpsiT α) + p * t := by linarith
        rw [this, pow_succ]; ring
      rw [this]
      exact dvd_add (dvd_sub h1 h2) (dvd_mul_right _ _)
  -- the conclusion
  have hdvdm : (p : ℤ) ^ q ∣ B0.coeff (toExp m) := by
    by_cases hmem : toExp m ∈ B0.support
    · exact hstep q le_rfl _ hmem
    · rw [MvPolynomial.notMem_support_iff.1 hmem]; exact dvd_zero _
  refine ⟨hdvdm, ?_⟩
  have hB := C_mul_divPoly (hstep q le_rfl)
  set D := divPoly B0 ((p : ℤ) ^ q) with hD'
  have hcB := claimB_int (p := p) hn hdn hodd D (toExp m)
  have e1 : (ev B0).coeff (unpsiT (toExp m)) = (p : ℤ) ^ q * (ev D).coeff (unpsiT (toExp m)) := by
    conv_lhs => rw [← hB]
    rw [map_mul, eval₂Hom_C, eq_intCast, coeff_intCast_mul]
  have e3 := congrArg (fun F => F.coeff (unpsiT (toExp m))) hEv
  simp only [MvPolynomial.coeff_add] at e3
  obtain ⟨E', hE'⟩ := hE (toExp m) hm
  set dm := ((∑ k, zW n d k) ^ (d * p)).coeff (unpsiT (toExp m)) with hdm
  have hdmq : dm / (p : ℤ) ^ q = (ev D).coeff (unpsiT (toExp m)) + p * E' := by
    rw [e3, e1, hE', pow_succ]
    rw [show (p : ℤ) ^ q * (ev D).coeff (unpsiT (toExp m)) + (p : ℤ) ^ q * p * E' =
      (p : ℤ) ^ q * ((ev D).coeff (unpsiT (toExp m)) + p * E') by ring]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  -- Cor. 3.9 and `G_s(C_n(m)) = (m!)^n d_m`
  have hs : d * p ≤ (p - 1) * p := Nat.mul_le_mul_right _ (by omega)
  have hm' : ∀ j, mext (p := p) m j < p := fun j => by
    simp only [mext]; split_ifs
    · exact hm _
    · exact hp.out.pos
  have hlong := longCycles hp2 hq1 hs (mext (p := p) m) hm' (by rw [sum_mext hdp, hsum])
  rw [B_dp hdp (le_of_lt hdp)] at hlong
  rw [← hlong, G_cycT hdn hdp, Int.mul_ediv_assoc _ (hD (toExp m) hm), Int.cast_mul, hdmq, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, hcB, coeff_divPoly]
  push_cast
  rw [hn, ZMod.pow_card_pow]

end AlonTarsiFourP
