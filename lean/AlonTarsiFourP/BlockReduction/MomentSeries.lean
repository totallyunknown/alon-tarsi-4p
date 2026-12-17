/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.BinaryDoubleStar

/-!
# The moment series of a seed

For a `𝔽_p`-algebra `R` and a circulant `M` over `R` with seed `m = M_(0, ·)`, the scaled moments are
`Y_i(M) = ∑_t t^i/i! m_t`, and the moment series `∑_(i<p) Y_i(M) u^i` is multiplicative modulo `u^p`:
`momQ : CircA p R →+* R[u]/(u^p)` is a ring homomorphism (`momQ`). This is the product rule `E(ru) E(tu) ≡ E((r+t)u)`
of Section 4.4 for arbitrary seeds.
-/

namespace AlonTarsiFourP

open Finset Polynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

lemma factorial_ne_zero_zmodp {i : ℕ} (hi : i < p) : ((i ! : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)

lemma choose_div {d j : ℕ} (hd : d < p) (hj : j ≤ d) :
    ((d.choose j : ℕ) : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹ = ((j ! : ℕ) : ZMod p)⁻¹ * (((d - j) ! : ℕ) : ZMod p)⁻¹ := by
  have h := Nat.choose_mul_factorial_mul_factorial hj
  have h' : ((d.choose j : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p) * (((d - j) ! : ℕ) : ZMod p) = ((d ! : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, h]
  have h1 := factorial_ne_zero_zmodp (p := p) (show j < p by omega)
  have h2 := factorial_ne_zero_zmodp (p := p) (show d - j < p by omega)
  have h3 := factorial_ne_zero_zmodp (p := p) hd
  have h4 : ((d.choose j : ℕ) : ZMod p) ≠ 0 := by
    intro h0; apply h3; rw [← h', h0]; ring
  rw [← h']
  field_simp

variable {R : Type*} [CommRing R] [Algebra (ZMod p) R]

/-- The coefficient `t^i/i!`. -/
noncomputable def cmom (t : Fin p) (i : ℕ) : R := algebraMap (ZMod p) R ((((t : ℕ) : ZMod p)) ^ i * ((i ! : ℕ) : ZMod p)⁻¹)

/-- The scaled moment `Y_i(M) = ∑_t t^i/i! M_(0,t)`. -/
noncomputable def momC (i : ℕ) (M : CircA p R) : R := ∑ t, cmom t i * M.1 0 t

lemma cast_fin_add (s v : Fin p) : (((s + v : Fin p) : ℕ) : ZMod p) = ((s : ℕ) : ZMod p) + ((v : ℕ) : ZMod p) := by
  rw [Fin.val_add, ZMod.natCast_mod]; push_cast; ring

lemma cmom_add {d : ℕ} (hd : d < p) (s v : Fin p) :
    cmom (R := R) (s + v) d = ∑ j ∈ range (d + 1), cmom s j * cmom v (d - j) := by
  simp only [cmom, ← map_mul, ← map_sum]
  congr 1
  rw [cast_fin_add, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (((s : ℕ) : ZMod p) ^ j * ((v : ℕ) : ZMod p) ^ (d - j) * (d.choose j : ZMod p)) * ((d ! : ℕ) : ZMod p)⁻¹ =
    ((s : ℕ) : ZMod p) ^ j * ((v : ℕ) : ZMod p) ^ (d - j) * (((d.choose j : ℕ) : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹)
    by push_cast; ring, choose_div hd hj']
  ring

lemma momC_mul {d : ℕ} (hd : d < p) (M N : CircA p R) :
    momC d (M * N) = ∑ j ∈ range (d + 1), momC j M * momC (d - j) N := by
  simp only [momC, Subring.coe_mul, Matrix.mul_apply]
  have h1 : ∀ t, cmom (R := R) t d * ∑ s, M.1 0 s * N.1 s t = ∑ s, cmom t d * M.1 0 s * N.1 0 (t - s) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [circ_apply_eq N.2 s t]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ s, ∑ t, cmom (R := R) t d * M.1 0 s * N.1 0 (t - s) =
      ∑ v, cmom (R := R) (s + v) d * M.1 0 s * N.1 0 v := by
    intro s
    exact (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun v => by simp).symm
  simp only [h2, cmom_add hd, Finset.sum_mul, Finset.mul_sum]
  have h3 : ∀ s : Fin p, ∑ v : Fin p, ∑ j ∈ range (d + 1), cmom (R := R) s j * cmom v (d - j) * M.1 0 s * N.1 0 v =
      ∑ j ∈ range (d + 1), ∑ v : Fin p, cmom (R := R) s j * cmom v (d - j) * M.1 0 s * N.1 0 v :=
    fun s => Finset.sum_comm
  rw [Finset.sum_congr rfl fun s _ => h3 s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => by ring

lemma momC_one (d : ℕ) : momC d (1 : CircA p R) = if d = 0 then 1 else 0 := by
  classical
  simp only [momC, OneMemClass.coe_one, Matrix.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true, mul_one, cmom]
    split_ifs with h
    · subst h; simp
    · simp [zero_pow h]
  · intro t _ ht; rw [if_neg (Ne.symm ht), mul_zero]
  · simp

lemma momC_add (d : ℕ) (M N : CircA p R) : momC d (M + N) = momC d M + momC d N := by
  simp only [momC, AddMemClass.coe_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- The moment series `∑_(i<p) Y_i(M) u^i`. -/
noncomputable def mser (M : CircA p R) : R[X] := ∑ i ∈ range p, Polynomial.C (momC i M) * Polynomial.X ^ i

lemma coeff_mser (M : CircA p R) (d : ℕ) : (mser M).coeff d = if d < p then momC d M else 0 := by
  simp only [mser, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

variable (R) in
/-- The ideal `(u^p)`. -/
noncomputable def uIdeal : Ideal R[X] := Ideal.span {Polynomial.X ^ p}

lemma mem_uIdeal_iff (f : R[X]) : f ∈ uIdeal (p := p) R ↔ ∀ d < p, f.coeff d = 0 := by
  rw [uIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

/-- **The moment series is multiplicative modulo `u^p`.** -/
noncomputable def momQ : CircA p R →+* R[X] ⧸ uIdeal (p := p) R where
  toFun M := Ideal.Quotient.mk _ (mser M)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (uIdeal (p := p) R)), Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_mser, if_pos hd, momC_one, Polynomial.coeff_one]
    split_ifs with h1 h2 <;> simp_all
  map_mul' M N := by
    rw [← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_mser, if_pos hd, momC_mul hd, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_eq_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < p := by have := Finset.mem_range.mp hj; omega
    rw [coeff_mser, coeff_mser, if_pos hj', if_pos (by omega)]
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (uIdeal (p := p) R)), Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_mser, if_pos hd]
    simp [momC]
  map_add' M N := by
    rw [← map_add, Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_uIdeal_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, coeff_mser, coeff_mser, coeff_mser, if_pos hd, if_pos hd,
      if_pos hd, momC_add, sub_self]

lemma momQ_apply (M : CircA p R) : momQ M = Ideal.Quotient.mk (uIdeal (p := p) R) (mser M) := rfl

end AlonTarsiFourP
