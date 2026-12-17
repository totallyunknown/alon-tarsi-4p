/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormForms

/-!
# Two evaluations of the norm forms (Prop. 3.10, Prop. 3.11)

* `Psi_modp`: `Ψ_j ≡ x_j^p (mod p)`: in characteristic `p` the `p`-th power of `Mrep(f)` is the scalar `f^p`, and the
  Frobenius is injective on `𝔽_p[x][T]`.
* `det_Zt_one`: `det Z_n(t) = ∏_i x_(i,0) + t ∏_i x_(i,1)` for steps `{0, 1}` (`n` odd, `n ≥ 2`).
* `Psi_esymm`: `Ψ_j(e(t)) = e_j(t_1^p, …, t_d^p)`, since `∑_r e_r(t) u^r = ∏_i (1 + t_i u)` and the norm of
  `1 + a u` is `1 + a^p T`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section ModP

variable {d : ℕ}

lemma aeval_X_int_eq_map {σ : Type*} (F : MvPolynomial σ ℤ) :
    aeval (X : σ → MvPolynomial σ (ZMod p)) F = MvPolynomial.map (Int.castRingHom (ZMod p)) F := by
  have : (aeval (X : σ → MvPolynomial σ (ZMod p)) : MvPolynomial σ ℤ →ₐ[ℤ] _).toRingHom =
      MvPolynomial.map (Int.castRingHom (ZMod p)) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  exact congrArg (fun f => f F) this

lemma Mrep_C_mul_X_pow_mat {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    Mrep p R (Polynomial.C r * Polynomial.X ^ k) = Matrix.diagonal (fun _ => Polynomial.C r) * ST p R ^ k := by
  rw [Mrep, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Matrix.algebraMap_eq_diagonal]
  rfl

lemma sum_diagonal' {R : Type*} [CommRing R] {ι : Type*} (t : Finset ι) (f : ι → R) :
    ∑ k ∈ t, (Matrix.diagonal fun _ : Fin p => f k) = Matrix.diagonal fun _ => ∑ k ∈ t, f k := by
  classical
  refine Matrix.ext fun a b => ?_
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **`Ψ_j ≡ x_j^p (mod p)`.** -/
theorem Psi_modp (hd : d < p) (j : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (Psi p d j) =
      if h : j < d + 1 then (X ⟨j, h⟩ : MvPolynomial (Fin (d + 1)) (ZMod p)) ^ p else 0 := by
  classical
  have key := det_Mrep_seedPoly (R := MvPolynomial (Fin (d + 1)) (ZMod p)) hd X j
  have hmap : eval₂Hom (Int.castRingHom (MvPolynomial (Fin (d + 1)) (ZMod p))) X (Psi p d j) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (Psi p d j) := by
    have : (eval₂Hom (Int.castRingHom (MvPolynomial (Fin (d + 1)) (ZMod p))) X :
        MvPolynomial (Fin (d + 1)) ℤ →+* MvPolynomial (Fin (d + 1)) (ZMod p)) =
        MvPolynomial.map (Int.castRingHom (ZMod p)) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
    rw [this]
  rw [← hmap, ← key]
  set A := Mrep p (MvPolynomial (Fin (d + 1)) (ZMod p)) (seedPoly (X : Fin (d + 1) → MvPolynomial _ (ZMod p)))
    with hA
  set s : Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p)) :=
    ∑ k : Fin (d + 1), Polynomial.C ((X k : MvPolynomial (Fin (d + 1)) (ZMod p)) ^ p) * Polynomial.X ^ k.val with hs
  have hpow : A ^ p = Matrix.diagonal fun _ => s := by
    rw [hA, ← map_pow, seedPoly, sum_pow_char, map_sum]
    have : ∀ k : Fin (d + 1), Mrep p (MvPolynomial (Fin (d + 1)) (ZMod p))
        ((Polynomial.C (X k : MvPolynomial (Fin (d + 1)) (ZMod p)) * Polynomial.X ^ k.val) ^ p) =
        Matrix.diagonal fun _ => Polynomial.C ((X k : MvPolynomial (Fin (d + 1)) (ZMod p)) ^ p) *
          Polynomial.X ^ k.val := by
      intro k
      rw [mul_pow, ← map_pow, ← pow_mul, Mrep_C_mul_X_pow_mat, mul_comm k.val p, pow_mul, ST_pow_p,
        Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
      rfl
    simp only [this, hs]
    exact sum_diagonal' _ _
  have hdet : A.det ^ p = s ^ p := by
    rw [← Matrix.det_pow, hpow, Matrix.det_diagonal, prod_const, card_univ, Fintype.card_fin]
  have hinj := frobenius_inj (Polynomial (MvPolynomial (Fin (d + 1)) (ZMod p))) p
  have hA' : A.det = s := hinj (by simpa [frobenius_def] using hdet)
  rw [hA', hs, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨j, h⟩]
    · rw [if_pos rfl]
    · intro k hk; rw [if_neg (fun h' => hk (Fin.ext h'.symm))]
  · exact sum_eq_zero fun k _ => if_neg (fun h' => h (by rw [h']; exact k.isLt))

end ModP

section One

variable {n : ℕ} [NeZero n]

lemma stp_one (hn : 2 ≤ n) : stp (n := n) (w := 1) 1 = 1 := by
  apply Fin.ext; rw [val_stp (by omega)]; simp [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]

lemma stp_zero : stp (n := n) (w := 1) 0 = 0 := by
  apply Fin.ext; simp [stp]

lemma g_const_of_valid_one (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)} {g : Fin n → Fin (1 + 1)}
    (hc : ∀ i, i = σ i + stp (g i)) : ∀ i, g i = g 0 := by
  have hσ : ∀ i, σ i = i - stp (g i) := fun i => by
    have := hc i
    rw [eq_sub_iff_add_eq, ← this]
  have h01 : ∀ a : Fin (1 + 1), a = 0 ∨ a = 1 := fun a => by
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp
  have hne : (1 : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have step : ∀ i, g i = 1 → g (i - 1) = 1 := by
    intro i hi
    rcases h01 (g (i - 1)) with h | h
    · exfalso
      have e1 : σ i = σ (i - 1) := by
        rw [hσ, hσ, hi, h, stp_one hn, stp_zero, sub_zero]
      have := σ.injective e1
      apply hne
      have h2 : i - (i - 1) = 0 := by rw [← this, sub_self]
      rwa [sub_sub_cancel] at h2
    · exact h
  have prop : ∀ i, g i = 1 → ∀ k : ℕ, g (i - k • 1) = 1 := by
    intro i hi k
    induction k with
    | zero => simpa using hi
    | succ k ih => rw [succ_nsmul, ← sub_sub]; exact step _ ih
  have all1 : ∀ i j, g i = 1 → g j = 1 := by
    intro i j hi
    have := prop i hi (i - j).val
    rwa [nsmul_one_val, sub_sub_cancel] at this
  intro i
  rcases h01 (g 0) with h0 | h0
  · rcases h01 (g i) with hi | hi
    · rw [hi, h0]
    · exact absurd (all1 i 0 hi) (by rw [h0]; decide)
  · exact (all1 0 i h0).trans h0.symm

lemma prod_X_eq_unpsiT {w : ℕ} (j : Fin (w + 1)) :
    ∏ i : Fin n, (X (i, j) : MvPolynomial (Fin n × Fin (w + 1)) ℤ) = monomial (unpsiT (Finsupp.single j 1)) 1 := by
  rw [unpsiT_single_eq_monoT, monoT, monomial_sum_one]
  refine Fintype.prod_equiv (Equiv.subRight (stp j)).symm _ _ fun i => ?_
  rw [X, Equiv.subRight_symm_apply, Equiv.subRight_apply, add_sub_cancel_right]

/-- **`det Z_n(t)` for the steps `{0, 1}`.** -/
theorem det_Zt_one (hn : 2 ≤ n) (hodd : Odd n) :
    (Zt n 1).det = Polynomial.C (∏ i : Fin n, X (i, 0)) + Polynomial.C (∏ i : Fin n, X (i, 1)) * Polynomial.X := by
  classical
  ext k μ
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, MvPolynomial.coeff_add]
  by_cases hμ : ∃ j : Fin (1 + 1), μ = unpsiT (Finsupp.single j 1)
  · obtain ⟨j, rfl⟩ := hμ
    rw [coeff_det_Zt_single (by omega) hodd, prod_X_eq_unpsiT, prod_X_eq_unpsiT]
    have hinj : ∀ a b : Fin (1 + 1), unpsiT (n := n) (Finsupp.single a 1) = unpsiT (Finsupp.single b 1) → a = b := by
      intro a b h
      have := congrArg (fun f => f (0, a)) h
      simp only [unpsiT_apply, Finsupp.single_apply, if_true] at this
      split_ifs at this with hba
      exact hba.symm
    rcases j with ⟨j, hj⟩
    interval_cases j
    · split_ifs with h1 h2 <;> simp_all [coeff_monomial]
    · split_ifs with h1 h2 <;> simp_all [coeff_monomial]
  · push Not at hμ
    rw [coeff_det_Zt]
    have h0 : ∀ σ : Equiv.Perm (Fin n), ∀ g : Fin n → Fin (1 + 1),
        (if (∀ i, i = σ i + stp (g i)) ∧ k = ∑ i, wrapN (σ i) (g i) ∧ μ = monoT σ g then
          (Equiv.Perm.sign σ : ℤ) else 0) = 0 := by
      intro σ g
      rw [if_neg]
      rintro ⟨hc, -, h⟩
      apply hμ (g 0)
      rw [h]
      ext ⟨r, j'⟩
      rw [monoT_apply, unpsiT_apply, Finsupp.single_apply, g_const_of_valid_one hn hc]
    simp only [h0, sum_const_zero]
    rw [prod_X_eq_unpsiT, prod_X_eq_unpsiT]
    split_ifs <;> simp [coeff_monomial, Ne.symm (hμ 0), Ne.symm (hμ 1)]

end One

section Esymm

variable {R : Type*} [CommRing R]

/-- **The norm of `1 + a u`** is `1 + a^p T`. -/
lemma det_Mrep_one_add (hp2 : p ≠ 2) (a : R) :
    (Mrep p R (1 + Polynomial.C a * Polynomial.X)).det = 1 + Polynomial.C (a ^ p) * Polynomial.X := by
  have h1 : (1 : Polynomial R) + Polynomial.C a * Polynomial.X = seedPoly (![1, a] : Fin (1 + 1) → R) := by
    rw [seedPoly, Fin.sum_univ_two]; simp
  rw [h1, Mrep_seedPoly (by have := hp.out.two_le; omega), ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_Zt_one hp.out.two_le (hp.out.odd_of_ne_two hp2)]
  rw [RingHom.map_add, RingHom.map_mul, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod, aeval_X]
  simp [prod_const, map_pow]

lemma coeff_prod_one_add {d : ℕ} (a : Fin d → R) (r : ℕ) :
    (∏ i, (1 + Polynomial.C (a i) * Polynomial.X)).coeff r = ∑ t ∈ powersetCard r univ, ∏ i ∈ t, a i := by
  classical
  rw [prod_one_add, Polynomial.finset_sum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

lemma seedPoly_esymm {d : ℕ} :
    seedPoly (fun r : Fin (d + 1) => (esymm (Fin d) ℤ r : MvPolynomial (Fin d) ℤ)) =
      ∏ i : Fin d, (1 + Polynomial.C (X i) * Polynomial.X) := by
  classical
  ext r : 1
  rw [coeff_prod_one_add, seedPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hr : r < d + 1
  · rw [Fintype.sum_eq_single ⟨r, hr⟩, if_pos rfl, esymm]
    intro k hk; rw [if_neg (fun h => hk (Fin.ext h.symm))]
  · rw [sum_eq_zero fun k _ => if_neg (fun h => hr (by rw [h]; exact k.isLt)),
      powersetCard_eq_empty.2 (by rw [card_univ, Fintype.card_fin]; omega), sum_empty]

/-- **`Ψ_j(e(t)) = e_j(t^p)`.** -/
theorem Psi_esymm (hp2 : p ≠ 2) {d : ℕ} (hd : d < p) (j : ℕ) :
    eval₂Hom (Int.castRingHom (MvPolynomial (Fin d) ℤ)) (fun r : Fin (d + 1) => esymm (Fin d) ℤ r) (Psi p d j) =
      aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ) ^ p) (esymm (Fin d) ℤ j) := by
  rw [← det_Mrep_seedPoly hd, seedPoly_esymm]
  set dm : Polynomial (MvPolynomial (Fin d) ℤ) →* Polynomial (MvPolynomial (Fin d) ℤ) :=
    (Matrix.detMonoidHom).comp (Mrep p (MvPolynomial (Fin d) ℤ)).toMonoidHom with hdm
  have hdm' : ∀ f, dm f = (Mrep p (MvPolynomial (Fin d) ℤ) f).det := fun f => rfl
  rw [← hdm', map_prod]
  simp only [hdm', det_Mrep_one_add hp2]
  rw [show (∏ i : Fin d, (1 + Polynomial.C ((X i : MvPolynomial (Fin d) ℤ) ^ p) * Polynomial.X)) =
    ∏ i : Fin d, (1 + Polynomial.C ((fun i => (X i : MvPolynomial (Fin d) ℤ) ^ p) i) * Polynomial.X) from rfl,
    coeff_prod_one_add, esymm, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_prod]
  simp

end Esymm

end AlonTarsiFourP
