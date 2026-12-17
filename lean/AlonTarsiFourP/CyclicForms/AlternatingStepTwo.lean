/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.BinomialDeterminantValue

/-!
# Step 2 of Prop. 3.11

* `sum_esymm_eq_prod`: `∑_r e_r(t) = ∏_i (1 + t_i)`.
* `coeff_mul_prod_one_add_pow`: `[t^μ] G(t) ∏_i (1 + t_i)^s = ∑_a G_a ∏_i binom(s, μ_i - a_i)`.
* `antisym`: for an alternating `G` and `F(a) = ∏_i f_i(a_i)`, `d! ∑_a G_a F(a) = ∑_a G_a det(f_i(a_j))`.
* `step2`: `p^q ∣ 𝓘((x_0 + ⋯ + x_d)^(dp) φ)` and `𝓘(⋯)/p^q ≡ C_d (L_1 ⊗ ⋯ ⊗ L_d)(Δ(t) φ(e(t))) (mod p)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

lemma sum_esymm_eq_prod {R : Type*} [CommRing R] :
    ∑ r : Fin (d + 1), esymm (Fin d) R (r : ℕ) = ∏ i : Fin d, (1 + X i) := by
  classical
  rw [prod_one_add, ← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin d)).powerset) (t := range (d + 1))
    (g := fun t => t.card) (fun t _ => by
      rw [mem_range, Nat.lt_succ_iff]
      exact (card_le_univ t).trans (by rw [Fintype.card_fin]))]
  rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ t ∈ (univ : Finset (Fin d)).powerset with t.card = r,
    ∏ i ∈ t, (X i : MvPolynomial (Fin d) R)) (d + 1)]
  refine sum_congr rfl fun r _ => ?_
  rw [esymm, powersetCard_eq_filter]

lemma coeff_prod_one_add_pow {R : Type*} [CommRing R] (s : ℕ) (ν : Fin d →₀ ℕ) :
    (∏ i : Fin d, (1 + (X i : MvPolynomial (Fin d) R)) ^ s).coeff ν = ∏ i, ((s.choose (ν i) : ℕ) : R) := by
  classical
  have h1 : ∀ i : Fin d, (1 + (X i : MvPolynomial (Fin d) R)) ^ s =
      ∑ k ∈ range (s + 1), C ((s.choose k : ℕ) : R) * X i ^ k := by
    intro i
    rw [add_comm, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← map_natCast (C : R →+* MvPolynomial (Fin d) R), mul_comm]
  simp only [h1]
  rw [prod_univ_sum]
  rw [MvPolynomial.coeff_sum]
  have h2 : ∀ κ : Fin d → ℕ, ∏ i, C ((s.choose (κ i) : ℕ) : R) * (X i : MvPolynomial (Fin d) R) ^ κ i =
      monomial (Finsupp.equivFunOnFinite.symm κ) (∏ i, ((s.choose (κ i) : ℕ) : R)) := by
    intro κ
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), prod_mul_distrib, ← map_prod]
    rfl
  simp only [h2, coeff_monomial]
  have h3 : ∀ x : Fin d → ℕ, (Finsupp.equivFunOnFinite.symm x = ν) ↔ x = ⇑ν := fun x => by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [h3]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [mem_range, not_lt] at hi
    symm
    exact prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])

lemma coeff_mul_prod_one_add_pow {R : Type*} [CommRing R] (G : MvPolynomial (Fin d) R) (s : ℕ) (μ : Fin d →₀ ℕ) :
    (G * ∏ i : Fin d, (1 + (X i : MvPolynomial (Fin d) R)) ^ s).coeff μ =
      ∑ a ∈ G.support, G.coeff a * ∏ i, (if a i ≤ μ i then ((s.choose (μ i - a i) : ℕ) : R) else 0) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [sum_mul, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_monomial_mul', Fintype.prod_ite_zero]
  by_cases h : a ≤ μ
  · rw [if_pos h, if_pos (fun i => h i), coeff_prod_one_add_pow]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (fun i => h' i)), mul_zero]

/-- **Antisymmetrisation.** -/
lemma antisym {K : Type*} [CommRing K] (G : MvPolynomial (Fin d) K)
    (hG : ∀ σ : Equiv.Perm (Fin d), rename σ G = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • G) (f : Fin d → ℕ → K) :
    (d ! : K) * ∑ a ∈ G.support, G.coeff a * ∏ i, f i (a i) =
      ∑ a ∈ G.support, G.coeff a * (Matrix.of fun i j => f i (a j)).det := by
  classical
  set S := ∑ a ∈ G.support, G.coeff a * ∏ i, f i (a i) with hS
  have hσ : ∀ σ : Equiv.Perm (Fin d), ∑ a ∈ G.support, G.coeff a * ∏ i, f (σ i) (a i) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • S := by
    intro σ
    have hcoef : ∀ a, G.coeff a = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • G.coeff (Finsupp.equivMapDomain σ a) := by
      intro a
      have := coeff_rename_mapDomain σ σ.injective G a
      rw [hG, ← Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_smul] at this
      exact this.symm
    have hprod : ∀ a : Fin d →₀ ℕ, ∏ i, f (σ i) (a i) = ∏ i, f i ((Finsupp.equivMapDomain σ a) i) := by
      intro a
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      simp [Finsupp.equivMapDomain_apply]
    rw [hS, smul_sum]
    refine sum_nbij' (fun a => Finsupp.equivMapDomain σ a) (fun b => Finsupp.equivMapDomain σ.symm b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [MvPolynomial.mem_support_iff] at ha ⊢
      intro h0; apply ha; rw [hcoef, h0, smul_zero]
    · intro b hb
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      intro h0; apply hb
      have := hcoef (Finsupp.equivMapDomain σ.symm b)
      rw [h0] at this
      rw [show Finsupp.equivMapDomain σ (Finsupp.equivMapDomain σ.symm b) = b by
        ext i; simp [Finsupp.equivMapDomain_apply]] at this
      have hu := congrArg (fun x => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • x) this
      simp only [smul_zero] at hu
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at hu
      exact hu.symm
    · intro a _; ext i; simp [Finsupp.equivMapDomain_apply]
    · intro b _; ext i; simp [Finsupp.equivMapDomain_apply]
    · intro a _
      rw [hcoef a, hprod, smul_mul_assoc]
  have hdet : ∀ a : Fin d →₀ ℕ, (Matrix.of fun i j => f i (a j)).det =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∏ i, f (σ i) (a i) := by
    intro a
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]
    rfl
  simp only [hdet, mul_sum]
  rw [sum_comm]
  have : ∀ σ : Equiv.Perm (Fin d), ∑ a ∈ G.support, G.coeff a * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∏ i, f (σ i) (a i)) =
      S := by
    intro σ
    simp only [mul_smul_comm, ← smul_sum, hσ, smul_smul]
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma Gpoly_eq_AltA (phi : MvPolynomial (Fin (d + 1)) (ZMod p)) : Gpoly p d phi = AltA d phi := rfl

lemma factorial_ne_zero_modp (hdp : d < p) : ((d ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod hdp

/-- **Step 2 of Prop. 3.11.** -/
theorem step2 (hd1 : 1 ≤ d) (hdp : d < p) {phiZ : MvPolynomial (Fin (d + 1)) ℤ} (hphiZ : phiZ.IsHomogeneous (p - 1 - d)) :
    (p : ℤ) ^ (d + 1).choose 2 ∣ Iop p d ((∑ k, X k) ^ (d * p) * phiZ) ∧
    ((Iop p d ((∑ k, X k) ^ (d * p) * phiZ) / (p : ℤ) ^ (d + 1).choose 2 : ℤ) : ZMod p) =
      (Cconst d : ZMod p) * Ltensor p (topIndex d) (Gpoly p d (MvPolynomial.map (Int.castRingHom (ZMod p)) phiZ)) := by
  classical
  set q := (d + 1).choose 2 with hq
  set s := d * p with hs
  set A := AltA d phiZ with hA
  have hI : Iop p d ((∑ k, X k) ^ s * phiZ) = (A * ∏ i : Fin d, (1 + (X i : MvPolynomial (Fin d) ℤ)) ^ s).coeff (tgtI p d) := by
    rw [Iop, AltA, hA, AltA, map_mul, map_pow, map_sum]
    simp only [aeval_X]
    rw [sum_esymm_eq_prod, ← prod_pow]
    congr 1; ring
  have hlow : LowR (p - 2) A := by
    have := (lowR_vdm (k := d) (R := ℤ)).mul (lowR_aeval_esymm (k := d) hphiZ)
    exact this.mono (by omega)
  set f : Fin d → ℕ → ℤ := fun i x => if x ≤ tgtI p d i then (((s.choose (tgtI p d i - x)) : ℕ) : ℤ) else 0 with hf
  have hAlt : ∀ σ : Equiv.Perm (Fin d), rename σ A = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • A := by
    intro σ; rw [hA, rename_AltA, zsmul_eq_mul]
  have hanti := antisym A hAlt f
  rw [← coeff_mul_prod_one_add_pow, ← hI] at hanti
  -- the determinants
  have hentry : ∀ a ∈ A.support, (Matrix.of fun i j => f i (a j)) =
      Matrix.of fun i j : Fin d => (((d * p).choose ((i.val + 1) * p - (a j + 1)) : ℕ) : ℤ) := by
    intro a ha
    refine Matrix.ext fun i j => ?_
    have h1 := hlow a ha j
    have hp1 := hp.out.two_le
    have h2 : a j ≤ tgtI p d i := by
      have : p ≤ (i.val + 1) * p := Nat.le_mul_of_pos_left p (by omega)
      rw [tgtI_apply]; omega
    have h3 : tgtI p d i - a j = (i.val + 1) * p - (a j + 1) := by
      have : p ≤ (i.val + 1) * p := Nat.le_mul_of_pos_left p (by omega)
      rw [tgtI_apply]; omega
    simp only [Matrix.of_apply, hf]
    rw [if_pos h2, h3]
  have hdb : ∀ a ∈ A.support, (p : ℤ) ^ q ∣ (Matrix.of fun i j => f i (a j)).det ∧
      (((Matrix.of fun i j => f i (a j)).det / (p : ℤ) ^ q : ℤ) : ZMod p) =
        (Cconst d : ZMod p) * (Matrix.of fun (r : Fin d) j => Lfun p (r.val + 1) (a j)).det := by
    intro a ha
    rw [hentry a ha]
    obtain ⟨h1, h2⟩ := detBinom hd1 hdp (fun j => a j + 1) (fun j => by omega)
      (fun j => by have := hlow a ha j; omega)
    refine ⟨h1, ?_⟩
    rw [h2]
    congr 2
  choose y hy using fun a (ha : a ∈ A.support) => (hdb a ha).1
  -- divisibility
  have hsum : ∑ a ∈ A.support, A.coeff a * (Matrix.of fun i j => f i (a j)).det =
      (p : ℤ) ^ q * ∑ a ∈ A.support.attach, A.coeff a * y a.1 a.2 := by
    rw [mul_sum, ← sum_attach]
    refine sum_congr rfl fun a _ => ?_
    rw [hy a.1 a.2]; ring
  have hpd : ¬ (p : ℤ) ∣ (d ! : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact factorial_ne_zero_zmod hdp
  have hdvd : (p : ℤ) ^ q ∣ Iop p d ((∑ k, X k) ^ s * phiZ) :=
    (Nat.prime_iff_prime_int.mp hp.out).pow_dvd_of_dvd_mul_left q hpd ⟨_, by rw [hanti, hsum]⟩
  refine ⟨hdvd, ?_⟩
  obtain ⟨I', hI'⟩ := hdvd
  have hpq : ((p : ℤ) ^ q) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [hI', Int.mul_ediv_cancel_left _ hpq]
  have hmain : (d ! : ℤ) * I' = ∑ a ∈ A.support.attach, A.coeff a * y a.1 a.2 := by
    have := hanti
    rw [hI', hsum, ← mul_assoc, mul_comm (d ! : ℤ), mul_assoc] at this
    exact mul_left_cancel₀ hpq this
  -- reduce modulo `p`
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hmain
  push_cast at hcast
  have hy' : ∀ a (ha : a ∈ A.support), ((y a ha : ℤ) : ZMod p) =
      (Cconst d : ZMod p) * (Matrix.of fun (r : Fin d) j => Lfun p (r.val + 1) (a j)).det := by
    intro a ha
    rw [← (hdb a ha).2, hy a ha, Int.mul_ediv_cancel_left _ hpq]
  rw [sum_congr rfl fun a _ => by rw [hy' a.1 a.2]] at hcast
  rw [sum_attach A.support (fun a => (A.coeff a : ZMod p) * ((Cconst d : ZMod p) *
    (Matrix.of fun (r : Fin d) j => Lfun p (r.val + 1) (a j)).det))] at hcast
  -- the same sum over the support of `Ā`
  set Ab := Gpoly p d (MvPolynomial.map (Int.castRingHom (ZMod p)) phiZ) with hAb
  have hAbA : Ab = MvPolynomial.map (Int.castRingHom (ZMod p)) A := by rw [hAb, Gpoly_eq_AltA, hA, map_AltA]
  have hAltb : ∀ σ : Equiv.Perm (Fin d), rename σ Ab = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • Ab := by
    intro σ; rw [hAb, Gpoly_eq_AltA, rename_AltA, zsmul_eq_mul]
  have hantib := antisym Ab hAltb (fun i x => Lfun p (i.val + 1) x)
  have hsub : ∑ a ∈ A.support, (A.coeff a : ZMod p) * ((Cconst d : ZMod p) *
      (Matrix.of fun (r : Fin d) j => Lfun p (r.val + 1) (a j)).det) =
      (Cconst d : ZMod p) * ∑ a ∈ Ab.support, Ab.coeff a * (Matrix.of fun i j => Lfun p (i.val + 1) (a j)).det := by
    rw [mul_sum]
    symm
    refine sum_subset (fun a ha => ?_) (fun a _ ha => ?_) |>.trans (sum_congr rfl fun a _ => ?_)
    · rw [MvPolynomial.mem_support_iff] at ha ⊢
      rw [hAbA, MvPolynomial.coeff_map] at ha
      intro h; apply ha; rw [h, map_zero]
    · rw [MvPolynomial.notMem_support_iff.1 ha, zero_mul, mul_zero]
    · rw [hAbA, MvPolynomial.coeff_map]; simp; ring
  rw [hsub, ← hantib] at hcast
  have hd0 := factorial_ne_zero_zmod (p := p) hdp
  change _ = _ * ∑ a ∈ Ab.support, Ab.coeff a * ∏ i, Lfun p (i.val + 1) (a i)
  apply mul_left_cancel₀ hd0
  rw [hcast]
  ring

end AlonTarsiFourP
