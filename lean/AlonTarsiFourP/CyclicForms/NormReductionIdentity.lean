/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormEvaluations

/-!
# The monomials of `Ψ_j` and the norm reduction (3.3)

* `Psi_support`: every monomial `x^b` of `Ψ_j` has `|b| = p`, `∑_k k b_k = pj`, and `∑_k k² b_k > p j²` unless
  `b = p e_j`; `Psi_coeff_single`: the coefficient of `x_j^p` is `1` (for `p` odd).
* `norm_reduction` (**(3.3)**): every integral polynomial is `B_0 + ∑_j Ψ_j B_j^*` with all exponents of `B_0` less
  than `p` (replace `x_j^p` by `x_j^p - Ψ_j` repeatedly; `∑_k k² a_k` increases and is bounded).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

/-- The count of the steps of `g`. -/
noncomputable def countG (g : Fin p → Fin (d + 1)) : Fin (d + 1) →₀ ℕ := ∑ i, Finsupp.single (g i) 1

lemma countG_apply (g : Fin p → Fin (d + 1)) (k : Fin (d + 1)) :
    countG g k = (univ.filter fun i => g i = k).card := by
  classical
  rw [countG, Finsupp.finsetSum_apply, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.single_apply]

lemma mapDomain_snd_monoT (σ : Equiv.Perm (Fin p)) (g : Fin p → Fin (d + 1)) :
    Finsupp.mapDomain Prod.snd (monoT σ g) = countG g := by
  rw [monoT, Finsupp.mapDomain_finset_sum, countG]
  simp [Finsupp.mapDomain_single]

lemma sum_weight_countG {M : Type*} [AddCommMonoid M] (g : Fin p → Fin (d + 1)) (f : Fin (d + 1) → ℕ → M)
    (hf : ∀ k, f k 0 = 0) (hadd : ∀ k a b, f k (a + b) = f k a + f k b) :
    ∑ k, f k (countG g k) = ∑ i, f (g i) 1 := by
  classical
  rw [countG]
  have : ∀ k, f k ((∑ i, Finsupp.single (g i) 1 : Fin (d + 1) →₀ ℕ) k) = ∑ i, f k (Finsupp.single (g i) 1 k) := by
    intro k
    rw [Finsupp.finsetSum_apply]
    induction (univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp [hf]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hadd, ih]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (g i)]
  · simp
  · intro k hk; rw [Finsupp.single_apply, if_neg (Ne.symm hk), hf]

/-- The monomials of `Ψ_j` come from choices of steps along permutations of winding `j`. -/
lemma exists_of_mem_support_Psi (j : ℕ) {b : Fin (d + 1) →₀ ℕ} (hb : b ∈ (Psi p d j).support) :
    ∃ σ : Equiv.Perm (Fin p), ∃ g : Fin p → Fin (d + 1), (∀ i, i = σ i + stp (g i)) ∧
      j = ∑ i, wrapN (σ i) (g i) ∧ b = countG g := by
  classical
  rw [MvPolynomial.mem_support_iff, Psi, coeff_rename_eq_sum] at hb
  obtain ⟨N, hN, hNb⟩ := exists_ne_zero_of_sum_ne_zero hb
  rw [mem_filter] at hN
  rw [coeff_det_Zt] at hNb
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hNb
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero hσ
  rw [ne_eq, ite_eq_right_iff, not_forall] at hg
  obtain ⟨⟨hc, hk, hNm⟩, -⟩ := hg
  exact ⟨σ, g, hc, hk, by rw [← hN.2, hNm, mapDomain_snd_monoT]⟩

/-- **The monomials of `Ψ_j`.** -/
theorem Psi_support (hd : d < p) (j : Fin (d + 1)) {b : Fin (d + 1) →₀ ℕ} (hb : b ∈ (Psi p d j).support) :
    ∑ k, b k = p ∧ ∑ k : Fin (d + 1), k.val * b k = p * j ∧
      (b ≠ Finsupp.single j p → p * j.val ^ 2 < ∑ k : Fin (d + 1), k.val ^ 2 * b k) := by
  classical
  obtain ⟨σ, g, hc, hj, rfl⟩ := exists_of_mem_support_Psi j hb
  have h1 : ∑ k, countG g k = p := by
    rw [sum_weight_countG g (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)]; simp
  have h2 : ∑ k : Fin (d + 1), k.val * countG g k = ∑ i, (g i).val := by
    rw [sum_weight_countG g (fun k n => k.val * n) (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]; simp
  have h3 : ∑ k : Fin (d + 1), k.val ^ 2 * countG g k = ∑ i, (g i).val ^ 2 := by
    rw [sum_weight_countG g (fun k n => k.val ^ 2 * n) (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]; simp
  have hw := winding_sum (n := p) (w := d) hd hc
  refine ⟨h1, by rw [h2, ← hw, ← hj], fun hne => ?_⟩
  rw [h3]
  -- `∑ (g_i - j)^2 > 0`
  have hex : ∃ i, (g i : ℕ) ≠ j := by
    by_contra h
    push Not at h
    apply hne
    ext k
    rw [countG_apply, Finsupp.single_apply]
    by_cases hk : j = k
    · rw [if_pos hk, filter_true_of_mem (fun i _ => Fin.ext ((h i).trans (congrArg Fin.val hk))), card_univ,
        Fintype.card_fin]
    · rw [if_neg hk, filter_false_of_mem (fun i _ h' => hk (Fin.ext ((h i).symm.trans (congrArg Fin.val h')))),
        card_empty]
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum : (0 : ℤ) < ∑ i, (((g i : ℕ) : ℤ) - (j : ℕ)) ^ 2 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => (((g i : ℕ) : ℤ) - (j : ℕ)) ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ i₀))
    have : ((g i₀ : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      intro h; apply hi₀; exact_mod_cast sub_eq_zero.1 h
    positivity
  have hexp : ∑ i, (((g i : ℕ) : ℤ) - (j : ℕ)) ^ 2 =
      (∑ i, ((g i : ℕ) : ℤ) ^ 2) - 2 * (j : ℕ) * (∑ i, ((g i : ℕ) : ℤ)) + p * ((j : ℕ) : ℤ) ^ 2 := by
    have e : ∀ i, (((g i : ℕ) : ℤ) - (j : ℕ)) ^ 2 =
        ((g i : ℕ) : ℤ) ^ 2 - 2 * (j : ℕ) * ((g i : ℕ) : ℤ) + ((j : ℕ) : ℤ) ^ 2 := fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hg : (∑ i, ((g i : ℕ) : ℤ)) = p * (j : ℕ) := by
    have : ∑ i, (g i).val = p * j.val := by rw [← hw, ← hj]
    exact_mod_cast this
  rw [hexp, hg] at hsum
  have : (p : ℤ) * ((j : ℕ) : ℤ) ^ 2 < ∑ i, ((g i : ℕ) : ℤ) ^ 2 := by nlinarith
  exact_mod_cast this

lemma exists_of_mem_support_detZt {n w : ℕ} [NeZero n] {k : ℕ} {N : Fin n × Fin (w + 1) →₀ ℕ}
    (hN : N ∈ (((Zt n w).det).coeff k).support) :
    ∃ σ : Equiv.Perm (Fin n), ∃ g : Fin n → Fin (w + 1), (∀ i, i = σ i + stp (g i)) ∧
      k = ∑ i, wrapN (σ i) (g i) ∧ N = monoT σ g := by
  classical
  rw [MvPolynomial.mem_support_iff, coeff_det_Zt] at hN
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hN
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero hσ
  rw [ne_eq, ite_eq_right_iff, not_forall] at hg
  obtain ⟨⟨hc, hk, hNm⟩, -⟩ := hg
  exact ⟨σ, g, hc, hk, hNm⟩

lemma countG_const (j : Fin (d + 1)) : countG (p := p) (fun _ => j) = Finsupp.single j p := by
  rw [countG, sum_const, card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The coefficient of `x_j^p` in `Ψ_j` is `1`.** -/
theorem Psi_coeff_single (hp2 : p ≠ 2) (hd : d < p) (j : Fin (d + 1)) :
    (Psi p d j).coeff (Finsupp.single j p) = 1 := by
  classical
  set N₀ : Fin p × Fin (d + 1) →₀ ℕ := unpsiT (Finsupp.single j 1) with hN₀
  have hN₀1 : (((Zt p d).det).coeff j).coeff N₀ = 1 := by
    rw [hN₀, coeff_det_Zt_single hd (hp.out.odd_of_ne_two hp2), if_pos rfl]
  have hN₀m : Finsupp.mapDomain Prod.snd N₀ = Finsupp.single j p := by
    rw [hN₀, unpsiT_single_eq_monoT, mapDomain_snd_monoT, countG_const]
  have huniq : ∀ N ∈ (((Zt p d).det).coeff j).support, Finsupp.mapDomain Prod.snd N = Finsupp.single j p →
      N = N₀ := by
    intro N hN hm
    obtain ⟨σ, g, hc, -, rfl⟩ := exists_of_mem_support_detZt hN
    rw [mapDomain_snd_monoT] at hm
    have hg : ∀ i, g i = j := by
      intro i
      by_contra hi
      have h1 := congrArg (fun f => f j) hm
      simp only [Finsupp.single_eq_same] at h1
      rw [countG_apply] at h1
      have : (univ.filter fun i => g i = j).card < p := by
        calc (univ.filter fun i => g i = j).card < (univ : Finset (Fin p)).card :=
              card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, hi⟩)
          _ = p := by rw [card_univ, Fintype.card_fin]
      omega
    rw [hN₀]
    ext ⟨r, j'⟩
    rw [monoT_apply, unpsiT_apply, Finsupp.single_apply, hg]
  rw [Psi, coeff_rename_eq_sum, sum_eq_single N₀]
  · exact hN₀1
  · intro N hN hne
    rw [mem_filter] at hN
    exact absurd (huniq N hN.1 hN.2) hne
  · intro h
    exfalso; apply h
    rw [mem_filter, MvPolynomial.mem_support_iff, hN₀1]
    exact ⟨one_ne_zero, hN₀m⟩

section Reduction

/-- All exponents less than `p`. -/
def IsRedP (F : MvPolynomial (Fin (d + 1)) ℤ) : Prop := ∀ a ∈ F.support, ∀ k, a k < p

/-- `F = B_0 + ∑_j Ψ_j B_j^*` with `B_0` reduced. -/
def DecP (p d : ℕ) [Fact p.Prime] (F : MvPolynomial (Fin (d + 1)) ℤ) : Prop :=
  ∃ B0 : MvPolynomial (Fin (d + 1)) ℤ, ∃ Bst : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ,
    F = B0 + ∑ j : Fin (d + 1), Psi p d j * Bst j ∧ IsRedP (p := p) B0

lemma decP_zero : DecP p d 0 := ⟨0, 0, by simp, fun a ha => by simp at ha⟩

lemma decP_add {F G : MvPolynomial (Fin (d + 1)) ℤ} (hF : DecP p d F) (hG : DecP p d G) : DecP p d (F + G) := by
  classical
  obtain ⟨B, Bs, rfl, hB⟩ := hF
  obtain ⟨B', Bs', rfl, hB'⟩ := hG
  refine ⟨B + B', Bs + Bs', ?_, fun a ha => ?_⟩
  · simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
  · rcases mem_union.1 (support_add ha) with h | h
    · exact hB a h
    · exact hB' a h

lemma decP_C_mul (c : ℤ) {F : MvPolynomial (Fin (d + 1)) ℤ} (hF : DecP p d F) : DecP p d (C c * F) := by
  classical
  obtain ⟨B, Bs, rfl, hB⟩ := hF
  refine ⟨C c * B, fun j => C c * Bs j, ?_, fun a ha => hB a ?_⟩
  · rw [mul_add, mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_; ring
  · rw [MvPolynomial.mem_support_iff] at ha ⊢
    rw [coeff_C_mul] at ha
    exact right_ne_zero_of_mul ha

lemma decP_sum {ι : Type*} (t : Finset ι) {F : ι → MvPolynomial (Fin (d + 1)) ℤ} (hF : ∀ i ∈ t, DecP p d (F i)) :
    DecP p d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact decP_zero
  | insert a t ha ih =>
    rw [sum_insert ha]
    exact decP_add (hF a (mem_insert_self a t)) (ih fun i hi => hF i (mem_insert_of_mem hi))

lemma decP_Psi_mul (j : Fin (d + 1)) (G : MvPolynomial (Fin (d + 1)) ℤ) : DecP p d (Psi p d j * G) := by
  classical
  refine ⟨0, Pi.single j G, ?_, fun a ha => by simp at ha⟩
  rw [zero_add, Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k hk; rw [Pi.single_eq_of_ne hk, mul_zero]

/-- `∑_k k² a_k`. -/
def sqW (a : Fin (d + 1) →₀ ℕ) : ℕ := ∑ k : Fin (d + 1), k.val ^ 2 * a k

/-- `|a|`. -/
def degW (a : Fin (d + 1) →₀ ℕ) : ℕ := ∑ k : Fin (d + 1), a k

lemma sqW_add (a b : Fin (d + 1) →₀ ℕ) : sqW (a + b) = sqW a + sqW b := by
  simp [sqW, mul_add, sum_add_distrib]

lemma degW_add (a b : Fin (d + 1) →₀ ℕ) : degW (a + b) = degW a + degW b := by
  simp [degW, sum_add_distrib]

lemma sqW_le (a : Fin (d + 1) →₀ ℕ) : sqW a ≤ d ^ 2 * degW a := by
  rw [sqW, degW, mul_sum]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_succ_iff.1 k.isLt) 2)

lemma sqW_single (j : Fin (d + 1)) (n : ℕ) : sqW (Finsupp.single j n) = j.val ^ 2 * n := by
  classical
  rw [sqW, Fintype.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro k hk; rw [Finsupp.single_eq_of_ne hk, mul_zero]

lemma degW_single (j : Fin (d + 1)) (n : ℕ) : degW (Finsupp.single j n) = n := by
  classical
  rw [degW, Fintype.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro k hk; rw [Finsupp.single_eq_of_ne hk]

/-- **The norm reduction for monomials.** -/
theorem decP_monomial (hp2 : p ≠ 2) (hd : d < p) (a : Fin (d + 1) →₀ ℕ) : DecP p d (monomial a 1) := by
  classical
  induction h : d ^ 2 * degW a - sqW a using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    by_cases hred : ∀ k, a k < p
    · refine ⟨monomial a 1, 0, by simp, fun b hb k => ?_⟩
      rw [support_monomial, if_neg one_ne_zero, mem_singleton] at hb
      rw [hb]; exact hred k
    push Not at hred
    obtain ⟨j, hj⟩ := hred
    obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + Finsupp.single j p :=
      ⟨a - Finsupp.single j p, by
        ext k; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega⟩
    set R := ∑ b ∈ (Psi p d j).support.erase (Finsupp.single j p), monomial b ((Psi p d j).coeff b) with hR
    have hPsi : Psi p d j = X j ^ p + R := by
      conv_lhs => rw [(Psi p d j).as_sum]
      rw [← add_sum_erase _ _ (MvPolynomial.mem_support_iff.2 (by rw [Psi_coeff_single hp2 hd]; exact one_ne_zero)),
        Psi_coeff_single hp2 hd, X_pow_eq_monomial]
    have e1 : monomial (a₀ + Finsupp.single j p) (1 : ℤ) = X j ^ p * monomial a₀ 1 := by
      rw [X_pow_eq_monomial, monomial_mul, add_comm (Finsupp.single j p) a₀, one_mul]
    have e2 : R * monomial a₀ 1 = ∑ b ∈ (Psi p d j).support.erase (Finsupp.single j p),
        C ((Psi p d j).coeff b) * monomial (a₀ + b) 1 := by
      rw [hR, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [monomial_mul, C_mul_monomial, add_comm b a₀]
    have hmono : monomial (a₀ + Finsupp.single j p) (1 : ℤ) =
        Psi p d j * monomial a₀ 1 + C (-1) * ∑ b ∈ (Psi p d j).support.erase (Finsupp.single j p),
          C ((Psi p d j).coeff b) * monomial (a₀ + b) 1 := by
      rw [e1, show (X j : MvPolynomial (Fin (d + 1)) ℤ) ^ p = Psi p d j - R by rw [hPsi]; ring, sub_mul, e2]
      simp only [map_neg, map_one]; ring
    rw [hmono]
    refine decP_add (decP_Psi_mul j _) (decP_C_mul _ (decP_sum _ fun b hb => decP_C_mul _ ?_))
    obtain ⟨hbne, hbmem⟩ := mem_erase.1 hb
    obtain ⟨hdeg, -, hsq⟩ := Psi_support hd j hbmem
    have hsq' := hsq hbne
    have hdeg' : degW b = p := hdeg
    refine ih _ ?_ (a₀ + b) rfl
    rw [← h]
    have e3 : degW (a₀ + b) = degW (a₀ + Finsupp.single j p) := by
      rw [degW_add, degW_add, hdeg', degW_single]
    have e4 : sqW (a₀ + Finsupp.single j p) < sqW (a₀ + b) := by
      rw [sqW_add, sqW_add, sqW_single, mul_comm]
      exact Nat.add_lt_add_left hsq' _
    have e5 := sqW_le (a₀ + b)
    rw [e3] at e5 ⊢
    omega

/-- **The norm reduction (3.3)**: `F = B_0 + ∑_j Ψ_j B_j^*` with all exponents of `B_0` less than `p`. -/
theorem norm_reduction (hp2 : p ≠ 2) (hd : d < p) (F : MvPolynomial (Fin (d + 1)) ℤ) : DecP p d F := by
  rw [F.as_sum]
  refine decP_sum _ fun a _ => ?_
  rw [show monomial a (F.coeff a) = C (F.coeff a) * monomial a 1 by rw [C_mul_monomial, mul_one]]
  exact decP_C_mul _ (decP_monomial hp2 hd a)

end Reduction

end AlonTarsiFourP
