/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.BinaryArrays

/-!
# `p`-th powers of the components of `det M` do not contribute

Let `F` be a set of positions meeting every permutation, and let the summation constraint on the arrays ignore the
positions in `F`. A monomial whose part at some `e ∈ F` is `x_(e,s)^p` cancels in the signed sum over the arrays:
toggling another variable of the seed at `e` is a sign-reversing involution (`sum_toggle`). Every component of `det M`
is a sum over permutations `π` of polynomials of degree one in each seed of `π`, so the monomials of
`projP (σZ_t^p · W)` have this form (`mono_of_pow`), and hence `∑_A (-1)^|A| eval_A(projP (Q(σZ))) = 0` for `Q` in
the ideal of the `p`-th powers (`sum_truncIdeal`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial Matrix

variable {d' p : ℕ} [hp : Fact p.Prime]

local notation "MPos" => Fin (d' + 1) × Fin (d' + 1)

/-! ### The sign-reversing involution -/

lemma sign_update (A : MPos → Finset (Fin p)) (e : MPos) (a : Finset (Fin p)) :
    (-1 : ZMod p) ^ (∑ x, (Function.update A e a x).card) * (-1) ^ (A e).card =
      (-1) ^ (∑ x, (A x).card) * (-1) ^ a.card := by
  classical
  rw [← pow_add, ← pow_add]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have : ∑ x ∈ univ.erase e, (Function.update A e a x).card = ∑ x ∈ univ.erase e, (A x).card :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]; ring

lemma card_symmDiff_single (a : Finset (Fin p)) (t : Fin p) :
    (-1 : ZMod p) ^ (symmDiff a {t}).card = -(-1) ^ a.card := by
  classical
  by_cases ht : t ∈ a
  · have h1 : symmDiff a {t} = a.erase t := by
      ext x; simp [Finset.mem_symmDiff]; by_cases hx : x = t <;> simp_all
    have h2 : a.card = (a.erase t).card + 1 := (Finset.card_erase_add_one ht).symm
    rw [h1, h2, pow_succ]; ring
  · have h1 : symmDiff a {t} = insert t a := by
      ext x; simp [Finset.mem_symmDiff]; by_cases hx : x = t <;> simp_all
    rw [h1, Finset.card_insert_of_notMem ht, pow_succ]; ring

theorem sum_toggle (F : MPos → Prop) (C : (MPos → Finset (Fin p)) → Prop) [DecidablePred C]
    (hC : ∀ A A', (∀ e, ¬ F e → A e = A' e) → (C A ↔ C A')) (μ : MPos × Fin p →₀ ℕ) (c : ZMod p)
    {e : MPos} (he : F e) {t : Fin p} (ht : μ (e, t) = 0) :
    ∑ A ∈ univ.filter C, (-1 : ZMod p) ^ (∑ x, (A x).card) * eval (seedPtB A) (monomial μ c) = 0 := by
  classical
  set g : (MPos → Finset (Fin p)) → (MPos → Finset (Fin p)) := fun A => Function.update A e (symmDiff (A e) {t})
  have hgg : ∀ A, g (g A) = A := by
    intro A
    funext x
    by_cases hx : x = e
    · subst hx; simp [g, symmDiff_symmDiff_cancel_right]
    · simp [g, Function.update_of_ne hx]
  have hC' : ∀ A, C (g A) ↔ C A := by
    intro A
    refine hC _ _ fun x hx => ?_
    have hxe : x ≠ e := fun h => hx (h ▸ he)
    simp [g, Function.update_of_ne hxe]
  have heval : ∀ A, eval (seedPtB (g A)) (monomial μ c) = eval (seedPtB A) (monomial μ c) := by
    intro A
    rw [eval_seedPtB_monomial, eval_seedPtB_monomial]
    congr 1
    apply propext
    refine forall_congr' fun v => imp_congr_right fun hv => ?_
    by_cases hx : v.1 = e
    · have hvt : v.2 ≠ t := fun h => hv (by rw [show v = (e, t) from Prod.ext hx h]; exact ht)
      simp only [g, hx, Function.update_self, Finset.mem_symmDiff, Finset.mem_singleton, hvt, and_true,
        not_false_eq_true, or_false]
      simp
    · simp [g, Function.update_of_ne hx]
  have hsign : ∀ A, (-1 : ZMod p) ^ (∑ x, (g A x).card) = -(-1) ^ (∑ x, (A x).card) := by
    intro A
    have h1 := sign_update A e (symmDiff (A e) {t})
    rw [card_symmDiff_single] at h1
    have h2 : (-1 : ZMod p) ^ (A e).card * (-1) ^ (A e).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ZMod p) ^ (∑ x, (g A x).card)
        = (-1 : ZMod p) ^ (∑ x, (g A x).card) * ((-1) ^ (A e).card * (-1) ^ (A e).card) := by rw [h2, mul_one]
      _ = -(-1) ^ (∑ x, (A x).card) := by
          rw [← mul_assoc, show (∑ x, (g A x).card) = ∑ x, (Function.update A e (symmDiff (A e) {t}) x).card
            from rfl, h1]
          have h3 : (-1 : ZMod p) ^ (A e).card * (-1) ^ (A e).card = 1 := h2
          linear_combination (-(-1 : ZMod p) ^ (∑ x, (A x).card)) * h3
  refine Finset.sum_involution (fun A _ => g A) (fun A _ => ?_) (fun A _ hA => ?_) (fun A hA => ?_)
    (fun A _ => hgg A)
  · rw [hsign, heval]; ring
  · intro h
    have : t ∈ symmDiff (A e) {t} ↔ t ∈ A e := by
      have := congrFun h e
      simp only [g, Function.update_self] at this
      rw [this]
    simp [Finset.mem_symmDiff] at this
  · rw [Finset.mem_filter] at hA ⊢
    exact ⟨Finset.mem_univ _, (hC' A).mpr hA.2⟩

/-! ### Monomials with a `p`-th power at a free position -/

theorem sum_of_mono (F : MPos → Prop) (C : (MPos → Finset (Fin p)) → Prop) [DecidablePred C]
    (hC : ∀ A A', (∀ e, ¬ F e → A e = A' e) → (C A ↔ C A')) (P : SeedQ d' p)
    (hP : ∀ μ ∈ P.support, ∃ e, F e ∧ ∃ s, ∀ s', μ (e, s') = if s' = s then p else 0) :
    ∑ A ∈ univ.filter C, (-1 : ZMod p) ^ (∑ x, (A x).card) * eval (seedPtB A) P = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  obtain ⟨e, he, s, hs⟩ := hP μ hμ
  obtain ⟨t, hts⟩ : ∃ t : Fin p, t ≠ s := by
    have h2 := hp.out.two_le
    by_cases h0 : (s : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  exact sum_toggle F C hC μ _ he (by rw [hs t, if_neg hts])

/-- The weight recording the position of a variable. -/
def wpos (v : MPos × Fin p) : MPos → ℕ := Pi.single v.1 1

lemma weight_wpos (m : MPos × Fin p →₀ ℕ) (e : MPos) : Finsupp.weight wpos m e = posDeg m e := by
  classical
  rw [Finsupp.weight_apply, posDeg, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [wpos, Pi.smul_apply, smul_eq_mul]
  by_cases h : v.1 = e
  · subst h; simp
  · simp [Pi.single_apply, Ne.symm h, h]

/-- All entries of a circulant are homogeneous of multidegree `n` in the positions. -/
def EntP (n : MPos → ℕ) (M : CircA p (SeedQ d' p)) : Prop := ∀ r c, IsWeightedHomogeneous wpos (M.1 r c) n

lemma EntP_mul {a b : MPos → ℕ} {M N : CircA p (SeedQ d' p)} (hM : EntP a M) (hN : EntP b N) :
    EntP (a + b) (M * N) := by
  intro r c
  rw [Subring.coe_mul, Matrix.mul_apply]
  exact IsWeightedHomogeneous.sum (univ : Finset (Fin p)) _ (a + b) fun s _ => (hM r s).mul (hN s c)

lemma EntP_prod {ι : Type*} (s : Finset ι) (M : ι → CircA p (SeedQ d' p)) (n : ι → MPos → ℕ)
    (h : ∀ i ∈ s, EntP (n i) (M i)) : EntP (∑ i ∈ s, n i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r c
    simp only [Finset.prod_empty, Finset.sum_empty, OneMemClass.coe_one, Matrix.one_apply]
    split_ifs
    · exact isWeightedHomogeneous_one (ZMod p) wpos
    · exact isWeightedHomogeneous_zero (ZMod p) wpos 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact EntP_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EntP_Zq (r j : Fin (d' + 1)) : EntP (Pi.single (r, j) 1) (Zq d' p r j) := by
  intro a c
  simp only [Zq, circOf_apply]
  exact isWeightedHomogeneous_X (ZMod p) wpos ((r, j), c - a)

/-- The term of `σZ_t` of a permutation. -/
noncomputable def gperm (σ : Equiv.Perm (Fin (d' + 1))) (t : Fin p) : SeedQ d' p :=
  (∏ i, Zq d' p (σ i) i).1 0 t

lemma sigmaZ_eq (t : Fin p) :
    sigmaZ d' p t = ∑ σ : Equiv.Perm (Fin (d' + 1)), ((Equiv.Perm.sign σ : ℤ) : SeedQ d' p) * gperm σ t := by
  rw [sigmaZ, Matrix.det_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [gperm, Units.smul_def, zsmul_eq_mul, Subring.coe_mul]
  rw [show (((Equiv.Perm.sign σ : ℤ) : CircA p (SeedQ d' p)) : Matrix (Fin p) (Fin p) (SeedQ d' p)) =
      Matrix.diagonal (fun _ => ((Equiv.Perm.sign σ : ℤ) : SeedQ d' p)) from by
    rw [Matrix.diagonal_intCast]; exact map_intCast (circSub p (SeedQ d' p)).subtype _]
  rw [Matrix.diagonal_mul]

lemma gperm_homog (σ : Equiv.Perm (Fin (d' + 1))) (t : Fin p) :
    IsWeightedHomogeneous wpos (gperm σ t) (∑ i, Pi.single (σ i, i) 1) :=
  EntP_prod univ (fun i => Zq d' p (σ i) i) (fun i => Pi.single (σ i, i) 1) (fun i _ => EntP_Zq _ _) 0 t

lemma nperm_apply (σ : Equiv.Perm (Fin (d' + 1))) (i : Fin (d' + 1)) :
    (∑ j, (Pi.single (σ j, j) 1 : MPos → ℕ)) (σ i, i) = 1 := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg]
    intro h
    exact hj (Prod.mk.inj h).2.symm
  · simp

lemma posDeg_one {m : MPos × Fin p →₀ ℕ} {e : MPos} (h : posDeg m e = 1) :
    ∃ s, m (e, s) = 1 ∧ ∀ s', s' ≠ s → m (e, s') = 0 := by
  classical
  rw [posDeg_eq] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun s => m (e, s)) (by omega)
  refine ⟨s, ?_, fun s' hs' => ?_⟩
  · have := Finset.single_le_sum (f := fun s => m (e, s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  · have h2 := Finset.sum_le_sum_of_subset (f := fun s => m (e, s)) (Finset.subset_univ {s, s'})
    rw [Finset.sum_pair (Ne.symm hs')] at h2
    omega

theorem mono_of_pow (σ : Equiv.Perm (Fin (d' + 1))) (t : Fin p) (W : SeedQ d' p) :
    ∀ μ ∈ (projP (fun _ => True) (gperm σ t ^ p * W)).support, ∀ i,
      ∃ s, ∀ s', μ ((σ i, i), s') = if s' = s then p else 0 := by
  classical
  intro μ hμ i
  rw [mem_support_iff, coeff_projP] at hμ
  split_ifs at hμ with hdeg
  swap; · exact absurd rfl hμ
  have hμ' : μ ∈ (gperm σ t ^ p * W).support := mem_support_iff.mpr hμ
  obtain ⟨ν, hν, ν', hν', rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ')
  rw [← expand_zmod] at hν
  have hexp : ∃ m ∈ (gperm σ t).support, ν = p • m := by
    by_contra hne
    push Not at hne
    apply mem_support_iff.mp hν
    conv_lhs => rw [(gperm σ t).as_sum]
    rw [map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [expand_monomial, coeff_monomial, if_neg (hne m hm).symm]
  obtain ⟨m, hm, rfl⟩ := hexp
  have hm1 : posDeg m (σ i, i) = 1 := by
    have := gperm_homog σ t (mem_support_iff.mp hm)
    rw [← weight_wpos, this, nperm_apply]
  obtain ⟨s, hs1, hs0⟩ := posDeg_one hm1
  have hν0 : posDeg ν' (σ i, i) = 0 := by
    have h1 := hdeg (σ i, i) trivial
    rw [posDeg_eq] at h1 hm1
    rw [posDeg_eq]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm1, mul_one] at h1
    omega
  rw [posDeg_eq, Finset.sum_eq_zero_iff] at hν0
  refine ⟨s, fun s' => ?_⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, hν0 s' (Finset.mem_univ _), add_zero]
  by_cases h : s' = s
  · rw [h, hs1, if_pos rfl, mul_one]
  · rw [hs0 s' h, if_neg h, mul_zero]

/-- **The `p`-th powers do not contribute.** -/
theorem sum_truncIdeal (F : MPos → Prop) (C : (MPos → Finset (Fin p)) → Prop) [DecidablePred C]
    (hC : ∀ A A', (∀ e, ¬ F e → A e = A' e) → (C A ↔ C A'))
    (hF : ∀ σ : Equiv.Perm (Fin (d' + 1)), ∃ i, F (σ i, i))
    {Q : MvPolynomial (Fin p) (ZMod p)} (hQ : Q ∈ truncIdeal (Fin p) (ZMod p) p) :
    ∑ A ∈ univ.filter C, (-1 : ZMod p) ^ (∑ x, (A x).card) *
      eval (seedPtB A) (projP (fun _ => True) (psiOf (d' := d') Q)) = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hQ
  have hpsi : psiOf (d' := d') (∑ t, c t * X t ^ p) = ∑ t, ∑ σ : Equiv.Perm (Fin (d' + 1)),
      gperm σ t ^ p * (((Equiv.Perm.sign σ : ℤ) : SeedQ d' p) ^ p * psiOf (c t)) := by
    rw [psiOf, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, aeval_X, ← psiOf, sigmaZ_eq, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_pow]; ring
  rw [hpsi, projP_sum]
  simp only [projP_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  refine sum_of_mono F C hC _ fun μ hμ => ?_
  obtain ⟨i, hi⟩ := hF σ
  exact ⟨(σ i, i), hi, mono_of_pow σ t _ μ hμ i⟩

end AlonTarsiFourP
