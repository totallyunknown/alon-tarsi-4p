/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.PhaseDefinitions

/-!
# Binary seeds modulo translation (Section 4.4)

* `translate_eq_self`: a nonconstant binary seed has trivial stabiliser under translation, since `p` is prime.
* `exists_binReps`: a set of representatives `𝓑` of the nonconstant binary seeds modulo translation exists.
* `card_reps_mul`: `p` times the number of representatives with `m` ones is `binom(p, m)`.
* `sum_binWeight`: `∑_(a ∈ 𝓑) w(a) = 1` for every set of representatives, with `w(a) = (-1)^|a| |a|`
  (the identity `∑_(k=1)^b (-1)^k k binom(p, k)/p = 1` of Section 4.4).
-/

namespace AlonTarsiFourP

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

instance : NeZero p := ⟨hp.out.ne_zero⟩

lemma card_translate (a : Finset (Fin p)) (c : Fin p) : (translate a c).card = a.card :=
  Finset.card_image_of_injective _ (add_left_injective c)

lemma translate_translate (a : Finset (Fin p)) (c c' : Fin p) :
    translate (translate a c) c' = translate a (c + c') := by
  ext x
  simp only [translate, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by abel⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z + c, ⟨z, hz, rfl⟩, by abel⟩

lemma translate_zero (a : Finset (Fin p)) : translate a 0 = a := by
  ext x; simp [translate]

lemma mem_translate {a : Finset (Fin p)} {c x : Fin p} : x ∈ translate a c ↔ x - c ∈ a := by
  simp only [translate, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - c, h, by abel⟩

lemma isNonconst_translate {a : Finset (Fin p)} (ha : IsNonconst p a) (c : Fin p) :
    IsNonconst p (translate a c) := by
  refine ⟨?_, fun h => ha.2 ?_⟩
  · obtain ⟨x, hx⟩ := ha.1
    exact ⟨x + c, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · have := congr_arg (fun s => translate s (-c)) h
    simp only [translate_translate, add_neg_cancel, translate_zero] at this
    rw [this]
    ext x; simp [mem_translate]

/-- A nonconstant binary seed has trivial stabiliser under translation. -/
lemma translate_eq_self {a : Finset (Fin p)} (ha : IsNonconst p a) {c : Fin p} (h : translate a c = a) : c = 0 := by
  by_contra hc
  apply ha.2
  -- the multiples of `c` exhaust `Fin p`
  have hord : addOrderOf c = p := by
    have hdvd : addOrderOf c ∣ p := by
      have := addOrderOf_dvd_card (G := Fin p) (x := c)
      simpa using this
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | h1
    · exact absurd (by simpa using h1) hc
    · exact h1
  have hinv : ∀ n : ℕ, translate a (n • c) = a := by
    intro n
    induction n with
    | zero => simpa using translate_zero a
    | succ n ih => rw [succ_nsmul, ← translate_translate, ih, h]
  obtain ⟨t, ht⟩ := ha.1
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hmem : x - t ∈ AddSubmonoid.multiples c := by
    have hfin : IsOfFinAddOrder c := isOfFinAddOrder_of_finite c
    rw [hfin.mem_multiples_iff_mem_zmultiples]
    have htop : AddSubgroup.zmultiples c = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples, hord, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [htop]; exact AddSubgroup.mem_top _
  obtain ⟨n, hn⟩ := hmem
  have hn' : n • c = x - t := hn
  have := hinv n
  rw [← this, mem_translate]
  have : x - n • c = t := by rw [hn']; abel
  rw [this]; exact ht

/-- The equivalence relation "translate of" on binary seeds. -/
def transSetoid (p : ℕ) [Fact p.Prime] : Setoid (Finset (Fin p)) where
  r a b := ∃ c, b = translate a c
  iseqv := by
    refine ⟨fun a => ⟨0, (translate_zero a).symm⟩, ?_, ?_⟩
    · rintro a b ⟨c, rfl⟩
      exact ⟨-c, by rw [translate_translate, add_neg_cancel, translate_zero]⟩
    · rintro a b d ⟨c, rfl⟩ ⟨c', rfl⟩
      exact ⟨c + c', translate_translate a c c'⟩

open Classical in
/-- A set of representatives of the nonconstant binary seeds modulo translation exists. -/
theorem exists_binReps : ∃ 𝓑 : Finset (Finset (Fin p)), IsBinReps p 𝓑 := by
  let rep : Finset (Fin p) → Finset (Fin p) := fun a => (Quotient.mk (transSetoid p) a).out
  have hrep : ∀ a, ∃ c, rep a = translate a c := by
    intro a
    exact (transSetoid p).symm (Quotient.mk_out (s := transSetoid p) a)
  refine ⟨(univ.filter (IsNonconst p)).image rep, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hc⟩ := hrep a
    rw [hc]
    exact isNonconst_translate (Finset.mem_filter.mp ha).2 c
  · intro a ha
    obtain ⟨c, hc⟩ := hrep a
    refine ⟨rep a, ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩, c, hc⟩, ?_⟩
    rintro b ⟨hb, c', hbc⟩
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c'', hc''⟩ := hrep a'
    have h1 : a = translate a' (c'' + -c') := by
      have := congr_arg (fun s => translate s (-c')) (hbc.symm.trans hc'')
      simp only [translate_translate, add_neg_cancel, translate_zero] at this
      exact this
    have hq : Quotient.mk (transSetoid p) a' = Quotient.mk (transSetoid p) a := Quotient.sound ⟨_, h1⟩
    show rep a' = rep a
    simp only [rep, hq]

/-- Two representatives with translates in common are equal, and the translation is then unique. -/
lemma reps_translate_inj {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) {b b' : Finset (Fin p)}
    (hb : b ∈ 𝓑) (hb' : b' ∈ 𝓑) {c c' : Fin p} (h : translate b c = translate b' c') : b = b' ∧ c = c' := by
  have hnc := isNonconst_translate (h𝓑.1 b hb) c
  obtain ⟨b0, -, huniq⟩ := h𝓑.2 _ hnc
  have e1 : b = b0 := huniq b ⟨hb, -c, by rw [translate_translate, add_neg_cancel, translate_zero]⟩
  have e2 : b' = b0 := huniq b' ⟨hb', -c', by rw [h, translate_translate, add_neg_cancel, translate_zero]⟩
  have hbb : b = b' := e1.trans e2.symm
  refine ⟨hbb, ?_⟩
  subst hbb
  have : translate b (c + -c') = b := by
    rw [← translate_translate, h, translate_translate, add_neg_cancel, translate_zero]
  have := translate_eq_self (h𝓑.1 b hb) this
  exact (add_neg_eq_zero.mp this)

/-- `p` times the number of representatives with `m` ones is `binom(p, m)`, for `1 ≤ m < p`. -/
theorem card_reps_mul {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < p) :
    (𝓑.filter fun b => b.card = m).card * p = p.choose m := by
  have hcard : ((𝓑.filter fun b => b.card = m) ×ˢ (univ : Finset (Fin p))).card =
      (powersetCard m (univ : Finset (Fin p))).card := by
    refine Finset.card_nbij (fun x => translate x.1 x.2) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [card_translate, hx.1.2]⟩
    · intro x hx x' hx' h
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hx hx'
      obtain ⟨e1, e2⟩ := reps_translate_inj h𝓑 hx.1.1 hx'.1.1 h
      exact Prod.ext e1 e2
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_powersetCard] at ha
      have hnc : IsNonconst p a := by
        refine ⟨Finset.card_pos.mp (by omega), fun h => ?_⟩
        rw [h, Finset.card_univ, Fintype.card_fin] at ha
        omega
      obtain ⟨b, ⟨hb, c, hc⟩, -⟩ := h𝓑.2 a hnc
      refine ⟨(b, -c), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, and_true]
        exact ⟨hb, by rw [hc, card_translate, ha.2]⟩
      · simp only
        rw [hc, translate_translate, add_neg_cancel, translate_zero]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- `∑_(a ∈ 𝓑) w(a) = 1` for every set of representatives of the nonconstant binary seeds modulo translation
(Section 4.4). -/
theorem sum_binWeight {𝓑 : Finset (Finset (Fin p))} (h𝓑 : IsBinReps p 𝓑) (hodd : p ≠ 2) :
    ∑ b ∈ 𝓑, binWeight p b = 1 := by
  have hp1 := hp.out.one_lt
  -- group by the number of ones
  rw [← Finset.sum_fiberwise_of_maps_to (s := 𝓑) (t := Finset.Icc 1 (p - 1)) (g := Finset.card)]
  · have hm : ∀ m ∈ Finset.Icc 1 (p - 1), ∑ b ∈ 𝓑 with b.card = m, binWeight p b =
        (-1) ^ (m - 1 + 1) * (((p - 1).choose (m - 1) : ℕ) : ZMod p) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hsum : ∑ b ∈ 𝓑 with b.card = m, binWeight p b =
          ((𝓑.filter fun b => b.card = m).card : ZMod p) * ((-1) ^ m * (m : ZMod p)) := by
        rw [Finset.sum_congr rfl (g := fun _ => (-1) ^ m * (m : ZMod p))
          (fun b hb => by rw [binWeight, (Finset.mem_filter.mp hb).2]), Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hc := card_reps_mul h𝓑 hm.1 (by omega)
      have key : (𝓑.filter fun b => b.card = m).card * m = (p - 1).choose (m - 1) := by
        have h2 : m * p.choose m = p * (p - 1).choose (m - 1) := by
          have := Nat.add_one_mul_choose_eq (p - 1) (m - 1)
          rw [Nat.sub_add_cancel hp1.le, Nat.sub_add_cancel hm.1] at this
          linarith
        have h3 : (𝓑.filter fun b => b.card = m).card * m * p = (p - 1).choose (m - 1) * p := by
          rw [mul_right_comm, hc]; linarith
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos h3
      rw [Nat.sub_add_cancel hm.1, ← key]
      push_cast
      ring
    rw [Finset.sum_congr rfl hm]
    -- `∑_(m=1)^(p-1) (-1)^m binom(p-1, m-1) = 1`
    have hint : ∑ m ∈ Finset.Icc 1 (p - 1), ((-1 : ℤ) ^ (m - 1 + 1) * ((p - 1).choose (m - 1) : ℤ)) = 1 := by
      have hshift : ∑ m ∈ Finset.Icc 1 (p - 1), ((-1 : ℤ) ^ (m - 1 + 1) * ((p - 1).choose (m - 1) : ℤ)) =
          ∑ k ∈ Finset.range (p - 2 + 1), ((-1 : ℤ) ^ (k + 1) * ((p - 2 + 1).choose k : ℤ)) := by
        rw [Finset.range_eq_Ico]
        refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm; omega
        · intro k _; simp
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          rw [show p - 2 + 1 = p - 1 by omega]
      rw [hshift]
      have := Int.alternating_sum_range_choose_eq_choose (n := p - 2) (m := p - 2)
      simp only [Nat.choose_self, Nat.cast_one, mul_one] at this
      have hodd' : Odd p := hp.out.odd_of_ne_two hodd
      have heven : Odd (p - 2) := by
        obtain ⟨t, ht⟩ := hodd'
        exact ⟨t - 1, by omega⟩
      rw [heven.neg_one_pow] at this
      simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
      rw [this]
      norm_num
    have := congr_arg (Int.cast : ℤ → ZMod p) hint
    push_cast at this
    exact this
  · intro b hb
    have := h𝓑.1 b hb
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.mpr this.1, ?_⟩
    have hlt : b.card < p := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ b, this.2⟩)
      simpa using this
    omega

end AlonTarsiFourP
