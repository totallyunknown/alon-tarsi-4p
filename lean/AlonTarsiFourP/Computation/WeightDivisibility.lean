/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.CofactorB

/-!
# `p` divides `a_n(M)` unless `M = pP`

For an `n × n` matrix `M` with all row and column sums `p` that is not `p` times a permutation matrix, `p ∣ a_n(M)`
(`p_dvd_aCoeff_rc`), by induction on `n` with Lemma 7.1: an entry `p` is removed with its row and column (Lemma 7.1 (b)),
and if all entries are less than `p`, Lemma 7.1 (a) applies.
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime]

lemma entry_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ a, ∑ b, M a b = p) (a b : Fin n) : M a b ≤ p := by
  rw [← hrow a]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem p_dvd_aCoeff_of_mid (hpo : Odd p) : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ), (∀ a, ∑ b, M a b = p) →
    (∀ b, ∑ a, M a b = p) → (∃ a b, 0 < M a b ∧ M a b < p) → (p : ℤ) ∣ aCoeff p M := by
  intro n
  induction n with
  | zero => intro M _ _ ⟨a, _⟩; exact Fin.elim0 a
  | succ n ih =>
    intro M hrow hcol hmid
    by_cases hall : ∀ a b, M a b < p
    · exact (lemma71a M hrow hcol hall 0 0).1
    · push Not at hall
      obtain ⟨i, j, hij⟩ := hall
      have hijp : M i j = p := le_antisymm (entry_le hrow i j) hij
      rw [lemma71b hpo M hrow hcol i j hijp]
      refine Dvd.dvd.mul_left (ih _ (fun a => ?_) (fun b => ?_) ?_) _
      · -- row sums of the minor
        have hcol0 : M (i.succAbove a) j = 0 := others_zero (f := fun a => M a j) (hcol j) hijp _
          (Fin.succAbove_ne i a)
        have := Fin.sum_univ_succAbove (fun b => M (i.succAbove a) b) j
        rw [hrow, hcol0, zero_add] at this
        exact this.symm
      · have hrow0 : M i (j.succAbove b) = 0 := others_zero (hrow i) hijp _ (Fin.succAbove_ne j b)
        have := Fin.sum_univ_succAbove (fun a => M a (j.succAbove b)) i
        rw [hcol, hrow0, zero_add] at this
        exact this.symm
      · obtain ⟨a, b, h1, h2⟩ := hmid
        have ha : a ≠ i := by
          intro h; subst h
          by_cases hb : b = j
          · subst hb; omega
          · rw [others_zero (hrow a) hijp b hb] at h1; omega
        have hb : b ≠ j := by
          intro h; subst h
          rw [others_zero (f := fun a => M a b) (hcol b) hijp a ha] at h1; omega
        obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
        exact ⟨a', b', h1, h2⟩

lemma mid_of_not_permScale {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ a, ∑ b, M a b = p)
    (hcol : ∀ b, ∑ a, M a b = p) (h : ¬ IsPermScale p M) : ∃ a b, 0 < M a b ∧ M a b < p := by
  classical
  by_contra hne
  push Not at hne
  apply h
  have hval : ∀ a b, M a b = 0 ∨ M a b = p := by
    intro a b
    by_cases h0 : M a b = 0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm (entry_le hrow a b) (hne a b (Nat.pos_of_ne_zero h0)))
  have hex : ∀ a, ∃ b, M a b = p := by
    intro a
    by_contra hb
    push Not at hb
    have : ∑ b, M a b = 0 := Finset.sum_eq_zero fun b _ => (hval a b).resolve_right (hb b)
    rw [hrow a] at this; exact hp.out.ne_zero this
  choose σf hσf using hex
  have hinj : Function.Injective σf := by
    intro a a' h
    by_contra hne'
    have := others_zero (f := fun x => M x (σf a)) (hcol (σf a)) (hσf a) a' (Ne.symm hne')
    rw [h, hσf a'] at this
    exact hp.out.ne_zero this
  have hbij : Function.Bijective σf := (Fintype.bijective_iff_injective_and_card σf).mpr ⟨hinj, rfl⟩
  refine ⟨Equiv.ofBijective σf hbij, fun a b => ?_⟩
  simp only [Equiv.ofBijective_apply]
  split_ifs with hab
  · rw [← hab, hσf]
  · exact others_zero (hrow a) (hσf a) b (Ne.symm hab)

/-- **`p ∣ a_n(M)` unless `M = pP`.** -/
theorem p_dvd_aCoeff_rc (hpo : Odd p) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (hrow : ∀ a, ∑ b, M a b = p)
    (hcol : ∀ b, ∑ a, M a b = p) (h : ¬ IsPermScale p M) : (p : ℤ) ∣ aCoeff p M :=
  p_dvd_aCoeff_of_mid hpo n M hrow hcol (mid_of_not_permScale hrow hcol h)

end AlonTarsiFourP
