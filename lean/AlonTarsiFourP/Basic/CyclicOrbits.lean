/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Sums over orbits of a permutation of prime order

If `ρ^p = 1` for a prime `p` and `f` is `ρ`-invariant, then `∑_x f(x) ≡ ∑_(ρ x = x) f(x)` modulo `p`
(`sum_invariant_modp`): the other orbits have exactly `p` elements.
-/

namespace AlonTarsiFourP

open Finset Equiv

variable {X R : Type*} [Fintype X] [DecidableEq X] [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- The orbit `{ρ^j x : j < p}`. -/
def orbitP (p : ℕ) (ρ : Perm X) (x : X) : Finset X := (range p).image fun j => (ρ ^ j) x

lemma pow_apply_eq_iterate (ρ : Perm X) (n : ℕ) (x : X) : (ρ ^ n) x = (⇑ρ)^[n] x := by
  rw [Perm.coe_pow]

lemma orbitP_card (ρ : Perm X) (hρ : ∀ x, (ρ ^ p) x = x) {x : X} (hx : ρ x ≠ x) : (orbitP p ρ x).card = p := by
  rw [orbitP, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ i j : ℕ, i < j → j < p → (ρ ^ i) x = (ρ ^ j) x → False := by
    intro i j hlt hj hij
    have h1 : (ρ ^ (j - i)) x = x := by
      have : (ρ ^ j) x = (ρ ^ i) ((ρ ^ (j - i)) x) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [this] at hij
      exact ((ρ ^ i).injective hij).symm
    have hper1 : Function.IsPeriodicPt ρ (j - i) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact h1
    have hperp : Function.IsPeriodicPt ρ p x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact hρ x
    have hg := hper1.gcd hperp
    have hcop : (j - i).gcd p = 1 := by
      rw [Nat.gcd_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr
        (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    rw [hcop] at hg
    exact hx hg
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hj hij
  · exact key j i h hi hij.symm

lemma mem_orbitP_self (ρ : Perm X) (x : X) : x ∈ orbitP p ρ x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.out.pos, by simp⟩

lemma f_pow_eq (ρ : Perm X) (f : X → R) (hf : ∀ x, f (ρ x) = f x) (n : ℕ) (x : X) : f ((ρ ^ n) x) = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

lemma sum_nonfixed (ρ : Perm X) (hρ : ∀ x, (ρ ^ p) x = x) (f : X → R) (hf : ∀ x, f (ρ x) = f x) :
    ∀ S : Finset X, (∀ x ∈ S, ρ x ≠ x) → (∀ x ∈ S, ρ x ∈ S) → ∃ c : R, ∑ x ∈ S, f x = (p : R) * c := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hinv
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    set O := orbitP p ρ x
    have hpowS : ∀ n : ℕ, (ρ ^ n) x ∈ S := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ihn => rw [pow_succ', Perm.mul_apply]; exact hinv _ ihn
    have hOS : O ⊆ S := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hpowS j
    have hback : ∀ y, ρ y ∈ O → y ∈ O := by
      intro y hy
      obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by have := hp.out.pos; omega), ?_⟩
        apply ρ.injective
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hρ, ← hjy]
        simp
      · refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
        apply ρ.injective
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hjy]
    obtain ⟨c, hc⟩ := ih (S \ O) (Finset.sdiff_ssubset hOS ⟨x, mem_orbitP_self ρ x⟩)
      (fun y hy => hS y (Finset.mem_sdiff.mp hy).1)
      (fun y hy => Finset.mem_sdiff.mpr ⟨hinv y (Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (hback y h)⟩)
    refine ⟨c + f x, ?_⟩
    rw [← Finset.sum_sdiff hOS, hc]
    have hO : ∑ y ∈ O, f y = (p : R) * f x := by
      rw [Finset.sum_congr rfl fun y hy => (show f y = f x by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact f_pow_eq ρ f hf j x), Finset.sum_const,
        orbitP_card ρ hρ (hS x hx), nsmul_eq_mul]
    rw [hO]; ring

/-- **Sums over a cyclic action of prime order.** `∑_x f x = ∑_(ρ x = x) f x + p c` for `ρ`-invariant `f`. -/
theorem sum_invariant_modp (ρ : Perm X) (hρ : ∀ x, (ρ ^ p) x = x) (f : X → R) (hf : ∀ x, f (ρ x) = f x) :
    ∃ c : R, ∑ x, f x = ∑ x ∈ univ.filter (fun x => ρ x = x), f x + (p : R) * c := by
  obtain ⟨c, hc⟩ := sum_nonfixed ρ hρ f hf (univ.filter fun x => ρ x ≠ x)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hx).2
      (ρ.injective h)⟩)
  refine ⟨c, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => ρ x = x), hc]

end AlonTarsiFourP
