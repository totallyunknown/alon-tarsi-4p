/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Sums of invariant functions over orbits

* `dvd_sum_of_orbit`: if `f` is invariant under a finite additive group and `m` divides the size of the orbit of every
  `x` with `f x ≠ 0`, then `m` divides `∑_x f x`.
* `card_stabilizer_le`: in `(ZMod p)^a × (ZMod p)^c`, a subgroup whose nonzero elements have all coordinates nonzero has
  at most `p` elements.
* `pow_dvd_card_orbit`: hence, for `G = (ZMod p)^a × (ZMod p)^c` with `c ≥ 1`, the orbit has a size divisible by
  `p^(a + c - 1)`.
-/

namespace AlonTarsiFourP

open Finset

section Orbit

variable {G X : Type*} [AddGroup G] [Fintype G] [DecidableEq X] [Fintype X] [AddAction G X]

/-- The orbit as a finset. -/
def orbitF (x : X) : Finset X := univ.image fun g : G => g +ᵥ x

lemma mem_orbitF {x y : X} : y ∈ orbitF (G := G) x ↔ ∃ g : G, g +ᵥ x = y := by simp [orbitF]

lemma card_orbitF (x : X) [Fintype (AddAction.orbit G x)] :
    (orbitF (G := G) x).card = Fintype.card (AddAction.orbit G x) := by
  rw [← Set.toFinset_card]
  congr 1
  ext y
  simp [orbitF, AddAction.mem_orbit_iff]

lemma orbitF_of_mem {x y : X} (h : y ∈ orbitF (G := G) x) : orbitF (G := G) y = orbitF (G := G) x := by
  obtain ⟨g, rfl⟩ := mem_orbitF.mp h
  ext z
  simp only [mem_orbitF]
  constructor
  · rintro ⟨h', rfl⟩; exact ⟨h' + g, by rw [add_vadd]⟩
  · rintro ⟨h', rfl⟩; exact ⟨h' + -g, by rw [add_vadd, neg_vadd_vadd]⟩

theorem dvd_sum_of_orbit (f : X → ℤ) (hf : ∀ (g : G) x, f (g +ᵥ x) = f x) (m : ℤ)
    (hm : ∀ x, f x ≠ 0 → m ∣ ((orbitF (G := G) x).card : ℤ)) : m ∣ ∑ x, f x := by
  classical
  suffices h : ∀ S : Finset X, (∀ x ∈ S, orbitF (G := G) x ⊆ S) → m ∣ ∑ x ∈ S, f x from
    h univ fun _ _ => Finset.subset_univ _
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hsub : orbitF (G := G) x ⊆ S := hS x hx
    have hxO : x ∈ orbitF (G := G) x := mem_orbitF.mpr ⟨0, zero_vadd _ _⟩
    rw [← Finset.sum_sdiff hsub]
    refine dvd_add (ih _ (Finset.sdiff_ssubset hsub ⟨x, hxO⟩) fun y hy => ?_) ?_
    · intro z hz
      rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨hS y hy.1 hz, fun hzO => hy.2 ?_⟩
      have h1 : orbitF (G := G) z = orbitF (G := G) y := orbitF_of_mem hz
      have h2 : orbitF (G := G) z = orbitF (G := G) x := orbitF_of_mem hzO
      rw [h1] at h2; rw [← h2]; exact mem_orbitF.mpr ⟨0, zero_vadd _ _⟩
    · have hconst : ∀ y ∈ orbitF (G := G) x, f y = f x := by
        intro y hy; obtain ⟨g, rfl⟩ := mem_orbitF.mp hy; exact hf g x
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : f x = 0
      · rw [h0, mul_zero]; exact dvd_zero _
      · exact dvd_mul_of_dvd_left (hm x h0) _

end Orbit

section Stabilizer

variable {p : ℕ} [hp : Fact p.Prime] {a c : ℕ}

lemma card_stabilizer_le (S : AddSubgroup ((Fin a → ZMod p) × (Fin c → ZMod p))) (j : Fin c)
    (hS : ∀ g ∈ S, g ≠ 0 → g.2 j ≠ 0) : Nat.card S ≤ p := by
  classical
  have hinj : Function.Injective fun g : S => (g : (Fin a → ZMod p) × (Fin c → ZMod p)).2 j := by
    intro g h hgh
    by_contra hne
    have hmem : (g : (Fin a → ZMod p) × (Fin c → ZMod p)) - h ∈ S := S.sub_mem g.2 h.2
    have hne' : (g : (Fin a → ZMod p) × (Fin c → ZMod p)) - h ≠ 0 := fun h0 =>
      hne (Subtype.ext (sub_eq_zero.mp h0))
    exact hS _ hmem hne' (by simp only [Prod.snd_sub, Pi.sub_apply]; exact sub_eq_zero.mpr hgh)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at this

/-- In `(ZMod p)^a × (ZMod p)^c`, if every nonzero element of the stabiliser of `x` has a nonzero `j`-th second
coordinate, then `p^(a + c - 1)` divides the size of the orbit. -/
theorem pow_dvd_card_orbit {X : Type*} [AddAction ((Fin a → ZMod p) × (Fin c → ZMod p)) X] (x : X)
    [Fintype (AddAction.orbit ((Fin a → ZMod p) × (Fin c → ZMod p)) x)] (j : Fin c)
    (hS : ∀ g ∈ AddAction.stabilizer ((Fin a → ZMod p) × (Fin c → ZMod p)) x, g ≠ 0 → g.2 j ≠ 0) :
    p ^ (a + c - 1) ∣ Fintype.card (AddAction.orbit ((Fin a → ZMod p) × (Fin c → ZMod p)) x) := by
  classical
  have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact Fin.elim0 j
  have hcard : Fintype.card ((Fin a → ZMod p) × (Fin c → ZMod p)) = p ^ (a + c) := by
    simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_add]
  have hos := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup
    ((Fin a → ZMod p) × (Fin c → ZMod p)) x
  rw [hcard] at hos
  have hle := card_stabilizer_le _ j hS
  rw [Nat.card_eq_fintype_card] at hle
  have hdvd : Fintype.card (AddAction.stabilizer ((Fin a → ZMod p) × (Fin c → ZMod p)) x) ∣ p ^ (a + c) :=
    Dvd.intro_left _ hos
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hi1 : i ≤ 1 := by
    by_contra h
    have : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right hp.out.pos (by omega)
    have h2 : p < p ^ 2 := by
      have := hp.out.two_le; nlinarith
    omega
  rw [hi'] at hos
  have : p ^ (a + c) = p ^ (a + c - i) * p ^ i := by rw [← pow_add]; congr 1; omega
  rw [this] at hos
  have heq := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos i) hos
  rw [heq]
  exact Nat.pow_dvd_pow p (by omega)

end Stabilizer

end AlonTarsiFourP
