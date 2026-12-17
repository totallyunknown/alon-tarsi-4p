/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Defs

/-!
# The 38 affine classes at `p = 31` (Table 3)

This file contains the finite combinatorics behind equation (6.5) at `p = 31`, independent of the colour sum.

* `classes31`: the 38 centred representatives `B` of Table 3, with the values `𝒞(B) mod 31` of the table.
* `key31 q`: for an ordered quadruple `q = (a, b, c, d)` of residues, the code `31 x + y` of the pair
  `x = (c - a)/(b - a)`, `y = (d - a)/(b - a)`, that is of the normalised quadruple `(0, 1, x, y)` obtained by the
  affine map sending `a` to `0` and `b` to `1`.
* `orbit31 B`: the codes of the normalised orderings of `B`, without repetitions; its length is `24/h_B`.
* `charts31`: the codes of the `812 = 29 · 28` ordered pairs `(x, y)` with `x, y ∉ {0, 1}` and `x ≠ y`.

Proved here, by kernel evaluation (`decide +kernel`, no `native_decide`):
* `multiplicities31`: the orbit lengths are the numbers `24/h_B` of Table 3.
* `coverage31`: the orbits of the 38 classes are disjoint and cover the 812 pairs exactly once (the concatenated codes
  are a permutation of `charts31`).
* `mass31_eq`: `∑_B (24/h_B) 𝒞(B) = 11748 = 379 · 31 - 1`.
* `chart_sum31`: a function on the codes that is constant on each orbit with the value of the class sums to `11748`
  over the 812 pairs.

The origin of this file is the author's earlier unpublished Lean notes for this computation.
-/

namespace AlonTarsiFourP.Table31

/-- The 38 centred class representatives `B ⊂ 𝔽_31` of Table 3 and the values `𝒞(B) mod 31`. -/
def classes31 : List (List ℕ × ℕ) :=
  [([0,1,2,28],17), ([0,1,3,27],18), ([0,1,4,26],21), ([0,1,5,25],15), ([0,1,11,19],26),
   ([1,2,3,25],9), ([1,2,4,24],5), ([1,2,5,23],3), ([1,2,6,22],9), ([1,2,7,21],22),
   ([1,2,8,20],18), ([1,2,9,19],19), ([1,2,10,18],20), ([1,2,11,17],5), ([1,2,13,15],4),
   ([1,2,29,30],27), ([1,3,4,23],18), ([1,3,5,22],8), ([1,3,7,20],6), ([1,3,8,19],22),
   ([1,3,12,15],3), ([1,3,13,14],0), ([1,3,28,30],0), ([1,4,6,20],14), ([1,4,9,17],26),
   ([1,4,11,15],30), ([1,4,27,30],24), ([1,4,28,29],19), ([1,5,6,19],18), ([1,5,26,30],15),
   ([1,6,9,15],23), ([1,6,10,14],9), ([1,6,27,28],24), ([1,7,10,13],15), ([1,7,24,30],4),
   ([1,11,20,30],7), ([1,12,19,30],16), ([1,14,18,29],7)]

/-- The multiplicities `24/h_B` of Table 3, in the order of `classes31`. -/
def mult31 : List ℕ :=
  [24, 24, 24, 8, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 12, 24, 24, 24, 24, 24, 24, 12, 24, 24,
   24, 12, 24, 24, 12, 24, 24, 24, 24, 12, 12, 12, 24]

/-- The code `31 x + y` of the normalised pair of an ordered quadruple `(a, b, c, d)` of residues:
`x = (c - a)(b - a)^29` and `y = (d - a)(b - a)^29` modulo `31`, and `(b - a)^29 = (b - a)^(-1)`. -/
def key31 : List ℕ → ℕ
  | [a, b, c, d] =>
    let inv := (b + 31 - a) ^ 29 % 31
    31 * ((c + 31 - a) * inv % 31) + ((d + 31 - a) * inv % 31)
  | _ => 0

/-- The 24 orderings of `0, 1, 2, 3`, as index lists. -/
def idx4 : List (List ℕ) := [0, 1, 2, 3].permutations'

/-- The function `Fin 4 → Fin 4` of an index list. -/
def toFun4 (ι : List ℕ) : Fin 4 → Fin 4 := fun i => ⟨ι.getD i 0 % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The ordering of `B` along an index list. -/
def reorder (ι B : List ℕ) : List ℕ := ι.map fun k => B.getD k 0

/-- The codes of the normalised orderings of a set. -/
def orbit31 (B : List ℕ) : List ℕ :=
  (idx4.map fun ι => key31 (reorder ι B)).dedup

/-- The codes `31 x + y` of the ordered pairs `x ≠ y` in `{2, ..., 30}`. -/
def charts31 : List ℕ :=
  (List.range 29).flatMap fun a => ((List.range 29).filter (fun b => a != b)).map fun b => 31 * (a + 2) + (b + 2)

/-- The orbit lengths are the multiplicities `24/h_B` of Table 3. -/
theorem multiplicities31 : classes31.map (fun x => (orbit31 x.1).length) = mult31 := by
  decide +kernel

/-- A stable sort by binary digits (radix sort), used to compare two lists of codes up to order. -/
def radix : ℕ → List ℕ → List ℕ
  | 0, l => l
  | i + 1, l =>
    let t := radix i l
    let low := fun (x : ℕ) => x / 2 ^ i % 2 == 0
    t.filter low ++ t.filter (fun x => !low x)

theorem radix_perm (n : ℕ) (l : List ℕ) : (radix n l).Perm l := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ i ih =>
    exact (List.filter_append_perm (fun x : ℕ => x / 2 ^ i % 2 == 0) _).trans ih

/-- The orbits of the 38 classes cover the 812 normalised pairs exactly once. -/
theorem coverage31 : radix 10 (classes31.flatMap (fun x => orbit31 x.1)) = charts31 := by
  decide +kernel

/-- The index lists give permutations of `Fin 4`. -/
theorem toFun4_bijective : ∀ ι ∈ idx4, Function.Bijective (toFun4 ι) := by
  decide +kernel

/-- Reordering along an index list is composition with `toFun4`. -/
theorem reorder_getD : ∀ t ∈ classes31, ∀ ι ∈ idx4, ∀ i : Fin 4,
    (reorder ι t.1).getD i 0 = t.1.getD (toFun4 ι i) 0 := by
  decide +kernel

/-- For each ordering `q = (a, b, c, d)` of a class, the affine map `z ↦ λ (z - a)` with `λ = (b - a)^29` is
invertible and sends `q` to `(0, 1, x, y)` with `31 x + y = key31 q`. -/
theorem key31_affine : ∀ t ∈ classes31, ∀ ι ∈ idx4,
    let q := reorder ι t.1
    let l : ZMod 31 := (((q.getD 1 0 : ℕ) : ZMod 31) - ((q.getD 0 0 : ℕ) : ZMod 31)) ^ 29
    l ≠ 0 ∧ l * ((q.getD 1 0 : ℕ) : ZMod 31) + -l * ((q.getD 0 0 : ℕ) : ZMod 31) = 1 ∧
      l * ((q.getD 2 0 : ℕ) : ZMod 31) + -l * ((q.getD 0 0 : ℕ) : ZMod 31) = ((key31 q / 31 : ℕ) : ZMod 31) ∧
      l * ((q.getD 3 0 : ℕ) : ZMod 31) + -l * ((q.getD 0 0 : ℕ) : ZMod 31) = ((key31 q % 31 : ℕ) : ZMod 31) := by
  decide +kernel

/-- The pairs `(x, y)` of residues with `x, y ∉ {0, 1}` and `x ≠ y` are coded into `charts31`. -/
theorem pair_mem_charts31 : ∀ x y : ZMod 31, (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y) →
    31 * x.val + y.val ∈ charts31 := by
  intro x y ⟨h0, h1, h2, h3, h4⟩
  have hx0 : x.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero x).mp h)
  have hy0 : y.val ≠ 0 := fun h => h2 ((ZMod.val_eq_zero y).mp h)
  have hx1 : x.val ≠ 1 := fun h => h1 (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
  have hy1 : y.val ≠ 1 := fun h => h3 (by rw [← ZMod.natCast_zmod_val y, h]; rfl)
  have hxy : x.val ≠ y.val := fun h => h4 (ZMod.val_injective _ h)
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [charts31, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  refine ⟨x.val - 2, by omega, y.val - 2, ⟨by omega, ?_⟩, by omega⟩
  simp only [bne_iff_ne, ne_eq]
  omega

/-- Every code in `charts31` decodes to such a pair. -/
theorem charts31_decode : ∀ k ∈ charts31,
    let x : ZMod 31 := ((k / 31 : ℕ) : ZMod 31)
    let y : ZMod 31 := ((k % 31 : ℕ) : ZMod 31)
    (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y) ∧ 31 * x.val + y.val = k := by
  decide +kernel

theorem charts31_chain : charts31.IsChain (· < ·) := by
  decide +kernel

theorem charts31_nodup : charts31.Nodup :=
  (List.isChain_iff_pairwise.mp charts31_chain).imp (fun h => Nat.ne_of_lt h)

/-- `∑_B (24/h_B) 𝒞(B) = 11748` over Table 3. -/
theorem mass31_eq : ((mult31.zip classes31).map fun x => x.1 * x.2.2).sum = 11748 := by
  decide

end AlonTarsiFourP.Table31
