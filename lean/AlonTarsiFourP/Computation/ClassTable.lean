/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSymmetry
import AlonTarsiFourP.Computation.Table31

/-!
# Class tables at a prime `p` (equation (6.5) from a table)

The finite combinatorics of `Computation/Table31.lean` for an arbitrary prime `p`, and the passage from a table of class values to
the normalised pair sum (6.4).

* `keyP p q`: for an ordered quadruple `q = (a, b, c, d)` of residues, the code `p x + y` of the normalised pair
  `x = (c - a)/(b - a)`, `y = (d - a)/(b - a)`.
* `orbitTab p B`: the codes of the normalised orderings of `B`; `chartsP p`: the codes of the `(p - 2)(p - 3)` pairs.
* `TableFacts p classes mult total`: the finitely many facts about a table that are checked by kernel evaluation:
  the orbit lengths are `mult`, the orbits partition the pairs, the normalising affine maps, and
  `∑_B mult_B · value_B = total`.
* `ClassValuesP p classes`: the class values of the table (a computer result, a data hypothesis).
* `normPairSum_of_table`: from the facts and the class values, `∑_(x,y) 𝒞(0, 1, x, y) = total`.
-/

namespace AlonTarsiFourP

open Finset Table31

/-- The code `p x + y` of the normalised pair of an ordered quadruple `(a, b, c, d)` of residues:
`x = (c - a)(b - a)^(p-2)` and `y = (d - a)(b - a)^(p-2)` modulo `p`. -/
def keyP (p : ℕ) : List ℕ → ℕ
  | [a, b, c, d] =>
    let inv := (b + p - a) ^ (p - 2) % p
    p * ((c + p - a) * inv % p) + ((d + p - a) * inv % p)
  | _ => 0

/-- The codes of the normalised orderings of a set. -/
def orbitTab (p : ℕ) (B : List ℕ) : List ℕ :=
  (idx4.map fun ι => keyP p (reorder ι B)).dedup

/-- The codes `p x + y` of the ordered pairs `x ≠ y` in `{2, ..., p - 1}`. -/
def chartsP (p : ℕ) : List ℕ :=
  (List.range (p - 2)).flatMap fun a => ((List.range (p - 2)).filter (fun b => a != b)).map fun b => p * (a + 2) + (b + 2)

/-- The colour vector of a list of four residues. -/
def tupleP (p : ℕ) (B : List ℕ) : Fin 4 → ZMod p := fun i => ((B.getD i 0 : ℕ) : ZMod p)

/-- The facts about a class table that are checked by kernel evaluation. -/
structure TableFacts (p : ℕ) (classes : List (List ℕ × ℕ)) (mult : List ℕ) (total : ℕ) : Prop where
  mult_eq : classes.map (fun x => (orbitTab p x.1).length) = mult
  coverage : radix 10 (classes.flatMap (fun x => orbitTab p x.1)) = chartsP p
  reorder_getD : ∀ t ∈ classes, ∀ ι ∈ idx4, ∀ i : Fin 4, (reorder ι t.1).getD i 0 = t.1.getD (toFun4 ι i) 0
  key_affine : ∀ t ∈ classes, ∀ ι ∈ idx4,
    let q := reorder ι t.1
    let l : ZMod p := (((q.getD 1 0 : ℕ) : ZMod p) - ((q.getD 0 0 : ℕ) : ZMod p)) ^ (p - 2)
    l ≠ 0 ∧ l * ((q.getD 1 0 : ℕ) : ZMod p) + -l * ((q.getD 0 0 : ℕ) : ZMod p) = 1 ∧
      l * ((q.getD 2 0 : ℕ) : ZMod p) + -l * ((q.getD 0 0 : ℕ) : ZMod p) = ((keyP p q / p : ℕ) : ZMod p) ∧
      l * ((q.getD 3 0 : ℕ) : ZMod p) + -l * ((q.getD 0 0 : ℕ) : ZMod p) = ((keyP p q % p : ℕ) : ZMod p)
  decode : ∀ k ∈ chartsP p,
    let x : ZMod p := ((k / p : ℕ) : ZMod p)
    let y : ZMod p := ((k % p : ℕ) : ZMod p)
    (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y) ∧ p * x.val + y.val = k
  chain : (chartsP p).IsChain (· < ·)
  mass : ((mult.zip classes).map fun x => x.1 * x.2.2).sum = total

/-- The class values of a table: for each centred representative `B`, `𝒞(B) mod p` has the listed value. -/
def ClassValuesP (p : ℕ) [Fact p.Prime] (classes : List (List ℕ × ℕ)) : Prop :=
  ∀ t ∈ classes, colourSum p (tupleP p t.1) = (t.2 : ZMod p)

variable {p : ℕ} [hp : Fact p.Prime]

theorem pair_mem_chartsP (x y : ZMod p) (h : x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y) :
    p * x.val + y.val ∈ chartsP p := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hx0 : x.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero x).mp h)
  have hy0 : y.val ≠ 0 := fun h => h2 ((ZMod.val_eq_zero y).mp h)
  have hx1 : x.val ≠ 1 := fun h => h1 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])
  have hy1 : y.val ≠ 1 := fun h => h3 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_one])
  have hxy : x.val ≠ y.val := fun h => h4 (ZMod.val_injective _ h)
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [chartsP, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  refine ⟨x.val - 2, by omega, y.val - 2, ⟨by omega, ?_⟩, ?_⟩
  · simp only [bne_iff_ne, ne_eq]
    omega
  · rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

theorem chartsP_nodup {classes : List (List ℕ × ℕ)} {mult : List ℕ} {total : ℕ}
    (hT : TableFacts p classes mult total) : (chartsP p).Nodup :=
  (List.isChain_iff_pairwise.mp hT.chain).imp (fun h => Nat.ne_of_lt h)

/-- The value of `𝒞` at the normalised pair of a code. -/
noncomputable def chartValueP (p : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
  colourSum p ![0, 1, ((k / p : ℕ) : ZMod p), ((k % p : ℕ) : ZMod p)]

theorem colourSum_orbitP {classes : List (List ℕ × ℕ)} {mult : List ℕ} {total : ℕ}
    (hT : TableFacts p classes mult total) (hdata : ClassValuesP p classes) :
    ∀ t ∈ classes, ∀ k ∈ orbitTab p t.1, chartValueP p k = (t.2 : ZMod p) := by
  intro t ht k hk
  simp only [orbitTab, List.mem_dedup, List.mem_map] at hk
  obtain ⟨ι, hι, rfl⟩ := hk
  obtain ⟨hl, h1, h2, h3⟩ := hT.key_affine t ht ι hι
  set q := reorder ι t.1 with hq
  set l : ZMod p := (((q.getD 1 0 : ℕ) : ZMod p) - ((q.getD 0 0 : ℕ) : ZMod p)) ^ (p - 2) with hl'
  have e1 : chartValueP p (keyP p q) =
      colourSum p (fun i => l * tupleP p q i + -l * ((q.getD 0 0 : ℕ) : ZMod p)) := by
    unfold chartValueP
    congr 1
    ext i
    fin_cases i
    · simp [tupleP]
    · simpa [tupleP] using h1.symm
    · simpa [tupleP] using h2.symm
    · simpa [tupleP] using h3.symm
  have e2 : tupleP p q = tupleP p t.1 ∘ (Equiv.ofBijective _ (toFun4_bijective ι hι)) := by
    ext i
    simp only [tupleP, Function.comp_apply, Equiv.ofBijective_apply, hq, hT.reorder_getD t ht ι hι i]
  rw [e1, colourSum_affine _ hl, e2, colourSum_perm, hdata t ht]

theorem chart_sumP {classes : List (List ℕ × ℕ)} {mult : List ℕ} {total : ℕ}
    (hT : TableFacts p classes mult total) (F : ℕ → ZMod p)
    (h : ∀ t ∈ classes, ∀ k ∈ orbitTab p t.1, F k = (t.2 : ZMod p)) :
    ((chartsP p).map F).sum = total := by
  have hp' := radix_perm 10 (classes.flatMap (fun x => orbitTab p x.1))
  rw [hT.coverage] at hp'
  rw [(hp'.map F).sum_eq]
  have aux : ∀ data : List (List ℕ × ℕ),
      (∀ t ∈ data, ∀ k ∈ orbitTab p t.1, F k = (t.2 : ZMod p)) →
      ((data.flatMap (fun x => orbitTab p x.1)).map F).sum =
        ((((data.map (fun x => (orbitTab p x.1).length)).zip data).map (fun x => x.1 * x.2.2) : List ℕ).sum :
          ZMod p) := by
    intro data hyp
    induction data with
    | nil => simp
    | cons a t ih =>
      have head : ((orbitTab p a.1).map F).sum = ((orbitTab p a.1).length : ZMod p) * a.2 := by
        have hh : (orbitTab p a.1).map F = (orbitTab p a.1).map (fun _ => (a.2 : ZMod p)) :=
          List.map_congr_left (fun k hk => hyp a (by simp) k hk)
        rw [hh, List.map_const', List.sum_replicate, nsmul_eq_mul]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.zip_cons_cons,
        List.sum_cons, Nat.cast_add, Nat.cast_mul, head, ih (fun x hx => hyp x (by simp [hx]))]
  rw [aux classes h, hT.mult_eq, hT.mass]

/-- Equation (6.5) from a table: the sum of `𝒞(0, 1, x, y)` over the pairs is `∑_B (24/h_B) 𝒞(B)`. -/
theorem normPairSum_of_table {classes : List (List ℕ × ℕ)} {mult : List ℕ} {total : ℕ}
    (hT : TableFacts p classes mult total) (hdata : ClassValuesP p classes) : normPairSum p = total := by
  unfold normPairSum
  rw [← chart_sumP hT (chartValueP p) (colourSum_orbitP hT hdata), ← List.sum_toFinset _ (chartsP_nodup hT)]
  rw [← Finset.sum_product' (f := fun x y => if x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y then
    colourSum p ![0, 1, x, y] else 0), ← Finset.sum_filter]
  have hpos := hp.out.pos
  refine Finset.sum_nbij' (fun z => p * z.1.val + z.2.val)
    (fun k => (((k / p : ℕ) : ZMod p), ((k % p : ℕ) : ZMod p))) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hz
    exact List.mem_toFinset.mpr (pair_mem_chartsP z.1 z.2 hz)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact (hT.decode k (List.mem_toFinset.mp hk)).1
  · intro z _
    have h2 := z.2.val_lt
    have e1 : (p * z.1.val + z.2.val) / p = z.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h2, zero_add]
    have e2 : (p * z.1.val + z.2.val) % p = z.2.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    ext
    · simp only; rw [e1, ZMod.natCast_zmod_val]
    · simp only; rw [e2, ZMod.natCast_zmod_val]
  · intro k hk
    exact (hT.decode k (List.mem_toFinset.mp hk)).2
  · intro z _
    have h2 := z.2.val_lt
    have e1 : (p * z.1.val + z.2.val) / p = z.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h2, zero_add]
    have e2 : (p * z.1.val + z.2.val) % p = z.2.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    unfold chartValueP
    rw [e1, e2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `c_p = -total` from a table and its class values (Lemma 6.1 is proved). -/
theorem cp_of_table (hodd : p ≠ 2) {classes : List (List ℕ × ℕ)} {mult : List ℕ} {total : ℕ}
    (hT : TableFacts p classes mult total) (hdata : ClassValuesP p classes) : cp p = -(total : ZMod p) := by
  rw [cp_normalised (square_zero hodd), normPairSum_of_table hT hdata]

end AlonTarsiFourP
