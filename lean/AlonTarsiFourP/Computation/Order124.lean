/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.ColourSymmetry
import AlonTarsiFourP.Computation.Table31

/-!
# The order 124 (Theorem 1.2 at `p = 31`, equation (6.5) at `p = 31`, Corollary 1.3)

* `ClassValues31`: the class values `𝒞(B) mod 31` of Table 3, a computer result, as a named data hypothesis.
* `colourSum_orbit31`: `𝒞(0, 1, x, y) = 𝒞(B)` for every pair `(x, y)` in the orbit of the class `B` (Lemma 6.8(b)).
* `pairSum31`: equation (6.5) at `p = 31`, `∑_{(x,y)} 𝒞(0, 1, x, y) = ∑_B (24/h_B) 𝒞(B) = 11748`.
* `cp31_eq_one`: `c_31 = 1` (Theorem 1.2 at `p = 31`), from Lemma 6.1 and the class values.
* `order124`: Corollary 1.3, `D_124 ≡ 27 · 31^17 (mod 31^18)`, `v_31(D_124) = 17`, `D_124 ≠ 0`, and by Janssen's identity
  `L^e_124 ≠ L^o_124`; from Theorem 1.1 at `p = 31` (`MainCongruence 31`), Lemma 6.1 and the class values.
-/

namespace AlonTarsiFourP

open Finset Table31

open scoped Classical

instance fact_prime_31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- The colour vector of a list of four residues. -/
def tuple4 (B : List ℕ) : Fin 4 → ZMod 31 := fun i => ((B.getD i 0 : ℕ) : ZMod 31)

/-- The class values of Table 3 (part of Theorem 1.2), a computer result: for each of the 38 centred class
representatives `B ⊂ 𝔽_31`, `𝒞(B) mod 31` has the value listed in the table. -/
def ClassValues31 : Prop := ∀ t ∈ classes31, colourSum 31 (tuple4 t.1) = (t.2 : ZMod 31)

/-- The value of `𝒞` at the normalised pair of a code. -/
noncomputable def chartValue (k : ℕ) : ZMod 31 :=
  colourSum 31 ![0, 1, ((k / 31 : ℕ) : ZMod 31), ((k % 31 : ℕ) : ZMod 31)]

/-- On the orbit of a class, `𝒞(0, 1, x, y)` is the class value (Lemma 6.8(b)). -/
theorem colourSum_orbit31 (hdata : ClassValues31) :
    ∀ t ∈ classes31, ∀ k ∈ orbit31 t.1, chartValue k = (t.2 : ZMod 31) := by
  intro t ht k hk
  simp only [orbit31, List.mem_dedup, List.mem_map] at hk
  obtain ⟨ι, hι, rfl⟩ := hk
  obtain ⟨hl, h1, h2, h3⟩ := key31_affine t ht ι hι
  set q := reorder ι t.1 with hq
  set l : ZMod 31 := (((q.getD 1 0 : ℕ) : ZMod 31) - ((q.getD 0 0 : ℕ) : ZMod 31)) ^ 29 with hl'
  have e1 : chartValue (key31 q) = colourSum 31 (fun i => l * tuple4 q i + -l * ((q.getD 0 0 : ℕ) : ZMod 31)) := by
    unfold chartValue
    congr 1
    ext i
    fin_cases i
    · simp [tuple4]
    · simpa [tuple4] using h1.symm
    · simpa [tuple4] using h2.symm
    · simpa [tuple4] using h3.symm
  have e2 : tuple4 q = tuple4 t.1 ∘ (Equiv.ofBijective _ (toFun4_bijective ι hι)) := by
    ext i
    simp only [tuple4, Function.comp_apply, Equiv.ofBijective_apply, hq, reorder_getD t ht ι hι i]
  rw [e1, colourSum_affine _ hl, e2, colourSum_perm, hdata t ht]

/-- A function on the codes that is constant on each orbit sums over the 812 pairs to `∑_B (24/h_B) value(B)`. -/
theorem chart_sum31 (F : ℕ → ZMod 31) (h : ∀ t ∈ classes31, ∀ k ∈ orbit31 t.1, F k = (t.2 : ZMod 31)) :
    (charts31.map F).sum = 11748 := by
  have hp := radix_perm 10 (classes31.flatMap (fun x => orbit31 x.1))
  rw [coverage31] at hp
  rw [(hp.map F).sum_eq]
  have aux : ∀ data : List (List ℕ × ℕ),
      (∀ t ∈ data, ∀ k ∈ orbit31 t.1, F k = (t.2 : ZMod 31)) →
      ((data.flatMap (fun x => orbit31 x.1)).map F).sum =
        ((((data.map (fun x => (orbit31 x.1).length)).zip data).map (fun x => x.1 * x.2.2) : List ℕ).sum :
          ZMod 31) := by
    intro data hyp
    induction data with
    | nil => simp
    | cons a t ih =>
      have head : ((orbit31 a.1).map F).sum = ((orbit31 a.1).length : ZMod 31) * a.2 := by
        have hh : (orbit31 a.1).map F = (orbit31 a.1).map (fun _ => (a.2 : ZMod 31)) :=
          List.map_congr_left (fun k hk => hyp a (by simp) k hk)
        rw [hh, List.map_const', List.sum_replicate, nsmul_eq_mul]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.zip_cons_cons,
        List.sum_cons, Nat.cast_add, Nat.cast_mul, head, ih (fun x hx => hyp x (by simp [hx]))]
  rw [aux classes31 h, multiplicities31, mass31_eq]
  norm_num

/-- Equation (6.5) at `p = 31`: the sum of `𝒞(0, 1, x, y)` over the 812 pairs is `11748`. -/
theorem pairSum31 (hdata : ClassValues31) : normPairSum 31 = 11748 := by
  unfold normPairSum
  rw [← chart_sum31 chartValue (colourSum_orbit31 hdata), ← List.sum_toFinset _ charts31_nodup]
  rw [← Finset.sum_product' (f := fun x y => if x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y then
    colourSum 31 ![0, 1, x, y] else 0), ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => 31 * z.1.val + z.2.val)
    (fun k => (((k / 31 : ℕ) : ZMod 31), ((k % 31 : ℕ) : ZMod 31))) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hz
    exact List.mem_toFinset.mpr (pair_mem_charts31 z.1 z.2 hz)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact (charts31_decode k (List.mem_toFinset.mp hk)).1
  · intro z _
    have h1 := z.1.val_lt
    have h2 := z.2.val_lt
    ext
    · simp only
      rw [show (31 * z.1.val + z.2.val) / 31 = z.1.val by omega, ZMod.natCast_zmod_val]
    · simp only
      rw [show (31 * z.1.val + z.2.val) % 31 = z.2.val by omega, ZMod.natCast_zmod_val]
  · intro k hk
    exact (charts31_decode k (List.mem_toFinset.mp hk)).2
  · intro z _
    have h1 := z.1.val_lt
    have h2 := z.2.val_lt
    unfold chartValue
    rw [show (31 * z.1.val + z.2.val) / 31 = z.1.val by omega,
      show (31 * z.1.val + z.2.val) % 31 = z.2.val by omega, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Theorem 1.2 at `p = 31`: `c_31 = 1`, from Lemma 6.1 and the class values of Table 3. -/
theorem cp31_eq_one (hsq : SquareZero 31) (hdata : ClassValues31) : cp 31 = 1 := by
  rw [cp_normalised hsq, pairSum31 hdata]
  have h31 : (31 : ZMod 31) = 0 := by exact_mod_cast ZMod.natCast_self 31
  have h : (11748 : ZMod 31) = 31 * 379 - 1 := by norm_num
  rw [h, h31]
  ring

/-- Corollary 1.3: `D_124 ≡ 27 · 31^17 (mod 31^18)`; in particular `v_31(D_124) = 17`, `D_124 ≠ 0`, and the numbers of
even and odd Latin squares of order `124` differ. The inputs are Theorem 1.1 at `p = 31`, Lemma 6.1 at `p = 31` and
the class values of Table 3. -/
theorem order124 (hmain : MainCongruence 31) (hsq : SquareZero 31) (hdata : ClassValues31) :
    D 124 ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] ∧ padicValInt 31 (D 124) = 17 ∧
      D 124 ≠ 0 ∧ AlonTarsiOrders.alonTarsiEvenOdd 124 ≠ 0 := by
  obtain ⟨hdvd, hres⟩ := hmain
  rw [cp31_eq_one hsq hdata] at hres
  set Dn := D (4 * 31) with hDn
  have hD : D 124 = Dn := rfl
  obtain ⟨Q, hQ⟩ := hdvd
  have hQd : Dn / ((31 : ℕ) : ℤ) ^ 17 = Q := by
    rw [hQ]; exact Int.mul_ediv_cancel_left Q (by norm_num)
  rw [hQd] at hres
  have hQ27 : (Q : ZMod 31) = ((27 : ℤ) : ZMod 31) := by
    have h31 : (31 : ZMod 31) = 0 := by exact_mod_cast ZMod.natCast_self 31
    have h : (864 * 1 : ZMod 31) = 27 + 31 * 27 := by norm_num
    rw [hres, h, h31]
    push_cast
    ring
  rw [ZMod.intCast_eq_intCast_iff] at hQ27
  have hQmod : Q % 31 = 27 := hQ27
  have hcong : Dn ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] := by
    rw [hQ, Int.ModEq]
    obtain ⟨r, hr⟩ : ∃ r, Q = 27 + 31 * r := ⟨Q / 31, by omega⟩
    rw [hr]
    push_cast
    omega
  have hQne : ¬ (31 : ℤ) ∣ Q := by omega
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQmod
  have hne : Dn ≠ 0 := by rw [hQ]; exact mul_ne_zero (by norm_num) hQ0
  refine ⟨hD ▸ hcong, ?_, hD ▸ hne, ?_⟩
  · rw [hQ, padicValInt.mul (by norm_num) hQ0, padicValInt.eq_zero_of_not_dvd hQne]
    have h17 : padicValInt 31 (((31 : ℕ) : ℤ) ^ 17) = 17 := by
      rw [padicValInt, Int.natAbs_pow, Int.natAbs_natCast, padicValNat.prime_pow]
    simpa using h17
  · rw [AlonTarsiTwoP.alonTarsiEvenOdd_ne_zero_iff_D, ← D_eq_twoP]
    exact hD ▸ hne

/-- **Corollary 1.3** from Theorem 1.1 at `p = 31` and the class values of Table 3 (Lemma 6.1 is proved). -/
theorem order124_of_main (hmain : MainCongruence 31) (hdata : ClassValues31) :
    D 124 ≡ 27 * 31 ^ 17 [ZMOD 31 ^ 18] ∧ padicValInt 31 (D 124) = 17 ∧
      D 124 ≠ 0 ∧ AlonTarsiOrders.alonTarsiEvenOdd 124 ≠ 0 :=
  order124 hmain (square_zero (by norm_num)) hdata

end AlonTarsiFourP
