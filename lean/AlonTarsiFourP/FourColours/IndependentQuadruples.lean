/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.Equidistribution
import AlonTarsiFourP.FourColours.RankForm

/-!
# Corollary 6.10

* `Cpv_count`: `C_p(h, v) = ∑ ∏_i A(W_i) · #{(a, c, d) : a W_1 + c W_2 + d W_3 = v}` over `∑_i W_i = h`; modulo `p`
  the number is `1` if `W_1, W_2, W_3` are independent and `v` lies in their span, and `0` otherwise.
* `cor610a`: for every `h ∈ V`, `∑ ∏_i A(W_i) = 0` over the quadruples with `∑_i W_i = h` and
  `dim ⟨W_0, …, W_3⟩ = 4`.
* `cor610b`: for a linear map `π` on the matrices whose kernel meets `V` nontrivially, the colour sum (1.1) formed
  with `π_* A(W') = ∑_(π(W) = W') A(W)` in place of `A` vanishes.
-/

namespace AlonTarsiFourP

open Finset

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

local notation "Mat" => Matrix (Fin 4) (Fin 4) (ZMod p)

/-- `C_p(h, v)` with the number of solutions `(a, c, d)`. -/
lemma Cpv_count (h v : Mat) : Cpv h v = ∑ W : Fin 4 → Mat, if ∑ i, W i = h then
    (∏ i, resWeight p (W i)) * ((univ.filter fun c : Fin 3 → ZMod p => solMap W c = v).card : ZMod p) else 0 := by
  have step : Cpv h v = ∑ W : Fin 4 → Mat, ∑ c : Fin 3 → ZMod p,
      if ∑ i, W i = h ∧ solMap W c = v then ∏ i, resWeight p (W i) else 0 := by
    rw [Finset.sum_comm, sum_fun_fin_three (R := ZMod p), Cpv]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [solMap_apply]
    rfl
  rw [step]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hW : ∑ i, W i = h
  · simp only [hW, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [hW]

/-- The number of solutions of `solMap W c = v` modulo `p`. -/
lemma card_fiber_cast (W : Fin 4 → Mat) (v : Mat) :
    (((univ.filter fun c : Fin 3 → ZMod p => solMap W c = v).card : ℕ) : ZMod p) =
      if v ∈ LinearMap.range (solMap W) ∧ Module.finrank (ZMod p) (LinearMap.ker (solMap W)) = 0 then 1 else 0 := by
  by_cases hv : v ∈ LinearMap.range (solMap W)
  · obtain ⟨c0, hc0⟩ := hv
    have hcard : (univ.filter fun c : Fin 3 → ZMod p => solMap W c = v).card =
        Fintype.card (LinearMap.ker (solMap W)) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr ⟨fun c => ⟨c.1 - c0, by simp [LinearMap.mem_ker, c.2, hc0]⟩,
        fun k => ⟨k.1 + c0, by have := LinearMap.mem_ker.mp k.2; simp [this, hc0]⟩, fun c => by simp,
        fun k => by simp⟩
    rw [hcard, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow, ZMod.natCast_self]
    have hv' : v ∈ LinearMap.range (solMap W) := ⟨c0, hc0⟩
    simp only [hv', true_and]
    split_ifs with h0
    · rw [h0, pow_zero]
    · exact zero_pow h0
  · rw [if_neg (fun h => hv h.1)]
    have : (univ.filter fun c : Fin 3 → ZMod p => solMap W c = v) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hv ⟨c, h⟩
    rw [this, Finset.card_empty, Nat.cast_zero]

lemma range_solMap (W : Fin 4 → Mat) :
    LinearMap.range (solMap W) = Submodule.span (ZMod p) (Set.range (Fin.tail W)) := by
  rw [solMap, Fintype.range_linearCombination]
  rfl

lemma ker_zero_iff (W : Fin 4 → Mat) :
    Module.finrank (ZMod p) (LinearMap.ker (solMap W)) = 0 ↔ LinearIndependent (ZMod p) (Fin.tail W) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (solMap W)
  rw [Module.finrank_fin_fun, range_solMap] at hrn
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  omega

/-- For `∑_i W_i = h`: `W_1, W_2, W_3` are independent and `h` is not in their span if and only if
`dim ⟨W_0, …, W_3⟩ = 4`. -/
lemma spanDim_four_iff (W : Fin 4 → Mat) {h : Mat} (hW : ∑ i, W i = h) :
    (LinearIndependent (ZMod p) (Fin.tail W) ∧ h ∉ Submodule.span (ZMod p) (Set.range (Fin.tail W))) ↔
      spanDim W = 4 := by
  have hmem : h ∈ Submodule.span (ZMod p) (Set.range (Fin.tail W)) ↔
      W 0 ∈ Submodule.span (ZMod p) (Set.range (Fin.tail W)) := by
    have hs : W 1 + W 2 + W 3 ∈ Submodule.span (ZMod p) (Set.range (Fin.tail W)) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.subset_span ⟨2, rfl⟩)
    have e : h = W 0 + (W 1 + W 2 + W 3) := by rw [← hW, Fin.sum_univ_four]; abel
    rw [e]
    exact Submodule.add_mem_iff_left _ hs
  rw [hmem, ← linearIndependent_finSucc, spanDim, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    Fintype.card_fin]
  exact eq_comm

/-- **Corollary 6.10 (a)**: for every `h ∈ V`, `∑ ∏_i A(W_i) = 0` over the quadruples with `∑_i W_i = h` and
`dim ⟨W_0, …, W_3⟩ = 4`. -/
theorem cor610a (hp7 : 7 ≤ p) (hsq : SquareZero p) {h : Mat} (hh : InV p h) :
    ∑ W : Fin 4 → Mat, (if ∑ i, W i = h ∧ spanDim W = 4 then ∏ i, resWeight p (W i) else 0) = 0 := by
  have h0 := cor69 hp7 hsq h hh
  have key : ∑ W : Fin 4 → Mat, (if ∑ i, W i = h ∧ spanDim W = 4 then ∏ i, resWeight p (W i) else 0) =
      Cpv h 0 - Cpv h h := by
    rw [Cpv_count, Cpv_count, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases hW : ∑ i, W i = h
    · rw [card_fiber_cast, card_fiber_cast]
      have hsp := spanDim_four_iff W hW
      have hk := ker_zero_iff W
      have hr := range_solMap W
      have h0mem : (0 : Mat) ∈ LinearMap.range (solMap W) := Submodule.zero_mem _
      by_cases hli : LinearIndependent (ZMod p) (Fin.tail W)
      · by_cases hin : h ∈ Submodule.span (ZMod p) (Set.range (Fin.tail W))
        · have h4 : ¬ spanDim W = 4 := fun h4 => (hsp.mpr h4).2 hin
          have hin' : h ∈ LinearMap.range (solMap W) := hr ▸ hin
          simp [hW, h4, hk.mpr hli, hin', h0mem]
        · have h4 : spanDim W = 4 := hsp.mp ⟨hli, hin⟩
          have hin' : h ∉ LinearMap.range (solMap W) := hr ▸ hin
          simp [hW, h4, hk.mpr hli, hin', h0mem]
      · have h4 : ¬ spanDim W = 4 := fun h4 => hli (hsp.mpr h4).1
        have hk' : ¬ Module.finrank (ZMod p) (LinearMap.ker (solMap W)) = 0 := fun h' => hli (hk.mp h')
        simp [hW, h4, hk']
    · simp [hW]
  rw [key, h0, sub_self]

/-- The space `V` as a submodule. -/
def Vsub : Submodule (ZMod p) (Matrix (Fin 4) (Fin 4) (ZMod p)) where
  carrier := {W | InV p W}
  add_mem' := fun {a b} ha hb => ⟨fun i => by simp [Finset.sum_add_distrib, ha.1 i, hb.1 i],
    fun j => by simp [Finset.sum_add_distrib, ha.2 j, hb.2 j]⟩
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  smul_mem' := fun c {a} ha => ⟨fun i => by simp [← Finset.mul_sum, ha.1 i],
    fun j => by simp [← Finset.mul_sum, ha.2 j]⟩

/-- `π_* A(W') = ∑_(π(W) = W') A(W)`. -/
noncomputable def pushA {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Fintype M] [DecidableEq M]
    (π : Mat →ₗ[ZMod p] M) (W' : M) : ZMod p :=
  ∑ W : Mat, if π W = W' then resWeight p W else 0

/-- The colour sum (1.1) formed with `π_* A`. -/
noncomputable def cpPush {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Fintype M] [DecidableEq M]
    (π : Mat →ₗ[ZMod p] M) : ZMod p :=
  ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ W' : Fin 4 → M,
    if ∑ i, W' i = 0 ∧ x • W' 1 + y • W' 2 + z • W' 3 = 0 then ∏ i, pushA π (W' i) else 0

/-- `C_p(h, v) = 0` if `v ∉ V`. -/
lemma Cpv_of_not_InV (h : Mat) {v : Mat} (hv : ¬ InV p v) : Cpv h v = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
    Finset.sum_eq_zero fun W _ => ?_
  by_cases hV : ∀ i, InV p (W i)
  · have hL : InV p (a • W 1 + c • W 2 + d • W 3) := by
      have h1 := (Vsub (p := p)).smul_mem a (hV 1)
      have h2 := (Vsub (p := p)).smul_mem c (hV 2)
      have h3 := (Vsub (p := p)).smul_mem d (hV 3)
      exact (Vsub (p := p)).add_mem ((Vsub (p := p)).add_mem h1 h2) h3
    rw [if_neg]
    rintro ⟨-, hv'⟩
    exact hv (hv' ▸ hL)
  · push Not at hV
    obtain ⟨i, hi⟩ := hV
    have h0 : ∏ i, resWeight p (W i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (resWeight_eq_zero_of_not_InV hi)
    simp [h0]

lemma prod_pushA {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Fintype M] [DecidableEq M]
    (π : Mat →ₗ[ZMod p] M) (W' : Fin 4 → M) :
    ∏ i, pushA π (W' i) = ∑ W : Fin 4 → Mat, if ∀ i, π (W i) = W' i then ∏ i, resWeight p (W i) else 0 := by
  simp only [pushA]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs with h
  · exact Finset.prod_congr rfl fun i _ => if_pos (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- **Corollary 6.10 (b)**: if the kernel of `π` meets `V` nontrivially, the colour sum (1.1) formed with `π_* A`
in place of `A` vanishes. -/
theorem cor610b (hp7 : 7 ≤ p) (hsq : SquareZero p) {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Fintype M]
    [DecidableEq M] (π : Mat →ₗ[ZMod p] M) (hker : LinearMap.ker π ⊓ Vsub ≠ ⊥) : cpPush π = 0 := by
  set K := LinearMap.ker π
  -- reduce to the matrices
  have step1 : cpPush π = ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ W : Fin 4 → Mat,
      if ∑ i, W i ∈ K ∧ x • W 1 + y • W 2 + z • W 3 ∈ K then ∏ i, resWeight p (W i) else 0 := by
    rw [cpPush]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp_rw [prod_pushA]
    have hpull : ∀ W' : Fin 4 → M, (if ∑ i, W' i = 0 ∧ x • W' 1 + y • W' 2 + z • W' 3 = 0 then
        ∑ W : Fin 4 → Mat, (if ∀ i, π (W i) = W' i then ∏ i, resWeight p (W i) else 0) else 0) =
        ∑ W : Fin 4 → Mat, if ∑ i, W' i = 0 ∧ x • W' 1 + y • W' 2 + z • W' 3 = 0 then
          (if ∀ i, π (W i) = W' i then ∏ i, resWeight p (W i) else 0) else 0 := by
      intro W'
      split_ifs <;> simp
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.sum_eq_single (fun i => π (W i))]
    · simp only [implies_true, if_true]
      have e1 : (∑ i, π (W i) = 0) ↔ ∑ i, W i ∈ K := by rw [LinearMap.mem_ker, map_sum]
      have e2 : (x • π (W 1) + y • π (W 2) + z • π (W 3) = 0) ↔ x • W 1 + y • W 2 + z • W 3 ∈ K := by
        rw [LinearMap.mem_ker]; simp
      exact if_congr (and_congr e1 e2) rfl rfl
    · intro W' _ hne
      have : ¬ ∀ i, π (W i) = W' i := fun h => hne (funext fun i => (h i).symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- split by the values `h, v ∈ K`
  have step2 : cpPush π = ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K), Cpv h v := by
    rw [step1]
    have hW : ∀ (x y z : ZMod p) (W : Fin 4 → Mat),
        (if ∑ i, W i ∈ K ∧ x • W 1 + y • W 2 + z • W 3 ∈ K then ∏ i, resWeight p (W i) else 0) =
        ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K),
          if ∑ i, W i = h ∧ x • W 1 + y • W 2 + z • W 3 = v then ∏ i, resWeight p (W i) else 0 := by
      intro x y z W
      simp only [ite_and]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : ∑ i, W i ∈ K
      · simp only [h1, if_true]
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_filter]
      · simp [h1]
    have hcomm : ∀ (F : ZMod p → ZMod p → ZMod p → Mat → Mat → ZMod p),
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K), F x y z h v =
        ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K), ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, F x y z h v := by
      intro F
      calc _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ h ∈ univ.filter (· ∈ K), ∑ z : ZMod p, ∑ v ∈ univ.filter (· ∈ K),
            F x y z h v := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h ∈ univ.filter (· ∈ K), ∑ y : ZMod p, ∑ z : ZMod p, ∑ v ∈ univ.filter (· ∈ K),
            F x y z h v := Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ h ∈ univ.filter (· ∈ K), ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, ∑ v ∈ univ.filter (· ∈ K),
            F x y z h v := Finset.sum_comm
        _ = ∑ h ∈ univ.filter (· ∈ K), ∑ x : ZMod p, ∑ y : ZMod p, ∑ v ∈ univ.filter (· ∈ K), ∑ z : ZMod p,
            F x y z h v := Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ h ∈ univ.filter (· ∈ K), ∑ x : ZMod p, ∑ v ∈ univ.filter (· ∈ K), ∑ y : ZMod p, ∑ z : ZMod p,
            F x y z h v := Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun h _ => Finset.sum_comm
    simp_rw [hW]
    have hin : ∀ x y z : ZMod p, ∑ W : Fin 4 → Mat, ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K),
        (if ∑ i, W i = h ∧ x • W 1 + y • W 2 + z • W 3 = v then ∏ i, resWeight p (W i) else 0) =
        ∑ h ∈ univ.filter (· ∈ K), ∑ v ∈ univ.filter (· ∈ K), ∑ W : Fin 4 → Mat,
        (if ∑ i, W i = h ∧ x • W 1 + y • W 2 + z • W 3 = v then ∏ i, resWeight p (W i) else 0) := by
      intro x y z
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
    simp_rw [hin]
    rw [hcomm]
    rfl
  rw [step2]
  refine Finset.sum_eq_zero fun h _ => ?_
  have hsplit : ∑ v ∈ univ.filter (· ∈ K), Cpv h v = ∑ v ∈ univ.filter (· ∈ K ⊓ Vsub), Cpv h 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (· ∈ K)) (fun v => InV p v)]
    rw [Finset.sum_eq_zero (s := (univ.filter (· ∈ K)).filter fun v => ¬ InV p v)
      (fun v hv => Cpv_of_not_InV h (Finset.mem_filter.mp hv).2), add_zero, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp [Submodule.mem_inf]; intro _; rfl) fun v hv => ?_
    exact cor69 hp7 hsq h (Finset.mem_filter.mp hv).2.2
  rw [hsplit, Finset.sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (· ∈ K ⊓ Vsub)).card = p ^ Module.finrank (ZMod p) (K ⊓ Vsub : Submodule (ZMod p) Mat) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := (K ⊓ Vsub : Submodule (ZMod p) Mat))
    rw [ZMod.card] at hc
    rw [← hc, Fintype.card_subtype]
  have hpos : Module.finrank (ZMod p) (K ⊓ Vsub : Submodule (ZMod p) Mat) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]; exact hker
  rw [hcard, Nat.cast_pow, ZMod.natCast_self, zero_pow hpos, zero_mul]

/-! ### The statements with Lemma 6.1 discharged -/

/-- **Corollary 6.9.** -/
theorem cor69_final (hp7 : 7 ≤ p) (h : Mat) {v : Mat} (hv : InV p v) : Cpv h v = Cpv h 0 :=
  cor69 hp7 (square_zero (by omega)) h hv

/-- **Corollary 6.9**, `C_p(0, v) = c_p`. -/
theorem cor69_cp_final (hp7 : 7 ≤ p) {v : Mat} (hv : InV p v) : Cpv (0 : Mat) v = cp p :=
  cor69_cp hp7 (square_zero (by omega)) hv

/-- **Corollary 6.10 (a).** -/
theorem cor610a_final (hp7 : 7 ≤ p) {h : Mat} (hh : InV p h) :
    ∑ W : Fin 4 → Mat, (if ∑ i, W i = h ∧ spanDim W = 4 then ∏ i, resWeight p (W i) else 0) = 0 :=
  cor610a hp7 (square_zero (by omega)) hh

/-- **Corollary 6.10 (b).** -/
theorem cor610b_final (hp7 : 7 ≤ p) {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Fintype M]
    [DecidableEq M] (π : Mat →ₗ[ZMod p] M) (hker : LinearMap.ker π ⊓ Vsub ≠ ⊥) : cpPush π = 0 :=
  cor610b hp7 (square_zero (by omega)) π hker

/-- **Rank form of `c_p`**, second form, with Lemma 6.1 discharged. -/
theorem cp_rank_low_final (hodd : p ≠ 2) : cp p = -∑ W : Fin 4 → Mat,
    if ∑ i, W i = 0 ∧ spanDim W ≤ 2 then ∏ i, resWeight p (W i) else 0 :=
  cp_rank_low (square_zero hodd)

end AlonTarsiFourP
