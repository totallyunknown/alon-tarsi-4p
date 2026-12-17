/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.FrobeniusFirstStep

/-!
# `U(α)` modulo `p^(q+2)` for translation invariant `α` (the second step of Lemma 4.4)

The group `(ℤ/p)^2` acts on the `p × p` tables by rotating the rows and the columns. If `α(m)` is invariant under
translation of `m`, the summand `G_n(T) ∏_i α(T_i)` of `U(α)` is invariant. Tables with trivial stabiliser come in
orbits of size `p^2` and contribute a multiple of `p^(q+2)`; the table `dJ` is fixed by everything; every other table
with a nontrivial stabiliser is fixed by exactly one `(1, μ)`, `μ ≠ 0`, and the tables fixed by `(1, μ)` are the
twisted circulants `T_(i, c) = m_(c - μ i)`, with `G_n(T) = G_n(C(m))` and `∏_i α(T_i) = α(m)^p`.

* `exists_sum_of_orbit`: the orbit lemma with values in a commutative ring.
* `uval_mod` : `U(α) = p^(q+2) β + (p - 1) ∑_m G_n(C(m)) α(m)^p + (2 - p) G_n(dJ) α(d𝟏)^p`.
-/

namespace AlonTarsiFourP

open Finset

section OrbitRing

variable {Γ X R : Type*} [AddGroup Γ] [Fintype Γ] [DecidableEq X] [Fintype X] [AddAction Γ X] [CommRing R]

theorem exists_sum_of_orbit (f : X → R) (hf : ∀ (g : Γ) x, f (g +ᵥ x) = f x) (m : ℕ)
    (hm : ∀ x, f x ≠ 0 → m ∣ (orbitF (G := Γ) x).card) : ∃ β : R, ∑ x, f x = (m : R) * β := by
  classical
  suffices h : ∀ S : Finset X, (∀ x ∈ S, orbitF (G := Γ) x ⊆ S) → ∃ β : R, ∑ x ∈ S, f x = (m : R) * β from
    h univ fun _ _ => Finset.subset_univ _
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    have hsub : orbitF (G := Γ) x ⊆ S := hS x hx
    have hxO : x ∈ orbitF (G := Γ) x := mem_orbitF.mpr ⟨0, zero_vadd _ _⟩
    rw [← Finset.sum_sdiff hsub]
    obtain ⟨β1, h1⟩ := ih _ (Finset.sdiff_ssubset hsub ⟨x, hxO⟩) fun y hy => by
      intro z hz
      rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨hS y hy.1 hz, fun hzO => hy.2 ?_⟩
      have h1 : orbitF (G := Γ) z = orbitF (G := Γ) y := orbitF_of_mem hz
      have h2 : orbitF (G := Γ) z = orbitF (G := Γ) x := orbitF_of_mem hzO
      rw [h1] at h2; rw [← h2]; exact mem_orbitF.mpr ⟨0, zero_vadd _ _⟩
    have hconst : ∀ y ∈ orbitF (G := Γ) x, f y = f x := by
      intro y hy; obtain ⟨g, rfl⟩ := mem_orbitF.mp hy; exact hf g x
    rw [h1, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    by_cases h0 : f x = 0
    · exact ⟨β1, by rw [h0, mul_zero, add_zero]⟩
    · obtain ⟨t, ht⟩ := hm x h0
      exact ⟨β1 + t * f x, by rw [ht]; push_cast; ring⟩

end OrbitRing

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

variable (p N) in
/-- The `p × p` tables with entries at most `N`. -/
def Tab : Type := Fin p → Fin p → Fin (N + 1)

instance : Fintype (Tab p N) := inferInstanceAs (Fintype (Fin p → Fin p → Fin (N + 1)))
instance : DecidableEq (Tab p N) := inferInstanceAs (DecidableEq (Fin p → Fin p → Fin (N + 1)))

instance : AddAction (ZMod p × ZMod p) (Tab p N) where
  vadd g f := fun i c => f (shiftFin g.1 i) (shiftFin g.2 c)
  zero_vadd f := by
    change (fun i c => f (shiftFin 0 i) (shiftFin 0 c)) = f
    simp [shiftFin_zero]
  add_vadd g h f := by
    change (fun i c => f (shiftFin (g.1 + h.1) i) (shiftFin (g.2 + h.2) c)) =
      fun i c => f (shiftFin h.1 (shiftFin g.1 i)) (shiftFin h.2 (shiftFin g.2 c))
    rw [add_comm g.1, add_comm g.2, shiftFin_add, shiftFin_add]
    rfl

lemma tab_vadd_apply (g : ZMod p × ZMod p) (f : Tab p N) (i c : Fin p) :
    (g +ᵥ f) i c = f (shiftFin g.1 i) (shiftFin g.2 c) := rfl

lemma tab_fixed_iff (g : ZMod p × ZMod p) (f : Tab p N) :
    g +ᵥ f = f ↔ ∀ i c, f (shiftFin g.1 i) (shiftFin g.2 c) = f i c := by
  constructor
  · intro h i c; exact congrFun (congrFun h i) c
  · intro h; funext i c; exact h i c

lemma const_of_shift_fun {β : Type*} {φ : Fin p → β} {r : ZMod p} (hr : r ≠ 0) (h : ∀ a, φ (shiftFin r a) = φ a)
    (a a' : Fin p) : φ a = φ a' := by
  obtain ⟨n, rfl⟩ := shiftFin_reach hr a a'
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih

lemma sgn_pow_even {n : ℕ} (π : Equiv.Perm (Fin n)) {s : ℕ} (hs : Even s) : AlonTarsiConstants.sgn π ^ s = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
    simp [AlonTarsiConstants.sgn, h, hs.neg_one_pow]

lemma G_submatrix {n s : ℕ} (hs : Even s) (T : Matrix (Fin n) (Fin n) ℕ) (π σ : Equiv.Perm (Fin n)) :
    G s (T.submatrix π σ) = G s T := by
  have h1 : T.submatrix π σ = ((T.submatrix π id).transpose.submatrix σ id).transpose := by
    ext i j; rfl
  rw [h1, G_transpose, G_permRows, G_transpose, G_permRows, sgn_pow_even _ hs, sgn_pow_even _ hs, one_mul, one_mul]

/-- The summand of `U(α)`. -/
noncomputable def wT {R : Type*} [CommRing R] (α : (Fin p → ℕ) → R) (f : Tab p N) : R :=
  (G N (tabOfF f) : R) * ∏ i, α (tabOfF f i)

/-- Translation invariance of `α`. -/
def TransInv {R : Type*} (α : (Fin p → ℕ) → R) : Prop := ∀ (m : Fin p → ℕ) (τ : ZMod p), α (fun c => m (shiftFin τ c)) = α m

lemma tabOf_vadd (g : ZMod p × ZMod p) (f : Tab p N) :
    tabOfF (g +ᵥ f) = (tabOfF f).submatrix (shiftFin g.1) (shiftFin g.2) := rfl

lemma wT_vadd {R : Type*} [CommRing R] {α : (Fin p → ℕ) → R} (hα : TransInv α) (hN : Even N)
    (g : ZMod p × ZMod p) (f : Tab p N) : wT α (g +ᵥ f) = wT α f := by
  rw [wT, wT, tabOf_vadd, G_submatrix hN]
  congr 1
  refine (Fintype.prod_equiv (shiftFin g.1) _ _ fun i => ?_)
  exact hα (tabOfF f (shiftFin g.1 i)) g.2

/-! ### Fixed tables -/

section Fixed

variable {d : ℕ}

variable (p) in
/-- The table `dJ`. -/
def dT (d : ℕ) : Tab p (d * p) := fun _ _ => ⟨d, Nat.lt_succ_of_le (Nat.le_mul_of_pos_right d hp.out.pos)⟩

lemma dT_fixed (g : ZMod p × ZMod p) : g +ᵥ dT p d = dT p d := rfl

lemma eq_dT_of_rows {f : Tab p (d * p)} (hreg : IsRegular (d * p) (tabOfF f)) (hrow : ∀ i c, f i c = f i 0) :
    f = dT p d := by
  funext i c
  have hs := hreg.1 i
  simp only [tabOfF, Matrix.of_apply] at hs
  rw [Finset.sum_congr rfl fun c _ => by rw [hrow i c], Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  have : (f i 0 : ℕ) = d := by
    have hp0 := hp.out.pos
    have : p * (f i 0 : ℕ) = p * d := by rw [hs]; ring
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  rw [hrow i c]; exact Fin.ext this

lemma eq_dT_of_cols {f : Tab p (d * p)} (hreg : IsRegular (d * p) (tabOfF f)) (hcol : ∀ i c, f i c = f 0 c) :
    f = dT p d := by
  funext i c
  have hs := hreg.2 c
  simp only [tabOfF, Matrix.of_apply] at hs
  rw [Finset.sum_congr rfl fun i _ => by rw [hcol i c], Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  have : (f 0 c : ℕ) = d := by
    have hp0 := hp.out.pos
    have : p * (f 0 c : ℕ) = p * d := by rw [hs]; ring
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  rw [hcol i c]; exact Fin.ext this

lemma eq_dT_of_fixed_col {f : Tab p (d * p)} (hreg : IsRegular (d * p) (tabOfF f)) {τ : ZMod p} (hτ : τ ≠ 0)
    (hfix : ((0 : ZMod p), τ) +ᵥ f = f) : f = dT p d := by
  refine eq_dT_of_rows hreg fun i c => ?_
  refine const_of_shift_fun (φ := fun c => f i c) hτ (fun a => ?_) c 0
  have := (tab_fixed_iff _ f).mp hfix i a
  simpa [shiftFin_zero] using this

lemma eq_dT_of_fixed_row {f : Tab p (d * p)} (hreg : IsRegular (d * p) (tabOfF f)) {σ : ZMod p} (hσ : σ ≠ 0)
    (hfix : (σ, (0 : ZMod p)) +ᵥ f = f) : f = dT p d := by
  refine eq_dT_of_cols hreg fun i c => ?_
  refine const_of_shift_fun (φ := fun i => f i c) hσ (fun a => ?_) i 0
  have := (tab_fixed_iff _ f).mp hfix a c
  simpa [shiftFin_zero] using this

end Fixed

/-- The twisted circulant `T_(i, c) = m_(c - μ i)`. -/
noncomputable def twist (μ : ZMod p) (m : Fin p → Fin (N + 1)) : Tab p N :=
  fun i c => m (shiftFin (-(ZMod.finEquiv p i * μ)) c)

lemma twist_fixed (μ : ZMod p) (m : Fin p → Fin (N + 1)) : ((1 : ZMod p), μ) +ᵥ twist μ m = twist μ m := by
  funext i c
  rw [tab_vadd_apply]
  simp only [twist]
  congr 1
  rw [← Equiv.Perm.mul_apply, ← shiftFin_add, shiftFin_apply]
  congr 1
  ring

lemma twist_zero_row (μ : ZMod p) (m : Fin p → Fin (N + 1)) : twist μ m 0 = m := by
  funext c; simp [twist, shiftFin_zero]

lemma eq_twist_of_fixed {μ : ZMod p} {f : Tab p N} (hfix : ((1 : ZMod p), μ) +ᵥ f = f) : f = twist μ (f 0) := by
  have key : ∀ n : ℕ, ∀ c, f (shiftFin (n : ZMod p) 0) (shiftFin ((n : ZMod p) * μ) c) = f 0 c := by
    intro n
    induction n with
    | zero => intro c; simp [shiftFin_zero]
    | succ n ih =>
      intro c
      have h1 := (tab_fixed_iff _ f).mp hfix (shiftFin (n : ZMod p) 0) (shiftFin ((n : ZMod p) * μ) c)
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← shiftFin_add, ← shiftFin_add] at h1
      push_cast
      rw [show (1 : ZMod p) + n = n + 1 by ring, show μ + n * μ = (n + 1) * μ by ring] at h1
      rw [h1, ih]
  funext i c
  have := key (ZMod.finEquiv p i).val (shiftFin (-(ZMod.finEquiv p i * μ)) c)
  rw [ZMod.natCast_zmod_val, ← Equiv.Perm.mul_apply, ← shiftFin_add, add_neg_cancel, shiftFin_zero] at this
  have h0 : shiftFin (ZMod.finEquiv p i) 0 = i := by
    apply (ZMod.finEquiv p).injective
    rw [shiftFin_apply, map_zero, zero_add]
  rw [h0] at this
  exact this

lemma twist_injective (μ : ZMod p) : Function.Injective (twist (N := N) μ) := by
  intro m m' h
  rw [← twist_zero_row μ m, ← twist_zero_row μ m', h]

lemma tabOf_twist {μ : ZMod p} (hμ : μ ≠ 0) (m : Fin p → Fin (N + 1)) :
    tabOfF (twist μ m) = (circ fun c => (m c : ℕ)).submatrix (mulFin μ hμ) id := by
  ext i c
  simp only [tabOfF, Matrix.of_apply, twist, Matrix.submatrix_apply, circ, id]
  congr 2
  apply (ZMod.finEquiv p).injective
  rw [shiftFin_apply, map_sub, mulFin_apply]
  ring

lemma wT_twist {R : Type*} [CommRing R] {α : (Fin p → ℕ) → R} (hα : TransInv α) (hN : Even N) {μ : ZMod p}
    (hμ : μ ≠ 0) (m : Fin p → Fin (N + 1)) :
    wT α (twist μ m) = (G N (circ fun c => (m c : ℕ)) : R) * α (fun c => (m c : ℕ)) ^ p := by
  rw [wT, tabOf_twist hμ, G_permRows, sgn_pow_even _ hN, one_mul]
  congr 1
  have hrow : ∀ i, α ((circ fun c => (m c : ℕ)).submatrix (mulFin μ hμ) id i) = α (fun c => (m c : ℕ)) := by
    intro i
    have h := hα (fun c => (m c : ℕ)) (-(ZMod.finEquiv p (mulFin μ hμ i)))
    rw [← h]
    congr 1
    funext c
    simp only [Matrix.submatrix_apply, circ, id]
    congr 2
    apply (ZMod.finEquiv p).injective
    rw [shiftFin_apply, map_sub]
    ring
  rw [Finset.prod_congr rfl fun i _ => hrow i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Assembly -/

section Assembly

variable {d : ℕ}

/-- A nontrivial stabiliser. -/
def NTt (f : Tab p N) : Prop := ∃ g : ZMod p × ZMod p, g ≠ 0 ∧ g +ᵥ f = f

lemma NTt_vadd (g : ZMod p × ZMod p) (f : Tab p N) : NTt (g +ᵥ f) ↔ NTt f := by
  have key : ∀ h : ZMod p × ZMod p, h +ᵥ (g +ᵥ f) = g +ᵥ f ↔ h +ᵥ f = f := by
    intro h
    have hc : h +ᵥ (g +ᵥ f) = g +ᵥ (h +ᵥ f) := by
      rw [← add_vadd, ← add_vadd, add_comm h g]
    rw [hc]
    exact vadd_left_cancel_iff g
  simp only [NTt, key]

lemma tab_nsmul_fixed {g : ZMod p × ZMod p} {f : Tab p N} (h : g +ᵥ f = f) (n : ℕ) : (n • g) +ᵥ f = f := by
  induction n with
  | zero => rw [zero_smul, zero_vadd]
  | succ n ih => rw [succ_nsmul, add_vadd, h, ih]

lemma tab_smul_fixed {g : ZMod p × ZMod p} {f : Tab p N} (h : g +ᵥ f = f) (c : ZMod p) : (c • g) +ᵥ f = f := by
  have : c • g = c.val • g := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [this]; exact tab_nsmul_fixed h _

lemma tab_sub_fixed {g g' : ZMod p × ZMod p} {f : Tab p N} (h : g +ᵥ f = f) (h' : g' +ᵥ f = f) :
    (g - g') +ᵥ f = f := by
  rw [sub_eq_add_neg, add_vadd]
  have : (-g') +ᵥ f = f := by
    conv_lhs => rw [← h']
    rw [neg_vadd_vadd]
  rw [this, h]

open Classical in
lemma card_mu {f : Tab p (d * p)} (hreg : IsRegular (d * p) (tabOfF f)) (hf : f ≠ dT p d) :
    ((univ.erase (0 : ZMod p)).filter fun μ => ((1 : ZMod p), μ) +ᵥ f = f).card = if NTt f then 1 else 0 := by
  classical
  split_ifs with hNT
  · obtain ⟨g, hg0, hg⟩ := hNT
    have h1 : g.1 ≠ 0 := by
      intro h1
      have h2 : g.2 ≠ 0 := fun h2 => hg0 (Prod.ext h1 h2)
      apply hf
      refine eq_dT_of_fixed_col hreg h2 ?_
      rw [show ((0 : ZMod p), g.2) = g from Prod.ext h1.symm rfl]; exact hg
    have h2 : g.2 ≠ 0 := by
      intro h2
      apply hf
      refine eq_dT_of_fixed_row hreg h1 ?_
      rw [show (g.1, (0 : ZMod p)) = g from Prod.ext rfl h2.symm]; exact hg
    rw [Finset.card_eq_one]
    refine ⟨g.1⁻¹ * g.2, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h1) h2, Finset.mem_univ _⟩, ?_⟩
      have := tab_smul_fixed hg (g.1⁻¹)
      rwa [show g.1⁻¹ • g = ((1 : ZMod p), g.1⁻¹ * g.2) from Prod.ext (by simp [inv_mul_cancel₀ h1]) rfl] at this
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      have hfix1 := tab_smul_fixed hg (g.1⁻¹)
      rw [show g.1⁻¹ • g = ((1 : ZMod p), g.1⁻¹ * g.2) from Prod.ext (by simp [inv_mul_cancel₀ h1]) rfl] at hfix1
      by_contra hne
      have hsub := tab_sub_fixed hμ.2 hfix1
      rw [show ((1 : ZMod p), μ) - ((1 : ZMod p), g.1⁻¹ * g.2) = ((0 : ZMod p), μ - g.1⁻¹ * g.2) from
        Prod.ext (sub_self _) rfl] at hsub
      exact hf (eq_dT_of_fixed_col hreg (sub_ne_zero.mpr hne) hsub)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ hfix
    exact hNT ⟨((1 : ZMod p), μ), fun h => one_ne_zero (congrArg Prod.fst h), hfix⟩

lemma prod_vadd {R : Type*} [CommRing R] {α : (Fin p → ℕ) → R} (hα : TransInv α) (g : ZMod p × ZMod p)
    (f : Tab p N) : ∏ i, α (tabOfF (g +ᵥ f) i) = ∏ i, α (tabOfF f i) := by
  rw [tabOf_vadd]
  refine (Fintype.prod_equiv (shiftFin g.1) _ _ fun i => ?_)
  exact hα (tabOfF f (shiftFin g.1 i)) g.2

omit hp in
lemma regular_of_wT {R : Type*} [CommRing R] {α : (Fin p → ℕ) → R} {f : Tab p N} (h : wT α f ≠ 0) :
    IsRegular N (tabOfF f) := by
  by_contra hreg
  apply h
  rw [wT, G_eq_zero_of_not_regular _ hreg, Int.cast_zero, zero_mul]

/-- **`U(α)` modulo `p^(q+2)`.** -/
theorem uval_mod {R : Type*} [CommRing R] (α : (Fin p → ℕ) → R) (hα : TransInv α) (hde : Even d) (hdp : d < p) :
    ∃ β : R, Uval (d * p) p α = (p : R) ^ ((d + 1).choose 2 + 2) * β +
      ((p : R) - 1) * ∑ m : Fin p → Fin (d * p + 1), (G (d * p) (circ fun c => (m c : ℕ)) : R) *
        α (fun c => (m c : ℕ)) ^ p +
      (2 - (p : R)) * ((G (d * p) (constTable p d) : R) * α (fun _ => d) ^ p) := by
  classical
  have hN : Even (d * p) := hde.mul_right p
  rw [Uval_eq_sum]
  change ∃ β : R, ∑ f : Tab p (d * p), wT α f = _
  have hsplit : ∑ f : Tab p (d * p), wT α f = ∑ f : Tab p (d * p), (if NTt f then wT α f else 0) +
      ∑ f : Tab p (d * p), (if NTt f then 0 else wT α f) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  -- the tables with trivial stabiliser
  have hA : ∃ β : R, ∑ f : Tab p (d * p), (if NTt f then 0 else wT α f) = (p : R) ^ ((d + 1).choose 2 + 2) * β := by
    set w' : Tab p (d * p) → R := fun f => if NTt f then 0 else
      ((G (d * p) (tabOfF f) / (p : ℤ) ^ (d + 1).choose 2 : ℤ) : R) * ∏ i, α (tabOfF f i)
    have hw : ∀ f, (if NTt f then 0 else wT α f) = (p : R) ^ (d + 1).choose 2 * w' f := by
      intro f
      simp only [w']
      split_ifs
      · simp
      · rw [wT, ← mul_assoc]
        congr 1
        have := Int.mul_ediv_cancel' (pow_q_dvd_G (p := p) (by omega) (le_of_lt hdp) (tabOfF f))
        conv_lhs => rw [← this]
        push_cast; ring
    obtain ⟨β, hβ⟩ := exists_sum_of_orbit (Γ := ZMod p × ZMod p) w' (fun g f => by
        simp only [w', NTt_vadd, tabOf_vadd, G_submatrix hN]
        rw [← tabOf_vadd, prod_vadd hα]) (p ^ 2) (fun f hf => by
        have hNT : ¬ NTt f := fun h => hf (by simp only [w', h, if_true])
        letI : Fintype (AddAction.orbit (ZMod p × ZMod p) f) := Fintype.ofFinite _
        letI : Fintype (AddAction.stabilizer (ZMod p × ZMod p) f) := Fintype.ofFinite _
        rw [card_orbitF]
        have hos := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (ZMod p × ZMod p) f
        have hst : Fintype.card (AddAction.stabilizer (ZMod p × ZMod p) f) = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨0, fun y => Subtype.ext ?_⟩
          by_contra hy
          exact hNT ⟨y.1, hy, AddAction.mem_stabilizer_iff.mp y.2⟩
        rw [hst, mul_one, Fintype.card_prod, ZMod.card, ← sq] at hos
        rw [hos])
    exact ⟨β, by rw [Finset.sum_congr rfl fun f _ => hw f, ← Finset.mul_sum, hβ]; push_cast; ring⟩
  -- the tables with nontrivial stabiliser
  have hdT : NTt (dT p d) := ⟨((1 : ZMod p), 0), fun h => one_ne_zero (congrArg Prod.fst h), dT_fixed _⟩
  have hpt : ∀ f : Tab p (d * p), (if NTt f then wT α f else 0) = (if f = dT p d then wT α f else 0) +
      ∑ μ ∈ univ.erase (0 : ZMod p), (if f ≠ dT p d ∧ ((1 : ZMod p), μ) +ᵥ f = f then wT α f else 0) := by
    intro f
    by_cases hf : f = dT p d
    · subst hf; simp [hdT]
    · rw [if_neg hf, zero_add]
      by_cases hw : wT α f = 0
      · simp [hw]
      · simp only [hf, ne_eq, not_false_eq_true, true_and]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_mu (regular_of_wT hw) hf]
        split_ifs <;> simp
  have hC : ∀ μ : ZMod p, μ ≠ 0 → ∑ f : Tab p (d * p), (if ((1 : ZMod p), μ) +ᵥ f = f then wT α f else 0) =
      ∑ m : Fin p → Fin (d * p + 1), (G (d * p) (circ fun c => (m c : ℕ)) : R) * α (fun c => (m c : ℕ)) ^ p := by
    intro μ hμ
    rw [← Finset.sum_filter]
    have himg : univ.filter (fun f : Tab p (d * p) => ((1 : ZMod p), μ) +ᵥ f = f) = univ.image (twist μ) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨f 0, (eq_twist_of_fixed h).symm⟩, fun ⟨m, hm⟩ => hm ▸ twist_fixed μ m⟩
    rw [himg, Finset.sum_image fun m _ m' _ h => twist_injective μ h]
    exact Finset.sum_congr rfl fun m _ => wT_twist hα hN hμ m
  have hwd : wT α (dT p d) = (G (d * p) (constTable p d) : R) * α (fun _ => d) ^ p := by
    rw [wT]
    have : tabOfF (dT p d) = constTable p d := by ext i j; rfl
    rw [this]
    congr 1
    change ∏ _i : Fin p, α (fun _ => d) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB : ∑ f : Tab p (d * p), (if NTt f then wT α f else 0) = wT α (dT p d) +
      ((p : R) - 1) * (∑ m : Fin p → Fin (d * p + 1), (G (d * p) (circ fun c => (m c : ℕ)) : R) *
        α (fun c => (m c : ℕ)) ^ p - wT α (dT p d)) := by
    rw [Finset.sum_congr rfl fun f _ => hpt f, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      Finset.sum_comm]
    congr 1
    have hcard : ((univ.erase (0 : ZMod p)).card : R) = (p : R) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    rw [← hC μ hμ0]
    have : ∑ f : Tab p (d * p), (if ((1 : ZMod p), μ) +ᵥ f = f then wT α f else 0) =
        ∑ f : Tab p (d * p), (if f ≠ dT p d ∧ ((1 : ZMod p), μ) +ᵥ f = f then wT α f else 0) + wT α (dT p d) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (dT p d)), ← Finset.sum_erase_add _ _ (Finset.mem_univ (dT p d))]
      rw [if_pos (dT_fixed _)]
      simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun f hf => ?_
      have hne := (Finset.mem_erase.mp hf).1
      simp only [ne_eq, hne, not_false_eq_true, true_and]
    rw [this]; ring
  obtain ⟨β, hβ⟩ := hA
  refine ⟨β, ?_⟩
  rw [hsplit, hB, hβ, hwd]
  ring

end Assembly

end AlonTarsiFourP
