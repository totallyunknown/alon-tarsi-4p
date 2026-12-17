/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.SeveralBlocksSpecialise

/-!
# The orbit argument for the upper block rows (Lemma 3.8)

The simultaneous rotation of all rows and columns inside the blocks (`rotR`) fixes `det Z` and is compatible with the
specialisation `specV`. For the exponent `N₀` of a block circulant table, the specialised coefficient at
`μ = specV(N₀)` is a sum over the fibre of `μ`; the nonfixed exponents of the fibre come in orbits of length `p`,
and `N₀` is the only fixed one (`orbit38`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

section Rot

/-- The rotation inside the blocks. -/
def rotR (g : Fin p) : Row38 κ' p → Row38 κ' p
  | Sum.inl (u, i) => Sum.inl (u, i + g)
  | Sum.inr (t, a) => Sum.inr (t, a + g)

@[simp] lemma rotR_inl (g : Fin p) (u : κ') (i : Fin p) : rotR g (Sum.inl (u, i)) = Sum.inl (u, i + g) := rfl
@[simp] lemma rotR_inr (g : Fin p) (t : Unit) (a : Fin p) :
    rotR (κ' := κ') g (Sum.inr (t, a)) = Sum.inr (t, a + g) := rfl

@[simp] lemma specV_inl (u : κ') (i : Fin p) (c : Row38 κ' p) :
    specV (Sum.inl (u, i), c) = Sum.inr ((u, (eqR c).1), (eqR c).2 - i) := rfl
@[simp] lemma specV_inr (t : Unit) (a : Fin p) (c : Row38 κ' p) :
    specV (Sum.inr (t, a), c) = Sum.inl (a, eqR c) := rfl

lemma rotR_rotR (g h : Fin p) (r : Row38 κ' p) : rotR g (rotR h r) = rotR (h + g) r := by
  rcases r with ⟨u, i⟩ | ⟨t, a⟩ <;> simp [rotR, add_assoc]

lemma rotR_zero (r : Row38 κ' p) : rotR 0 r = r := by
  rcases r with ⟨u, i⟩ | ⟨t, a⟩ <;> simp [rotR]

/-- The rotation as an equivalence. -/
def rotREquiv (g : Fin p) : Row38 κ' p ≃ Row38 κ' p where
  toFun := rotR g
  invFun := rotR (-g)
  left_inv r := by rw [rotR_rotR, add_neg_cancel, rotR_zero]
  right_inv r := by rw [rotR_rotR, neg_add_cancel, rotR_zero]

lemma eqR_rotR (g : Fin p) (r : Row38 κ' p) : eqR (rotR g r) = ((eqR r).1, (eqR r).2 + g) := by
  rcases r with ⟨u, i⟩ | ⟨⟨⟩, a⟩ <;> rfl

/-- The rotation of the pairs of indices. -/
def rotRR (g : Fin p) : Row38 κ' p × Row38 κ' p → Row38 κ' p × Row38 κ' p := Prod.map (rotR g) (rotR g)

lemma rotRR_injective (g : Fin p) : Function.Injective (rotRR (κ' := κ') g) :=
  Function.Injective.prodMap (rotREquiv g).injective (rotREquiv g).injective

lemma rotRR_rotRR (g h : Fin p) : rotRR (κ' := κ') g ∘ rotRR h = rotRR (h + g) := by
  funext x; rcases x with ⟨r, c⟩; simp only [Function.comp_apply, rotRR, Prod.map_apply, rotR_rotR]

lemma rotRR_zero : rotRR (κ' := κ') (0 : Fin p) = id := by
  funext x; rcases x with ⟨r, c⟩; simp only [rotRR, Prod.map_apply, rotR_zero, id]

lemma specV_rotRR (g : Fin p) (x : Row38 κ' p × Row38 κ' p) :
    specV (rotRR g x) = GrotV g (specV x) := by
  rcases x with ⟨⟨u, i⟩ | ⟨⟨⟩, a⟩, c⟩
  · simp only [rotRR, Prod.map_apply, rotR_inl, specV_inl, eqR_rotR, GrotV]
    congr 2; abel
  · simp only [rotRR, Prod.map_apply, rotR_inr, specV_inr, eqR_rotR, GrotV]

lemma rename_rotRR_det (g : Fin p) : rename (rotRR (κ' := κ') g) (Zgen κ' p).det = (Zgen κ' p).det := by
  rw [AlgHom.map_det]
  have : (rename (rotRR (κ' := κ') g)).mapMatrix (Zgen κ' p) =
      (Zgen κ' p).submatrix (rotREquiv g) (rotREquiv g) := by
    refine Matrix.ext fun r c => ?_
    simp [rotRR, rotREquiv, Matrix.mvPolynomialX_apply]
  rw [this, Matrix.det_submatrix_equiv_self]

lemma coeff_rotRR (g : Fin p) (s : ℕ) (N : Row38 κ' p × Row38 κ' p →₀ ℕ) :
    ((Zgen κ' p).det ^ s).coeff (Finsupp.mapDomain (rotRR g) N) = ((Zgen κ' p).det ^ s).coeff N := by
  rw [← coeff_rename_mapDomain (rotRR g) (rotRR_injective g) ((Zgen κ' p).det ^ s) N, map_pow, rename_rotRR_det]

end Rot

section Fibre

variable {α β : Type*} [DecidableEq β]

lemma mapDomain_apply_sum [Fintype α] (f : α → β) (N : α →₀ ℕ) (y : β) :
    Finsupp.mapDomain f N y = ∑ a ∈ univ.filter (fun a => f a = y), N a := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finset_sum_apply, sum_filter]
  rw [sum_subset (subset_univ N.support)]
  · refine sum_congr rfl fun a _ => ?_
    rw [Finsupp.single_apply]
  · intro a _ ha
    rw [Finsupp.notMem_support_iff.1 ha, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]

lemma coeff_rename_eq_sum {R : Type*} [CommSemiring R] [DecidableEq α] (f : α → β) (P : MvPolynomial α R)
    (μ : β →₀ ℕ) :
    (rename f P).coeff μ = ∑ N ∈ P.support.filter (fun N => Finsupp.mapDomain f N = μ), P.coeff N := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, sum_filter]
  refine sum_congr rfl fun N _ => ?_
  rw [rename_monomial, coeff_monomial]

end Fibre

section Orbit

/-- The exponent of the block circulant table with seeds `m`. -/
noncomputable def tab38 (m : K38 κ' → K38 κ' → Fin p → ℕ) : Row38 κ' p × Row38 κ' p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => m (eqR x.1).1 (eqR x.2).1 ((eqR x.2).2 - (eqR x.1).2)

lemma tab38_apply (m : K38 κ' → K38 κ' → Fin p → ℕ) (x : Row38 κ' p × Row38 κ' p) :
    tab38 m x = m (eqR x.1).1 (eqR x.2).1 ((eqR x.2).2 - (eqR x.1).2) := rfl

lemma rotRR_neg (g : Fin p) (x : Row38 κ' p × Row38 κ' p) : rotRR g (rotRR (-g) x) = x := by
  rw [← Function.comp_apply (f := rotRR g), rotRR_rotRR, neg_add_cancel, rotRR_zero, id]

lemma apply_rotRR_of_fixed {N : Row38 κ' p × Row38 κ' p →₀ ℕ} (g : Fin p)
    (hN : Finsupp.mapDomain (rotRR g) N = N) (x : Row38 κ' p × Row38 κ' p) : N (rotRR g x) = N x := by
  conv_lhs => rw [← hN]
  exact Finsupp.mapDomain_apply_of_injective (rotRR_injective g) _ _

lemma mapDomain_rotRR_tab38 (g : Fin p) (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    Finsupp.mapDomain (rotRR g) (tab38 m) = tab38 m := by
  ext x
  conv_lhs => rw [← rotRR_neg g x]
  rw [Finsupp.mapDomain_apply_of_injective (rotRR_injective g)]
  rcases x with ⟨r, c⟩
  simp only [tab38_apply, rotRR, Prod.map_apply, eqR_rotR]
  congr 1; abel

lemma eqR_symm_rotR (g : Fin p) (x : K38 κ' × Fin p) :
    rotR g (eqR.symm x) = eqR.symm (x.1, x.2 + g) := by
  apply eqR.injective
  rw [eqR_rotR, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma mapDomain_specV_inl (N : Row38 κ' p × Row38 κ' p →₀ ℕ) (a : Fin p) (x : K38 κ' × Fin p) :
    Finsupp.mapDomain specV N (Sum.inl (a, x)) = N (Sum.inr ((), a), eqR.symm x) := by
  classical
  rw [mapDomain_apply_sum]
  rw [show univ.filter (fun y : Row38 κ' p × Row38 κ' p => specV y = Sum.inl (a, x)) =
      {(Sum.inr ((), a), eqR.symm x)} by
    ext ⟨r, c⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases r with ⟨u, i⟩ | ⟨⟨⟩, a'⟩
    · simp
    · simp only [specV_inr, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, true_and]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [← h, Equiv.symm_apply_apply]⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Equiv.apply_symm_apply _ _⟩]
  rw [sum_singleton]

lemma mapDomain_specV_inr (N : Row38 κ' p × Row38 κ' p →₀ ℕ) (u : κ') (v : K38 κ') (e : Fin p) :
    Finsupp.mapDomain specV N (Sum.inr ((u, v), e)) = ∑ i : Fin p, N (Sum.inl (u, i), eqR.symm (v, e + i)) := by
  classical
  rw [mapDomain_apply_sum, sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h2 : ∀ (t : Unit × Fin p) (c : Row38 κ' p),
      (if specV (Sum.inr t, c) = Sum.inr ((u, v), e) then N (Sum.inr t, c) else 0) = 0 := by
    rintro ⟨⟨⟩, a⟩ c; simp
  simp only [h2, sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single u]
  · refine sum_congr rfl fun i _ => ?_
    rw [← Fintype.sum_equiv eqR.symm (fun x => if specV (Sum.inl (u, i), eqR.symm x) = Sum.inr ((u, v), e) then
      N (Sum.inl (u, i), eqR.symm x) else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_eq_single (v, e + i)]
    · simp
    · intro x hx
      rw [if_neg]
      simp only [specV_inl, Equiv.apply_symm_apply, Sum.inr.injEq, Prod.mk.injEq, true_and]
      rintro ⟨h1, h2⟩
      exact hx (Prod.ext h1 (by rw [← h2]; abel))
  · intro u' hu
    refine sum_eq_zero fun i _ => sum_eq_zero fun c _ => ?_
    rw [if_neg]
    simp only [specV_inl, Sum.inr.injEq, Prod.mk.injEq]
    exact fun h => hu h.1.1

lemma mapDomain_specV_tab38_inr (m : K38 κ' → K38 κ' → Fin p → ℕ) (u : κ') (v : K38 κ') (e : Fin p) :
    Finsupp.mapDomain specV (tab38 m) (Sum.inr ((u, v), e)) = p * m (Sum.inl u) v e := by
  rw [mapDomain_specV_inr]
  simp only [tab38_apply, Equiv.apply_symm_apply, eqR_inl, add_sub_cancel_right]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The only fixed exponent** in the fibre of `specV(N₀)` is `N₀`. -/
lemma fixed_eq_tab38 (m : K38 κ' → K38 κ' → Fin p → ℕ) (N : Row38 κ' p × Row38 κ' p →₀ ℕ)
    (hfix : ∀ g, Finsupp.mapDomain (rotRR g) N = N)
    (hμ : Finsupp.mapDomain specV N = Finsupp.mapDomain specV (tab38 m)) : N = tab38 m := by
  have hinv : ∀ g x, N (rotRR g x) = N x := fun g x => apply_rotRR_of_fixed g (hfix g) x
  have h0 : ∀ u v e, N (Sum.inl (u, 0), eqR.symm (v, e)) = m (Sum.inl u) v e := by
    intro u v e
    have h := congrArg (fun f => f (Sum.inr ((u, v), e))) hμ
    rw [mapDomain_specV_tab38_inr, mapDomain_specV_inr] at h
    have hs : ∀ i : Fin p, N (Sum.inl (u, i), eqR.symm (v, e + i)) = N (Sum.inl (u, 0), eqR.symm (v, e)) := by
      intro i
      rw [← hinv i (Sum.inl (u, 0), eqR.symm (v, e))]
      simp only [rotRR, Prod.map_apply, rotR_inl, zero_add, eqR_symm_rotR]
    simp only [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos h
  ext ⟨r, c⟩
  rcases r with ⟨u, i⟩ | ⟨⟨⟩, a⟩
  · have hc : rotR (-i) c = eqR.symm ((eqR c).1, (eqR c).2 + -i) := by
      rw [← eqR_symm_rotR, Equiv.symm_apply_apply]
    have e1 : rotRR i (Sum.inl (u, (0 : Fin p)), rotR (-i) c) = (Sum.inl (u, i), c) := by
      simp only [rotRR, Prod.map_apply, rotR_inl, zero_add, rotR_rotR, neg_add_cancel, rotR_zero]
    conv_lhs => rw [← e1]
    rw [hinv, hc, h0, tab38_apply, eqR_inl]
    congr 1; abel
  · have h := congrArg (fun f => f (Sum.inl (a, eqR c))) hμ
    simp only [mapDomain_specV_inl, Equiv.symm_apply_apply] at h
    exact h

lemma lastS_prod_eq {N N' : Row38 κ' p × Row38 κ' p →₀ ℕ}
    (h : Finsupp.mapDomain specV N = Finsupp.mapDomain specV N') :
    ∏ v ∈ lastS κ' p, ((N v)! : ℤ) = ∏ v ∈ lastS κ' p, ((N' v)! : ℤ) := by
  refine prod_congr rfl fun v hv => ?_
  rcases v with ⟨r, c⟩
  rcases r with ⟨u, i⟩ | ⟨⟨⟩, a⟩
  · simp [lastS] at hv
  · have := congrArg (fun f => f (Sum.inl (a, eqR c))) h
    simp only [mapDomain_specV_inl, Equiv.symm_apply_apply] at this
    rw [this]

/-- **The orbit argument**: the specialised coefficient at `specV(N₀)` is the coefficient at `N₀` modulo
`p^(B(s)+1)`, after the weighting by the last block row. -/
theorem orbit38 {s : ℕ} (hs : s ≤ (p - 1) * p) (m : K38 κ' → K38 κ' → Fin p → ℕ) :
    ((((∏ v ∈ lastS κ' p, ((tab38 m v)! : ℤ)) *
        (rename specV ((Zgen κ' p).det ^ s)).coeff (Finsupp.mapDomain specV (tab38 m))) /
          (p : ℤ) ^ B p p s : ℤ) : ZMod p) =
      ((((∏ v ∈ lastS κ' p, ((tab38 m v)! : ℤ)) * ((Zgen κ' p).det ^ s).coeff (tab38 m)) /
          (p : ℤ) ^ B p p s : ℤ) : ZMod p) := by
  set P := (Zgen κ' p).det ^ s with hP
  set N₀ := tab38 (p := p) m with hN₀
  set μ := Finsupp.mapDomain specV N₀ with hμ
  set E : ℤ := ∏ v ∈ lastS κ' p, ((N₀ v)! : ℤ) with hE
  set F := P.support.filter (fun N => Finsupp.mapDomain specV N = μ) with hF
  set q : (Row38 κ' p × Row38 κ' p →₀ ℕ) → ℤ := fun N => (E * P.coeff N) / (p : ℤ) ^ B p p s with hq
  have hdvdF : ∀ N ∈ F, (p : ℤ) ^ B p p s ∣ E * P.coeff N := by
    intro N hN
    have := dvd_lastRow (p := p) (κ' := κ') hs N
    rwa [lastS_prod_eq (mem_filter.1 hN).2] at this
  have hcomp : ∀ g : Fin p, GrotV (κ := K38 κ') (ι := I38 κ' p) g ∘ specV = specV ∘ rotRR (κ' := κ') g :=
    fun g => funext fun x => (specV_rotRR g x).symm
  have hGμ : ∀ g, Finsupp.mapDomain (GrotV g) μ = μ := by
    intro g
    rw [hμ, ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_comp, mapDomain_rotRR_tab38]
  have hmem : ∀ g N, N ∈ F → Finsupp.mapDomain (rotRR g) N ∈ F := by
    intro g N hN
    rw [hF, mem_filter] at hN ⊢
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, hP, coeff_rotRR]; exact MvPolynomial.mem_support_iff.1 hN.1
    · rw [← Finsupp.mapDomain_comp, ← hcomp, Finsupp.mapDomain_comp, hN.2, hGμ]
  letI act : AddAction (Fin p) F :=
    { vadd := fun g N => ⟨Finsupp.mapDomain (rotRR g) N.1, hmem g N.1 N.2⟩
      zero_vadd := fun N => Subtype.ext (by
        show Finsupp.mapDomain (rotRR 0) N.1 = N.1
        rw [rotRR_zero, Finsupp.mapDomain_id])
      add_vadd := fun g h N => Subtype.ext (by
        show Finsupp.mapDomain (rotRR (g + h)) N.1 = Finsupp.mapDomain (rotRR g) (Finsupp.mapDomain (rotRR h) N.1)
        rw [← Finsupp.mapDomain_comp, rotRR_rotRR, add_comm]) }
  have hf : ∀ (g : Fin p) (N : F), ((q (g +ᵥ N).1 : ℤ) : ZMod p) = (q N.1 : ZMod p) := by
    intro g N
    show ((q (Finsupp.mapDomain (rotRR g) N.1) : ℤ) : ZMod p) = _
    simp only [hq, hP, coeff_rotRR]
  have hpB : ((p : ℤ) ^ B p p s) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hsum : E * (rename specV P).coeff μ = (p : ℤ) ^ B p p s * ∑ N ∈ F, q N := by
    have h1 : (rename specV P).coeff μ = ∑ N ∈ F, P.coeff N := by
      rw [coeff_rename_eq_sum]
      refine sum_congr ?_ fun _ _ => rfl
      ext N; simp [hF]
    rw [h1, mul_sum, mul_sum]
    refine sum_congr rfl fun N hN => ?_
    exact (Int.mul_ediv_cancel' (hdvdF N hN)).symm
  classical
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup (G := Fin p) (fun N : F => ((q N.1 : ℤ) : ZMod p)) hf hp.out (k := 1)
    (by simp)
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hy
  have hfixed : ∑ x ∈ univ.filter (fun x : F => ∀ g : Fin p, g +ᵥ x = x), ((q x.1 : ℤ) : ZMod p) =
      (q N₀ : ZMod p) := by
    by_cases h0 : N₀ ∈ F
    · rw [sum_eq_single ⟨N₀, h0⟩]
      · intro x hx hne
        exfalso; apply hne; apply Subtype.ext
        rw [mem_filter] at hx
        exact fixed_eq_tab38 m x.1 (fun g => congrArg Subtype.val (hx.2 g)) (mem_filter.1 x.2).2
      · intro hn
        exfalso; apply hn
        rw [mem_filter]
        exact ⟨mem_univ _, fun g => Subtype.ext (mapDomain_rotRR_tab38 g m)⟩
    · have hc : P.coeff N₀ = 0 := by
        by_contra hc
        exact h0 (mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hc, rfl⟩)
      rw [show q N₀ = 0 by simp [hq, hc], Int.cast_zero]
      refine sum_eq_zero fun x hx => ?_
      rw [mem_filter] at hx
      exfalso; apply h0
      have := fixed_eq_tab38 m x.1 (fun g => congrArg Subtype.val (hx.2 g)) (mem_filter.1 x.2).2
      rw [hN₀, ← this]; exact x.2
  rw [hsum, Int.mul_ediv_cancel_left _ hpB]
  push_cast
  rw [← Finset.sum_coe_sort F, hy, hfixed]

end Orbit

end AlonTarsiFourP
