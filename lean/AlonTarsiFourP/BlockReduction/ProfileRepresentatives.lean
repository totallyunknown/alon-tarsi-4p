/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.ProfileInvariance

/-!
# Representatives of the profiles and `F/p^(q+1)` at block circulants

* `Prof p N`: profiles `m : Fin p → Fin (N+1)` with the translation action of `ℤ/p`.
* `ProfReps 𝓜`: `𝓜` is a set of representatives of the nonconstant profiles modulo translation; one exists
  (`exists_profReps`), and `∑_(m nonconstant) φ(m) = p ∑_(m ∈ 𝓜) φ(m)` for invariant `φ` (`sum_nonconst`).
* `kappa_F'`: with `h(m) = G_n(C(m))/p^q` and `η = G_n(dJ)/p^(q+1)`,
  `F'(C(x)) = p β + (p-1) ∑_(m ∈ 𝓜) h(m) a_m(L)^p + η a_(d𝟏)(L)^p`, `F' = F/p^(q+1)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

variable (p N) in
/-- The profiles. -/
abbrev Prof : Type := Fin p → Fin (N + 1)

instance : Fintype (Prof p N) := inferInstanceAs (Fintype (Fin p → Fin (N + 1)))
instance : DecidableEq (Prof p N) := inferInstanceAs (DecidableEq (Fin p → Fin (N + 1)))

instance : AddAction (ZMod p) (Prof p N) where
  vadd τ m := fun c => m (shiftFin τ c)
  zero_vadd m := by
    change (fun c => m (shiftFin 0 c)) = m
    simp [shiftFin_zero]
  add_vadd τ τ' m := by
    change (fun c => m (shiftFin (τ + τ') c)) = fun c => m (shiftFin τ' (shiftFin τ c))
    rw [add_comm τ τ', shiftFin_add]; rfl

lemma prof_vadd_apply (τ : ZMod p) (m : Prof p N) (c : Fin p) : (τ +ᵥ m) c = m (shiftFin τ c) := rfl

/-- A nonconstant profile. -/
def NonC (m : Prof p N) : Prop := ∃ c c', m c ≠ m c'

noncomputable instance : DecidablePred (NonC (p := p) (N := N)) := Classical.decPred _

lemma nonC_vadd (τ : ZMod p) (m : Prof p N) : NonC (τ +ᵥ m) ↔ NonC m := by
  constructor
  · rintro ⟨c, c', h⟩; exact ⟨_, _, h⟩
  · rintro ⟨c, c', h⟩
    refine ⟨shiftFin (-τ) c, shiftFin (-τ) c', ?_⟩
    simp only [prof_vadd_apply]
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← shiftFin_add, add_neg_cancel, shiftFin_zero]
    exact h

lemma eq_zero_of_fixed {m : Prof p N} (hm : NonC m) {τ : ZMod p} (h : τ +ᵥ m = m) : τ = 0 := by
  by_contra hτ
  obtain ⟨c, c', hc⟩ := hm
  exact hc (const_of_shift_fun (φ := m) hτ (fun a => congrFun h a) c c')

/-- `𝓜` is a set of representatives of the nonconstant profiles modulo translation. -/
def ProfReps (𝓜 : Finset (Prof p N)) : Prop :=
  (∀ m ∈ 𝓜, NonC m) ∧ ∀ m : Prof p N, NonC m → ∃! m', m' ∈ 𝓜 ∧ ∃ τ : ZMod p, τ +ᵥ m' = m

theorem exists_profReps : ∃ 𝓜 : Finset (Prof p N), ProfReps 𝓜 := by
  classical
  let _ := AddAction.orbitRel (ZMod p) (Prof p N)
  set rep : Prof p N → Prof p N := fun m => Quotient.out (Quotient.mk (AddAction.orbitRel (ZMod p) (Prof p N)) m)
  have hrep : ∀ m, ∃ τ : ZMod p, τ +ᵥ rep m = m := by
    intro m
    have := Quotient.mk_out (s := AddAction.orbitRel (ZMod p) (Prof p N)) m
    obtain ⟨τ, hτ⟩ := (AddAction.orbitRel_apply.mp (Setoid.symm this))
    exact ⟨τ, hτ⟩
  have hrep_eq : ∀ m m' : Prof p N, (∃ τ : ZMod p, τ +ᵥ m = m') → rep m = rep m' := by
    rintro m m' ⟨τ, rfl⟩
    simp only [rep]
    congr 1
    exact (Quotient.sound (AddAction.orbitRel_apply.mpr ⟨τ, rfl⟩)).symm
  refine ⟨univ.filter fun m => NonC m ∧ rep m = m, fun m hm => (Finset.mem_filter.mp hm).2.1, fun m hm => ?_⟩
  obtain ⟨τ, hτ⟩ := hrep m
  have hrr : rep (rep m) = rep m := hrep_eq _ _ ⟨τ, hτ⟩
  refine ⟨rep m, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nonC_vadd τ (rep m)).mp (by rw [hτ]; exact hm), hrr⟩, τ, hτ⟩, ?_⟩
  rintro m' ⟨hm', τ', hτ'⟩
  have := (Finset.mem_filter.mp hm').2.2
  rw [← this, hrep_eq m' m ⟨τ', hτ'⟩]

theorem sum_nonconst {𝓜 : Finset (Prof p N)} (h𝓜 : ProfReps 𝓜) {R : Type*} [AddCommMonoid R] (φ : Prof p N → R)
    (hφ : ∀ (τ : ZMod p) m, φ (τ +ᵥ m) = φ m) :
    ∑ m ∈ univ.filter (fun m : Prof p N => NonC m), φ m = p • ∑ m ∈ 𝓜, φ m := by
  classical
  have hbij : ∑ x ∈ 𝓜 ×ˢ (univ : Finset (ZMod p)), φ (x.2 +ᵥ x.1) =
      ∑ m ∈ univ.filter (fun m : Prof p N => NonC m), φ m := by
    refine Finset.sum_bij (fun x _ => x.2 +ᵥ x.1) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun m hm => ?_)
      (fun x _ => rfl)
    · rw [Finset.mem_product] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nonC_vadd _ _).mpr (h𝓜.1 _ hx.1)⟩
    · rw [Finset.mem_product] at hx hy
      have hm : NonC (x.2 +ᵥ x.1) := (nonC_vadd _ _).mpr (h𝓜.1 _ hx.1)
      obtain ⟨m0, -, huniq⟩ := h𝓜.2 _ hm
      have e1 : x.1 = m0 := huniq x.1 ⟨hx.1, x.2, rfl⟩
      have e2 : y.1 = m0 := huniq y.1 ⟨hy.1, y.2, hxy.symm⟩
      have h1 : x.1 = y.1 := e1.trans e2.symm
      have h2 : (-y.2 + x.2) +ᵥ x.1 = x.1 := by
        rw [add_vadd, hxy, h1, ← add_vadd, neg_add_cancel, zero_vadd]
      have h3 := eq_zero_of_fixed (h𝓜.1 _ hx.1) h2
      exact Prod.ext h1 (by rw [neg_add_eq_zero] at h3; exact h3.symm)
    · obtain ⟨m', ⟨hm', τ, hτ⟩, -⟩ := h𝓜.2 m (Finset.mem_filter.mp hm).2
      exact ⟨(m', τ), Finset.mem_product.mpr ⟨hm', Finset.mem_univ _⟩, hτ⟩
  rw [← hbij, Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl fun τ _ => hφ τ m, Finset.sum_const, Finset.card_univ, ZMod.card]

/-! ### `F/p^(q+1)` at block circulants over `ℤ` -/

section KappaF

variable {d' : ℕ}

/-- `h(m) = G_n(C(m))/p^q` as an integer. -/
noncomputable def hZ (d' p : ℕ) (m : Prof p ((d' + 1) * p)) : ℤ :=
  G ((d' + 1) * p) (circ fun c => (m c : ℕ)) / (p : ℤ) ^ (d' + 2).choose 2

/-- `η = G_n(dJ)/p^(q+1)` as an integer. -/
noncomputable def etaZ (d' p : ℕ) : ℤ :=
  G ((d' + 1) * p) (constTable p (d' + 1)) / (p : ℤ) ^ ((d' + 2).choose 2 + 1)

lemma G_circ_vadd (hN : Even N) (τ : ZMod p) (m : Prof p N) :
    G N (circ fun c => ((τ +ᵥ m) c : ℕ)) = G N (circ fun c => (m c : ℕ)) := by
  have : (circ fun c => ((τ +ᵥ m) c : ℕ)) = (circ fun c => (m c : ℕ)).submatrix (Equiv.refl _) (shiftFin τ) := by
    ext i j
    simp only [circ, prof_vadd_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    congr 2
    rw [shiftFin_eq_add, shiftFin_eq_add]; abel
  rw [this, G_submatrix hN]

theorem kappa_F' (H : SecHyp d' p) {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜) :
    ∃ β : SeedR d' p, kappa (divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1))) =
      (p : SeedR d' p) * β + ((p : SeedR d' p) - 1) *
        ∑ m ∈ 𝓜, (hZ d' p m : SeedR d' p) * aCoef (Lc d' p) (fun c => (m c : ℕ)) ^ p +
      (etaZ d' p : SeedR d' p) * aCoef (Lc d' p) (fun _ => d' + 1) ^ p := by
  classical
  set q := (d' + 2).choose 2
  set α := aCoef (Lc d' p)
  have hN : Even ((d' + 1) * p) := H.hde.mul_right p
  have hcard : Fintype.card (UB d' p) + p = (d' + 1) * p := by simp [UB]; ring
  have h1 := congrArg kappa (Flow_eq_C_mul H.hd2 H.hde H.hdp)
  rw [kappa_Flow, map_mul, hcard] at h1
  have hC : kappa (C ((p : ℤ) ^ (q + 1)) : MvPolynomial (Vup d' p) ℤ) = ((p : SeedR d' p)) ^ (q + 1) := by
    simp [kappa]
  rw [hC] at h1
  obtain ⟨β, hβ⟩ := uval_mod (p := p) α transInv_aCoef_Lc H.hde (by have := H.hdp; omega)
  rw [hβ] at h1
  -- the sum over the profiles
  have hsum : ∑ m : Fin p → Fin ((d' + 1) * p + 1), (G ((d' + 1) * p) (circ fun c => (m c : ℕ)) : SeedR d' p) * α (fun c => (m c : ℕ)) ^ p =
      (p : SeedR d' p) * ∑ m ∈ 𝓜, (G ((d' + 1) * p) (circ fun c => (m c : ℕ)) : SeedR d' p) * α (fun c => (m c : ℕ)) ^ p +
        (G ((d' + 1) * p) (constTable p (d' + 1)) : SeedR d' p) * α (fun _ => d' + 1) ^ p := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Prof p ((d' + 1) * p))) (fun m => NonC m)
      (fun m : Prof p ((d' + 1) * p) => (G ((d' + 1) * p) (circ fun c => (m c : ℕ)) : SeedR d' p) * α (fun c => (m c : ℕ)) ^ p))
    change ∑ m : Prof p ((d' + 1) * p), _ = _
    rw [← hsplit, sum_nonconst h𝓜 _ (fun τ m => by rw [G_circ_vadd hN]; congr 2; exact
      (transInv_aCoef_Lc (fun c => (m c : ℕ)) τ)), nsmul_eq_mul]
    congr 1
    -- the constant profiles
    have hd : d' + 1 < (d' + 1) * p + 1 := by
      have := hp.out.one_lt; nlinarith
    rw [Finset.sum_eq_single_of_mem (fun _ => (⟨d' + 1, hd⟩ : Fin ((d' + 1) * p + 1)))]
    · rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨c, c', h⟩; exact h rfl
    · intro m hm hne
      have hm' := (Finset.mem_filter.mp hm).2
      have hconst : ∀ c, m c = m 0 := fun c => by
        by_contra h; exact hm' ⟨c, 0, h⟩
      have hm0 : (m 0 : ℕ) ≠ d' + 1 := by
        intro h; apply hne; funext c; rw [hconst c]; exact Fin.ext h
      have hct : (circ fun c => (m c : ℕ)) = constTable p (m 0 : ℕ) := by
        ext i j; simp [circ, constTable, hconst]
      rw [hct, G_eq_zero_of_not_regular, Int.cast_zero, zero_mul]
      intro hreg
      have hs := hreg.1 0
      simp only [constTable, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
      apply hm0
      have : p * (m 0 : ℕ) = p * (d' + 1) := by rw [hs]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  rw [hsum] at h1
  have hG : ∀ m : Prof p ((d' + 1) * p), (G ((d' + 1) * p) (circ fun c => (m c : ℕ)) : SeedR d' p) = (p : SeedR d' p) ^ q * (hZ d' p m : SeedR d' p) := by
    intro m
    have := Int.mul_ediv_cancel' (pow_q_dvd_G (p := p) (d := d' + 1) (by have := H.hdp; omega)
      (by have := H.hdp; omega) (circ fun c => (m c : ℕ)))
    rw [hZ]
    conv_lhs => rw [← this]
    push_cast; ring
  have hE : (G ((d' + 1) * p) (constTable p (d' + 1)) : SeedR d' p) = (p : SeedR d' p) ^ (q + 1) * (etaZ d' p : SeedR d' p) := by
    have := Int.mul_ediv_cancel' (pow_succ_dvd_G_constTable (p := p) H.hd2 H.hde (by have := H.hdp; omega))
    rw [etaZ]
    conv_lhs => rw [← this]
    push_cast; ring
  simp only [hG, hE] at h1
  refine ⟨β, ?_⟩
  have hp0 : ((p : SeedR d' p)) ^ (q + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  refine mul_left_cancel₀ hp0 ?_
  have e : (d' + 1 + 1).choose 2 = q := rfl
  rw [e] at h1
  rw [← h1]
  have hs : ∑ m ∈ 𝓜, (p : SeedR d' p) ^ q * (hZ d' p m : SeedR d' p) * α (fun c => (m c : ℕ)) ^ p =
      (p : SeedR d' p) ^ q * ∑ m ∈ 𝓜, (hZ d' p m : SeedR d' p) * α (fun c => (m c : ℕ)) ^ p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

end KappaF

end AlonTarsiFourP
