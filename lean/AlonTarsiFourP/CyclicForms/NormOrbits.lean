/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NormCovering

/-!
# The orbit argument for the multiples of `Ψ_j(z)` (Prop. 3.10)

For `n = p^q`, a shift invariant `Q(x)` and the monomial `∏_(i,k) x_(i,k)^(m_k)` with all `m_k < p`, the coefficient of
this monomial in `Q · Ψ_j(z)` is divisible by `p^(q+1)` (`claimA_norm`): write `Ψ_j(z)` as `Ψ̃_j` of the covering with
independent variables `y_(I,k)`, `I ∈ ℤ/(pn)`, and let `ℤ/(pn)` act by the shifts; the action on the monomials of the
fibre is free, since a monomial fixed by the shift by `n` would contain some `x_(i,k)` with an exponent at least `p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Cyclic

variable {N : ℕ} [NeZero N]

lemma val_nsmul_fin (k : ℕ) (g : Fin N) : (k • g).val = (k * g.val) % N := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, add_mul, one_mul]

/-- In `ℤ/p^(e+1)`, every subgroup `≠ 0` contains `p^e`. -/
lemma exists_nsmul_eq_pow {e : ℕ} (hN : N = p ^ (e + 1)) (g : Fin N) (hg : g ≠ 0) :
    ∃ k : ℕ, (k • g).val = p ^ e := by
  have hm0 : g.val ≠ 0 := fun h => hg (Fin.ext (by rw [h]; rfl))
  obtain ⟨v, u, hpu, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.out.one_lt.ne'
  have hgl := g.isLt
  have hve : v ≤ e := by
    have h1 : p ^ v ≤ g.val := by
      rw [hm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun h => hpu (h ▸ dvd_zero p)))
    have h2 : p ^ v < p ^ (e + 1) := lt_of_le_of_lt h1 (hN ▸ hgl)
    have := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 h2
    omega
  have hu : (u : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set t := ((u : ZMod p)⁻¹).val with ht
  have hut : (u * t) % p = 1 := by
    have h1 : ((u * t : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, ht, ZMod.natCast_zmod_val, mul_inv_cancel₀ hu]
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  refine ⟨p ^ (e - v) * t, ?_⟩
  rw [val_nsmul_fin, hm, hN]
  have e1 : p ^ (e - v) * t * (p ^ v * u) = p ^ e * (u * t) := by
    rw [show p ^ e = p ^ (e - v) * p ^ v by rw [← pow_add, Nat.sub_add_cancel hve]]; ring
  rw [e1, pow_succ, Nat.mul_mod_mul_left, hut, mul_one]

end Cyclic

section Inv

variable {n w : ℕ} [NeZero n]

lemma rename_shN_coeff_det (hw : w < n) (k : ℕ) (g : Fin n) :
    rename (shN g) (((Zt n w).det).coeff k) = ((Zt n w).det).coeff k := by
  rw [← nsmul_one_val g]
  induction g.val with
  | zero => rw [zero_nsmul, shN_zero, rename_id]; rfl
  | succ j ih => rw [succ_nsmul, shN_succ, ← rename_rename, ih, rename_shV_coeff_det hw]

lemma totalDeg_monoT (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin (w + 1)) :
    ∑ v, monoT σ g v = n := by
  classical
  rw [monoT]
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  have : ∀ i : Fin n, ∑ v : Fin n × Fin (w + 1), (Finsupp.single (σ i, g i) 1 : Fin n × Fin (w + 1) →₀ ℕ) v = 1 := by
    intro i
    rw [Fintype.sum_eq_single (σ i, g i)]
    · simp
    · intro v hv; rw [Finsupp.single_eq_of_ne hv]
  simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end Inv

section ClaimA

variable {n d : ℕ} [NeZero n]

/-- The variables `x_(i,k)` and `y_(I,k)` of `Q(x) Ψ̃_j(y)`. -/
abbrev VA (n d p : ℕ) := (Fin n × Fin (d + 1)) ⊕ (Fin (p * n) × Fin (d + 1))

/-- `ℤ/(pn) → ℤ/n`. -/
def redN (g : Fin (p * n)) : Fin n := ⟨g.val % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma redN_add (g h : Fin (p * n)) : redN (g + h) = redN g + redN h := by
  apply Fin.ext
  simp only [redN, Fin.val_add]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n p), Nat.add_mod]

lemma redN_zero : redN (n := n) (0 : Fin (p * n)) = 0 := by
  apply Fin.ext; simp [redN]

/-- The shift of all variables. -/
def rotA (g : Fin (p * n)) : VA n d p → VA n d p := Sum.map (shN (redN g)) (shN g)

lemma rotA_injective (g : Fin (p * n)) : Function.Injective (rotA (d := d) g) :=
  Function.Injective.sumMap (shN_injective _) (shN_injective _)

lemma rotA_zero : rotA (n := n) (d := d) (0 : Fin (p * n)) = id := by
  funext v; rcases v with v | v <;> simp [rotA, shN, redN_zero]

lemma rotA_add (g h : Fin (p * n)) : rotA (n := n) (d := d) (g + h) = rotA g ∘ rotA h := by
  funext v; rcases v with v | v <;> simp [rotA, shN, redN_add, add_assoc, add_comm g h, add_comm (redN g)]

/-- The specialisation `x ↦ x`, `y_(I,k) ↦ x_(I mod n, k)`. -/
def specA : VA n d p → Fin n × Fin (d + 1) := Sum.elim id (specY (p := p) (n := n) (d := d))

lemma phiE_symm_fst_val (I : Fin (p * n)) : ((phiE (c := n) (p := p)).symm I).1.val = I.val % n := by
  have h := phiE_val (c := n) ((phiE (c := n) (p := p)).symm I)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((phiE (c := n) (p := p)).symm I).1.isLt]

lemma specA_rotA (g : Fin (p * n)) (v : VA n d p) : specA (rotA g v) = shN (redN g) (specA v) := by
  rcases v with ⟨i, k⟩ | ⟨I, k⟩
  · rfl
  · simp only [rotA, Sum.map_inr, specA, Sum.elim_inr, specY, shN, Prod.mk.injEq, and_true]
    apply Fin.ext
    rw [phiE_symm_fst_val, Fin.val_add, Fin.val_add, phiE_symm_fst_val]
    simp only [redN]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n p), Nat.add_mod]

lemma mapDomain_shN_unpsiT (g : Fin n) (a : Fin (d + 1) →₀ ℕ) :
    Finsupp.mapDomain (shN g) (unpsiT (n := n) a) = unpsiT a := by
  ext v
  have : v = shN g (v.1 - g, v.2) := by simp [shN]
  conv_lhs => rw [this]
  rw [Finsupp.mapDomain_apply_of_injective (shN_injective g)]
  rfl

/-- **The multiples of `Ψ_j(z)`**: their coefficients at `∏ x_(i,k)^(a_k)`, `a_k < p`, are divisible by `p^(q+1)`. -/
theorem claimA_norm {q : ℕ} (hn : n = p ^ q) (hd : d < n) (Q : MvPolynomial (Fin n × Fin (d + 1)) ℤ)
    (hQ : ∀ g, rename (shN g) Q = Q) (a : Fin (d + 1) →₀ ℕ) (ha : ∀ k, a k < p) (j : ℕ) :
    (p : ℤ) ^ (q + 1) ∣ (Q * rename (specY (p := p) (n := n) (d := d)) (((Zt (p * n) d).det).coeff j)).coeff
      (unpsiT a) := by
  classical
  set Ψ := ((Zt (p * n) d).det).coeff j with hΨ
  set P : MvPolynomial (VA n d p) ℤ := rename Sum.inl Q * rename Sum.inr Ψ with hPdef
  have hpn : d < p * n := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left n hp.out.pos)
  have hP : rename (specA (p := p) (n := n) (d := d)) P = Q * rename specY Ψ := by
    rw [hPdef, map_mul, rename_rename, rename_rename,
      show (specA (p := p) (n := n) (d := d) ∘ Sum.inl) = (id : Fin n × Fin (d + 1) → _) from rfl,
      show (specA (p := p) (n := n) (d := d) ∘ Sum.inr) = specY from rfl, rename_id]
    rfl
  have hPinv : ∀ g : Fin (p * n), rename (rotA (d := d) g) P = P := by
    intro g
    rw [hPdef, map_mul, rename_rename, rename_rename]
    have e1 : (rotA (d := d) g ∘ Sum.inl) = Sum.inl ∘ shN (redN g) := rfl
    have e2 : (rotA (d := d) g ∘ Sum.inr) = Sum.inr ∘ shN g := rfl
    rw [e1, e2, ← rename_rename, ← rename_rename, hQ]
    all_goals (try (congr 2; exact rename_shN_coeff_det hpn j g))
  set M := unpsiT (n := n) a with hM
  set F := P.support.filter (fun μ => Finsupp.mapDomain specA μ = M) with hF
  have hcoef : (Q * rename specY Ψ).coeff M = ∑ μ ∈ F, P.coeff μ := by
    rw [← hP, coeff_rename_eq_sum]
    all_goals (try (refine sum_congr ?_ fun _ _ => rfl; ext μ; simp [hF]))
  have hPc : ∀ g μ, P.coeff (Finsupp.mapDomain (rotA (d := d) g) μ) = P.coeff μ := by
    intro g μ
    rw [← coeff_rename_mapDomain _ (rotA_injective g) P μ, hPinv g]
  have hcomp : ∀ g : Fin (p * n), specA ∘ rotA (d := d) g = shN (redN g) ∘ specA :=
    fun g => funext fun v => specA_rotA g v
  have hmem : ∀ g μ, μ ∈ F → Finsupp.mapDomain (rotA (d := d) g) μ ∈ F := by
    intro g μ hμ
    rw [hF, mem_filter] at hμ ⊢
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, hPc]; exact MvPolynomial.mem_support_iff.1 hμ.1
    · rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_comp, hμ.2, hM, mapDomain_shN_unpsiT]
  letI act : AddAction (Fin (p * n)) F :=
    { vadd := fun g μ => ⟨Finsupp.mapDomain (rotA g) μ.1, hmem g μ.1 μ.2⟩
      zero_vadd := fun μ => Subtype.ext (by
        show Finsupp.mapDomain (rotA 0) μ.1 = μ.1
        rw [rotA_zero, Finsupp.mapDomain_id])
      add_vadd := fun g h μ => Subtype.ext (by
        show Finsupp.mapDomain (rotA (g + h)) μ.1 = Finsupp.mapDomain (rotA g) (Finsupp.mapDomain (rotA h) μ.1)
        rw [rotA_add, Finsupp.mapDomain_comp]) }
  let f : F → ℤ := fun μ => P.coeff μ.1
  have hf : ∀ (g : Fin (p * n)) (μ : F), f (g +ᵥ μ) = f μ := fun g μ => hPc g μ.1
  -- freeness
  have hfree : ∀ μ : F, ∀ g : Fin (p * n), g +ᵥ μ = μ → g = 0 := by
    intro μ g hg
    by_contra hg0
    obtain ⟨k, hk⟩ := exists_nsmul_eq_pow (N := p * n) (e := q) (by rw [hn, pow_succ']) g hg0
    have hiter : ∀ k' : ℕ, (k' • g) +ᵥ μ = μ := by
      intro k'
      induction k' with
      | zero => rw [zero_nsmul, zero_vadd]
      | succ k' ih => rw [succ_nsmul, add_vadd, hg, ih]
    set g' := k • g with hg'
    have hfix : g' +ᵥ μ = μ := hiter k
    have hfix' : Finsupp.mapDomain (rotA (d := d) g') μ.1 = μ.1 := congrArg Subtype.val hfix
    have hred : redN g' = 0 := by apply Fin.ext; simp [redN, hk, hn]
    have hper : ∀ I k', μ.1 (Sum.inr (I + g', k')) = μ.1 (Sum.inr (I, k')) := by
      intro I k'
      have := Finsupp.mapDomain_apply_of_injective (rotA_injective (d := d) g') μ.1 (Sum.inr (I, k'))
      rw [hfix'] at this
      exact this
    have hper' : ∀ I k' (b : ℕ), μ.1 (Sum.inr (I + b • g', k')) = μ.1 (Sum.inr (I, k')) := by
      intro I k' b
      induction b with
      | zero => rw [zero_nsmul, add_zero]
      | succ b ih => rw [succ_nsmul, ← add_assoc, hper, ih]
    -- all `y`-exponents vanish
    have hzero : ∀ I k', μ.1 (Sum.inr (I, k')) = 0 := by
      intro I k'
      set x := (phiE (c := n) (p := p)).symm I with hx
      have hIx : I = phiE (x.1, 0) + x.2.val • g' := by
        apply Fin.ext
        rw [Fin.val_add, val_nsmul_fin, hk, phiE_val, ← hn]
        have h1 := phiE_val (c := n) x
        rw [hx, Equiv.apply_symm_apply] at h1
        simp only [Fin.val_zero, mul_zero, add_zero]
        have hx2 : x.2.val * n < p * n := Nat.mul_lt_mul_of_pos_right x.2.isLt (NeZero.pos n)
        rw [Nat.mod_eq_of_lt hx2, mul_comm x.2.val n, ← h1, Nat.mod_eq_of_lt I.isLt]
      have hMv : M (x.1, k') = a k' := rfl
      have hMeq : Finsupp.mapDomain specA μ.1 (x.1, k') = a k' := by
        rw [(mem_filter.1 μ.2).2, hMv]
      rw [mapDomain_apply_sum] at hMeq
      have hsub : (univ : Finset (Fin p)).image (fun b => (Sum.inr (phiE (c := n) (x.1, b), k') : VA n d p)) ⊆
          univ.filter (fun v => specA v = (x.1, k')) := by
        intro v hv
        obtain ⟨b, -, rfl⟩ := mem_image.1 hv
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp [specA, specY]
      have hle := sum_le_sum_of_subset (f := fun v => μ.1 v) hsub
      rw [sum_image (fun b _ b' _ h => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        exact (Prod.ext_iff.1 ((phiE (c := n) (p := p)).injective h.1)).2)] at hle
      have hval : ∀ b : Fin p, μ.1 (Sum.inr (phiE (c := n) (x.1, b), k')) = μ.1 (Sum.inr (phiE (x.1, 0), k')) := by
        intro b
        have : phiE (c := n) (x.1, b) = phiE (x.1, 0) + b.val • g' := by
          apply Fin.ext
          rw [Fin.val_add, val_nsmul_fin, hk, phiE_val, phiE_val, ← hn]
          simp only [Fin.val_zero, mul_zero, add_zero]
          have hb2 : b.val * n < p * n := Nat.mul_lt_mul_of_pos_right b.isLt (NeZero.pos n)
          have hx1 := x.1.isLt
          rw [Nat.mod_eq_of_lt hb2, mul_comm b.val n]
          have : x.1.val + n * b.val < p * n := by
            have := phiE_lt (c := n) (x.1, b); simpa using this
          rw [Nat.mod_eq_of_lt this]
        rw [this, hper']
      simp only [hval, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
      rw [hMeq] at hle
      have h0 : μ.1 (Sum.inr (phiE (x.1, 0), k')) = 0 := by
        by_contra h0
        have := ha k'
        have : p ≤ p * μ.1 (Sum.inr (phiE (x.1, 0), k')) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
        omega
      rw [hIx, hper', h0]
    -- but `μ` contains a monomial of `Ψ̃`
    have hμP := (mem_filter.1 μ.2).1
    obtain ⟨α, hα, ν, hν, hsum⟩ := Finset.mem_add.1 (support_mul _ _ hμP)
    rw [support_rename_of_injective Sum.inr_injective, mem_image] at hν
    obtain ⟨ν', hν', rfl⟩ := hν
    rw [support_rename_of_injective Sum.inl_injective, mem_image] at hα
    obtain ⟨α', -, rfl⟩ := hα
    obtain ⟨σ, g'', -, -, hmono⟩ := exists_of_mem_support_detZt hν'
    have htot := totalDeg_monoT σ g''
    rw [← hmono] at htot
    obtain ⟨v, hv⟩ : ∃ v, ν' v ≠ 0 := by
      by_contra h
      push Not at h
      simp only [h, sum_const_zero] at htot
      exact absurd htot (Nat.mul_pos hp.out.pos (NeZero.pos n)).ne
    apply hv
    have := hzero v.1 v.2
    rw [← hsum, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_notin_range _ _ (by rintro ⟨w, hw⟩; cases hw)] at this
    simpa using this
  -- the orbit sum
  have hstab : ∀ μ : F, AddAction.stabilizer (Fin (p * n)) μ = ⊥ := by
    intro μ
    rw [eq_bot_iff]
    intro g hg
    rw [AddSubgroup.mem_bot]
    exact hfree μ g (AddAction.mem_stabilizer_iff.1 hg)
  have horb := AlonTarsiTwoP.orbit_sums_stabilizer f hf ⊥
  rw [filter_true_of_mem (fun μ _ => hstab μ), AddSubgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_fin] at horb
  rw [hcoef, ← Finset.sum_coe_sort F]
  change (p : ℤ) ^ (q + 1) ∣ ∑ μ : F, f μ
  have hpq : ((p * n : ℕ) : ℤ) = (p : ℤ) ^ (q + 1) := by
    rw [hn]; push_cast; ring
  rw [horb, nsmul_eq_mul, hpq]
  exact dvd_mul_right _ _

end ClaimA

end AlonTarsiFourP
