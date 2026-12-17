/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.FourColours.RaisingWeights

/-!
# The group algebra with phases (Section 6.2, setting)

Let `𝔄 = 𝔽_p[Y_e, r_u]/(Y_e^p - 1, r_u^p)`, the group algebra of `(ℤ/p)^16` with the nine phases computed modulo
their `p`-th powers.

* `GA p`: the ring `𝔄`, `gaMk`: the projection, `gY e`, `gR u`: the images of the variables.
* `gaAug`: the augmentation `𝔄 → 𝔽_p`, `Y_e ↦ 1`, `r_u ↦ 0`; every element of its kernel has vanishing `p`-th
  power (`pow_p_eq_zero_of_aug`).
* `trPat ν`: the functional `τ ℛ_ν` on polynomials, the sum of the coefficients at the monomials `Y^m r^ν` with all
  `m_e ≡ 0 (mod p)`; for `ν_u < p` it vanishes on the ideal (`trPat_mem_ideal`) and descends to the linear functional
  `gaPatLin : 𝔄 → 𝔽_p`; `gaTR` is the case `ν = b𝟏`, the functional `τ ℛ` of the paper.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The variables `Y_e` (positions) and `r_u` (phases on `𝖴`). -/
abbrev GVar := (Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3)

/-- The relations `Y_e^p - 1` and `r_u^p`. -/
noncomputable def gaIdeal (p : ℕ) : Ideal (MvPolynomial GVar (ZMod p)) :=
  Ideal.span (Set.range (fun e : Fin 4 × Fin 4 => (X (Sum.inl e) : MvPolynomial GVar (ZMod p)) ^ p - 1) ∪
    Set.range (fun u : Fin 3 × Fin 3 => (X (Sum.inr u) : MvPolynomial GVar (ZMod p)) ^ p))

/-- The algebra `𝔄` (a type synonym of the quotient, with a single commutative ring structure). -/
def GA (p : ℕ) := MvPolynomial GVar (ZMod p) ⧸ gaIdeal p

noncomputable instance GA.instCommRing : CommRing (GA p) := Ideal.Quotient.commRing _

noncomputable instance GA.instAlgebra : Algebra (ZMod p) (GA p) := Ideal.Quotient.algebra _

/-- The projection to `𝔄`. -/
noncomputable def gaMk (p : ℕ) : MvPolynomial GVar (ZMod p) →+* GA p := Ideal.Quotient.mk (gaIdeal p)

lemma gaMk_surjective : Function.Surjective (gaMk p) := Ideal.Quotient.mk_surjective

lemma gaMk_eq_zero_iff (F : MvPolynomial GVar (ZMod p)) : gaMk p F = 0 ↔ F ∈ gaIdeal p :=
  Ideal.Quotient.eq_zero_iff_mem

lemma gaMk_eq_iff (F G : MvPolynomial GVar (ZMod p)) : gaMk p F = gaMk p G ↔ F - G ∈ gaIdeal p :=
  Ideal.Quotient.eq

lemma algebraMap_GA (a : ZMod p) : algebraMap (ZMod p) (GA p) a = gaMk p (C a) := rfl

/-- The exponent vectors whose `Y`-part is divisible by `p` and whose phase part is the pattern `ν`. -/
def IsPatExp (p : ℕ) (ν : Fin 3 × Fin 3 → ℕ) (m : GVar →₀ ℕ) : Prop :=
  (∀ e, p ∣ m (Sum.inl e)) ∧ ∀ u, m (Sum.inr u) = ν u

open scoped Classical in
/-- The functional `τ ℛ_ν`: the sum of the coefficients at the exponents `IsPatExp p ν`. For `ν = b𝟏` this is
`τ ℛ` of the paper. -/
noncomputable def trPat (ν : Fin 3 × Fin 3 → ℕ) (F : MvPolynomial GVar (ZMod p)) : ZMod p :=
  ∑ m ∈ F.support, if IsPatExp p ν m then F.coeff m else 0

open scoped Classical in
lemma trPat_eq_sum_of_subset (ν : Fin 3 × Fin 3 → ℕ) (F : MvPolynomial GVar (ZMod p)) {S : Finset (GVar →₀ ℕ)}
    (hS : F.support ⊆ S) : trPat ν F = ∑ m ∈ S, if IsPatExp p ν m then F.coeff m else 0 := by
  rw [trPat]
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [Finsupp.notMem_support_iff.mp hm, ite_self]

/-- `τ ℛ_ν` as a linear map. -/
noncomputable def trPatLin (ν : Fin 3 × Fin 3 → ℕ) : MvPolynomial GVar (ZMod p) →ₗ[ZMod p] ZMod p where
  toFun := trPat ν
  map_add' F G := by
    classical
    rw [trPat_eq_sum_of_subset ν F (Finset.subset_union_left (s₂ := G.support ∪ (F + G).support)),
      trPat_eq_sum_of_subset ν G (show G.support ⊆ F.support ∪ (G.support ∪ (F + G).support) by
        intro x hx; simp [hx]),
      trPat_eq_sum_of_subset ν (F + G) (show (F + G).support ⊆ F.support ∪ (G.support ∪ (F + G).support) by
        intro x hx; simp [hx]), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c F := by
    classical
    rw [trPat_eq_sum_of_subset ν (c • F) (MvPolynomial.support_smul), RingHom.id_apply, smul_eq_mul, trPat,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs <;> simp

lemma trPatLin_apply (ν : Fin 3 × Fin 3 → ℕ) (F : MvPolynomial GVar (ZMod p)) : trPatLin ν F = trPat ν F := rfl

open scoped Classical in
/-- Multiplying by a monomial shifts the coefficients. -/
lemma trPat_mul_monomial (ν : Fin 3 × Fin 3 → ℕ) (F : MvPolynomial GVar (ZMod p)) (s : GVar →₀ ℕ) :
    trPat ν (F * monomial s 1) = ∑ m ∈ F.support, if IsPatExp p ν (m + s) then F.coeff m else 0 := by
  have hsupp : (F * monomial s 1).support ⊆ F.support.image (· + s) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_mul_monomial'] at hm
    split_ifs at hm with h
    · exact Finset.mem_image.mpr ⟨m - s, MvPolynomial.mem_support_iff.mpr (by simpa using hm),
        tsub_add_cancel_of_le h⟩
    · exact absurd rfl hm
  rw [trPat_eq_sum_of_subset _ _ hsupp, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, mul_one]

lemma trPat_mul_Y_pow (ν : Fin 3 × Fin 3 → ℕ) (F : MvPolynomial GVar (ZMod p)) (e : Fin 4 × Fin 4) :
    trPat ν (F * (X (Sum.inl e)) ^ p) = trPat ν F := by
  classical
  rw [X_pow_eq_monomial, trPat_mul_monomial, trPat]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  simp only [IsPatExp, Finsupp.add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e' => ?_, fun u => by simpa using h2 u⟩
    have := h1 e'
    split_ifs at this with h
    · exact (Nat.dvd_add_left (dvd_refl p)).mp this
    · simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun e' => ?_, fun u => by simpa using h2 u⟩
    split_ifs
    · exact dvd_add (h1 e') (dvd_refl p)
    · simpa using h1 e'

lemma trPat_mul_r_pow {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (F : MvPolynomial GVar (ZMod p))
    (u : Fin 3 × Fin 3) : trPat ν (F * (X (Sum.inr u)) ^ p) = 0 := by
  classical
  rw [X_pow_eq_monomial, trPat_mul_monomial]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [if_neg]
  rintro ⟨-, h2⟩
  have := h2 u
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true] at this
  have := hν u
  omega

/-- `τ ℛ_ν` vanishes on the relations. -/
lemma trPat_mem_ideal {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) {F : MvPolynomial GVar (ZMod p)}
    (hF : F ∈ gaIdeal p) : trPat ν F = 0 := by
  have key : ∀ a, trPat ν (a * F) = 0 := by
    induction hF using Submodule.span_induction with
    | mem x hx =>
      intro a
      rcases hx with ⟨e, rfl⟩ | ⟨u, rfl⟩
      · rw [mul_sub, mul_one, ← trPatLin_apply, map_sub, trPatLin_apply, trPatLin_apply, trPat_mul_Y_pow,
          sub_self]
      · exact trPat_mul_r_pow hν a u
    | zero => intro a; rw [mul_zero]; rfl
    | add x y _ _ hx hy =>
      intro a; rw [mul_add, ← trPatLin_apply, map_add, trPatLin_apply, trPatLin_apply, hx, hy, add_zero]
    | smul c x _ hx =>
      intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

/-- `τ ℛ_ν` on `𝔄`, through any representative. -/
noncomputable def gaPat (ν : Fin 3 × Fin 3 → ℕ) (x : GA p) : ZMod p :=
  trPat ν (Function.surjInv gaMk_surjective x)

lemma gaPat_mk {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (F : MvPolynomial GVar (ZMod p)) :
    gaPat ν (gaMk p F) = trPat ν F := by
  rw [gaPat]
  have h := Function.surjInv_eq gaMk_surjective (gaMk p F)
  rw [gaMk_eq_iff] at h
  have := trPat_mem_ideal hν h
  rw [← trPatLin_apply, map_sub, sub_eq_zero] at this
  exact this

/-- `τ ℛ_ν` as a linear functional on `𝔄`. -/
noncomputable def gaPatLin {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) : GA p →ₗ[ZMod p] ZMod p where
  toFun := gaPat ν
  map_add' x y := by
    obtain ⟨F, rfl⟩ := gaMk_surjective x
    obtain ⟨G, rfl⟩ := gaMk_surjective y
    rw [← map_add, gaPat_mk hν, gaPat_mk hν, gaPat_mk hν, ← trPatLin_apply, map_add]; rfl
  map_smul' c x := by
    obtain ⟨F, rfl⟩ := gaMk_surjective x
    have hc : c • gaMk p F = gaMk p (c • F) := by
      rw [Algebra.smul_def, algebraMap_GA, ← map_mul, smul_eq_C_mul]
    rw [RingHom.id_apply, hc, gaPat_mk hν, gaPat_mk hν, ← trPatLin_apply, map_smul]; rfl

lemma gaPatLin_mk {ν : Fin 3 × Fin 3 → ℕ} (hν : ∀ u, ν u < p) (F : MvPolynomial GVar (ZMod p)) :
    gaPatLin hν (gaMk p F) = trPat ν F := gaPat_mk hν F

/-- The pattern `b𝟏` of `ℛ`. -/
def bPat (p : ℕ) : Fin 3 × Fin 3 → ℕ := fun _ => p - 1

lemma bPat_lt : ∀ u, bPat p u < p := fun _ => by have := hp.out.one_lt; simp [bPat]; omega

/-- The functional `τ ℛ` on `𝔄`. -/
noncomputable def gaTR : GA p →ₗ[ZMod p] ZMod p := gaPatLin bPat_lt

/-- The augmentation `Y_e ↦ 1`, `r_u ↦ 0`. -/
noncomputable def gaAug : GA p →+* ZMod p :=
  Ideal.Quotient.lift (R := MvPolynomial GVar (ZMod p)) (gaIdeal p) (MvPolynomial.eval (Sum.elim (fun _ => 1) (fun _ => 0))) (by
    intro F hF
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (Sum.elim (fun _ => (1 : ZMod p)) (fun _ => 0)))
      )).mpr ?_ hF
    rintro x (⟨e, rfl⟩ | ⟨u, rfl⟩)
    · simp
    · simp [zero_pow hp.out.ne_zero])

lemma gaAug_mk (F : MvPolynomial GVar (ZMod p)) :
    gaAug (gaMk p F) = MvPolynomial.eval (Sum.elim (fun _ => 1) (fun _ => 0)) F := rfl

/-- Elements of the augmentation ideal of `𝔄` have vanishing `p`-th power. -/
lemma pow_p_eq_zero_of_aug {x : GA p} (hx : gaAug x = 0) : x ^ p = 0 := by
  obtain ⟨F, rfl⟩ := gaMk_surjective x
  rw [← map_pow, ← expand_zmod]
  have hcomp : (gaMk p).comp (expand p : MvPolynomial GVar (ZMod p) →ₐ[ZMod p] _).toRingHom =
      (algebraMap (ZMod p) (GA p)).comp (MvPolynomial.eval (Sum.elim (fun _ => (1 : ZMod p)) (fun _ => 0))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C, eval_C]
      rfl
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X,
        eval_X]
      rcases v with e | u
      · simp only [Sum.elim_inl, map_one]
        rw [← sub_eq_zero, ← map_one (gaMk p), ← map_sub]
        exact (gaMk_eq_zero_iff _).mpr (Ideal.subset_span (Or.inl ⟨e, rfl⟩))
      · simp only [Sum.elim_inr, map_zero]
        rw [map_pow]
        exact (gaMk_eq_zero_iff _).mpr (Ideal.subset_span (Or.inr ⟨u, rfl⟩))
  have := congr_arg (fun g => g F) hcomp
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this, ← gaAug_mk, hx, map_zero]

end AlonTarsiFourP
