/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.CovarianceRotation

/-!
# `Φ(κ(𝒢)) = H_s(ψ)` for rotation equivariant `κ`

For an algebra homomorphism `κ` from the polynomials in `Y` that commutes with the rotation (`PhiM_kappa_Gform`):
if `Φ(κ(∏_i Y_(i,i+d))) = ψ_d`, then `Φ(κ(𝒢)) = H_s(ψ_0, ..., ψ_b)`. The tables that are not circulants cancel in
their orbits of length `p` (`AlonTarsiTwoP.orbit_sums_pGroup`), and for a circulant `C(v)` one has
`Y^(C(v)) = ∏_d (∏_i Y_(i,i+d))^(v_d)`, `C(v)! = (v!)^p ≡ v!` and `g_(C(v)) = h_s(v)`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff sgn)

variable {p : ℕ} [hp : Fact p.Prime]

section Invariance

lemma tableFactorial_permCols {n : ℕ} (T : Matrix (Fin n) (Fin n) ℕ) (π : Equiv.Perm (Fin n)) :
    tableFactorial (T.submatrix id π) = tableFactorial T := by
  unfold tableFactorial
  exact prod_congr rfl fun i _ => Equiv.prod_comp π (fun j => (T i j)!)

lemma G_rot {n : ℕ} (s : ℕ) (T : Matrix (Fin n) (Fin n) ℕ) (π : Equiv.Perm (Fin n)) :
    G s (T.submatrix π π) = G s T := by
  have h1 : T.submatrix π π = (T.submatrix π id).submatrix id π := rfl
  rw [h1, G, tableFactorial_permCols, tableFactorial_permRows, AlonTarsiConstants.detCoeff_permCols,
    AlonTarsiConstants.detCoeff_permRows, G]
  have hs : sgn π * sgn π = 1 := by
    simp only [sgn, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc (tableFactorial T : ℤ) * (sgn π ^ s * (sgn π ^ s * detCoeff s T))
      = (tableFactorial T : ℤ) * ((sgn π * sgn π) ^ s * detCoeff s T) := by ring
    _ = _ := by rw [hs, one_pow, one_mul]

end Invariance

/-! ## The rotation of the reduced exponents -/

section RotExp

lemma rotY_add (g h : Fin p) : rotY (g + h) = rotY g ∘ rotY h := by
  funext w; simp only [rotY, Function.comp_apply]; ext <;> simp only <;> abel

lemma rotY_zero : rotY (0 : Fin p) = id := by funext w; simp [rotY]

lemma rotY_bijective (g : Fin p) : Function.Bijective (rotY g) :=
  ⟨fun a b h => by
    simp only [rotY, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2),
   fun w => ⟨(w.1 - g, w.2 - g), by simp [rotY]⟩⟩

lemma mapDomain_rotY_apply (g : Fin p) (N : Fin p × Fin p →₀ ℕ) (w : Fin p × Fin p) :
    Finsupp.mapDomain (rotY g) N w = N (w.1 - g, w.2 - g) := by
  have : w = rotY g (w.1 - g, w.2 - g) := by simp [rotY]
  conv_lhs => rw [this]
  rw [Finsupp.mapDomain_apply_of_injective (rotY_bijective g).1]

lemma mapDomain_rotY_mem {g : Fin p} {N : Fin p × Fin p →₀ ℕ} (hN : N ∈ redExps p) :
    Finsupp.mapDomain (rotY g) N ∈ redExps p :=
  mem_redExps.2 fun w => by rw [mapDomain_rotY_apply]; exact mem_redExps.1 hN _

lemma gN_rot (s : ℕ) (g : Fin p) (N : Fin p × Fin p →₀ ℕ) :
    gN p s (Finsupp.mapDomain (rotY g) N) = gN p s N := by
  have : tabOf (Finsupp.mapDomain (rotY g) N) = (tabOf N).submatrix (Equiv.subRight g) (Equiv.subRight g) := by
    ext i j; simp [tabOf, mapDomain_rotY_apply]
  rw [gN, gN, this, G_rot]

lemma prod_factorial_rot (g : Fin p) (N : Fin p × Fin p →₀ ℕ) :
    ∏ w, ((Finsupp.mapDomain (rotY g) N w)! : ZMod p) = ∏ w, ((N w)! : ZMod p) := by
  simp only [mapDomain_rotY_apply]
  exact Fintype.prod_equiv ((Equiv.subRight g).prodCongr (Equiv.subRight g)) _ _ fun w => rfl

end RotExp

/-! ## The orbit argument -/

section Kappa

/-- The diagonal product `∏_i Y_(i,i+d)`. -/
noncomputable def Qd (d : Fin p) : MvPolynomial (Fin p × Fin p) (ZMod p) := ∏ i : Fin p, X (i, i + d)

lemma rename_Qd (g d : Fin p) : rename (rotY g) (Qd d) = Qd d := by
  rw [Qd, map_prod]
  simp only [rename_X, rotY]
  exact Fintype.prod_equiv (Equiv.addRight g) _ _ fun i => by simp [add_right_comm]

lemma PhiM_one : PhiM (1 : MvPolynomial (Vt p) (ZMod p)) = 1 := by
  classical
  ext μ
  rw [coeff_PhiM, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
  by_cases h : μ = 0
  · rw [if_pos (show 0 = μ from h.symm), if_pos (show (0 : Vt p →₀ ℕ) = unpsi μ by
      rw [h]; ext v; rcases v with w | u <;> simp [unpsi])]
  · rw [if_neg (show ¬ (0 : Vt p →₀ ℕ) = unpsi μ from fun h0 => h (by
      rw [← psiE_unpsi μ, ← h0]; ext v; rcases v with d | u <;> simp [psiE])),
      if_neg (show ¬ (0 : Fin p ⊕ Unit →₀ ℕ) = μ from fun h' => h h'.symm)]

lemma PhiM_pow {F : MvPolynomial (Vt p) (ZMod p)} (hF : InvR F) (n : ℕ) : PhiM (F ^ n) = PhiM F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, PhiM_one]
  | succ n ih => rw [pow_succ, PhiM_mul (hF.pow n).invC hF.invC, ih, pow_succ]

lemma PhiM_prod_pow (F : Fin p → MvPolynomial (Vt p) (ZMod p)) (hF : ∀ d, InvR (F d)) (v : Fin p → ℕ) :
    PhiM (∏ d, F d ^ v d) = ∏ d, PhiM (F d) ^ v d := by
  classical
  have : ∀ s : Finset (Fin p), PhiM (∏ d ∈ s, F d ^ v d) = ∏ d ∈ s, PhiM (F d) ^ v d := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, prod_empty, PhiM_one]
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, PhiM_mul ((hF a).pow _).invC
        (invR_prod s _ fun d _ => (hF d).pow _).invC, PhiM_pow (hF a), ih]
  exact this univ

lemma fixed_eq_circ {N : Fin p × Fin p →₀ ℕ} (hfix : ∀ g : Fin p, Finsupp.mapDomain (rotY g) N = N) :
    N = expOf (circ fun d => N (0, d)) := by
  ext w
  have := congrArg (fun f : Fin p × Fin p →₀ ℕ => f w) (hfix w.1)
  simp only [mapDomain_rotY_apply, sub_self] at this
  simp only [AlonTarsiConstants.expOf_apply, circ]
  exact this.symm

lemma monomial_circ (v : Fin p → ℕ) :
    monomial (expOf (circ v)) (1 : ZMod p) = ∏ d, Qd d ^ v d := by
  classical
  simp only [Qd, ← prod_pow, X_pow_eq_monomial]
  rw [← Fintype.prod_prod_type', ← monomial_sum_one]
  congr 2
  refine Finsupp.ext fun (w : Fin p × Fin p) => ?_
  rw [Finsupp.finsetSum_apply]
  simp only [AlonTarsiConstants.expOf_apply, circ, Finsupp.single_apply]
  rw [sum_eq_single (w.2 - w.1, w.1)]
  · rw [if_pos (by ext <;> simp)]
  · rintro ⟨a, b⟩ _ hne
    rw [if_neg]
    intro h
    apply hne
    rw [← h]
    ext <;> simp
  · simp

lemma hcoef_eq_zero {s : ℕ} {v : Fin p → ℕ} (hv : ∑ d, v d ≠ s) : hcoef p s v = 0 := by
  have : AlonTarsiConstants.detCoeff s (circ v) = 0 := by
    by_contra h
    have := AlonTarsiConstants.coeff_detX_pow_rowSum h 0
    simp only [AlonTarsiConstants.expOf_apply, circ, sub_zero] at this
    exact hv this
  rw [hcoef, G, this, mul_zero, Int.zero_ediv, Int.cast_zero]

lemma prod_factorial_circ (v : Fin p → ℕ) :
    ∏ w, ((expOf (circ v) w)! : ZMod p) = ∏ d, ((v d)! : ZMod p) := by
  rw [Fintype.prod_prod_type]
  simp only [AlonTarsiConstants.expOf_apply, circ]
  have : ∀ i : Fin p, ∏ j, ((v (j - i))! : ZMod p) = ∏ d, ((v d)! : ZMod p) := fun i =>
    Fintype.prod_equiv (Equiv.subRight i) _ _ fun j => rfl
  simp only [this, prod_const, card_univ, Fintype.card_fin, ZMod.pow_card]

variable (κ : MvPolynomial (Fin p × Fin p) (ZMod p) →ₐ[ZMod p] MvPolynomial (Vt p) (ZMod p))

/-- **`Φ(κ(𝒢)) = H_s(ψ)`** for a rotation equivariant `κ` with `Φ(κ(∏_i Y_(i,i+d))) = ψ_d`. -/
theorem PhiM_kappa_Gform (hκ : ∀ g F, κ (rename (rotY g) F) = rename (rotV g) (κ F)) (s : ℕ)
    (ψ : Fin p → MvPolynomial (Fin p ⊕ Unit) (ZMod p)) (hψ : ∀ d, PhiM (κ (Qd d)) = ψ d) :
    PhiM (κ (Gform p s)) = aeval ψ (H p s) := by
  classical
  set cN : (Fin p × Fin p →₀ ℕ) → ZMod p := fun N => gN p s N * (∏ w, ((N w)! : ZMod p))⁻¹ with hcN
  have hL : PhiM (κ (Gform p s)) = ∑ N ∈ redExps p, C (cN N) * PhiM (κ (monomial N 1)) := by
    rw [Gform, map_sum, PhiM_sum]
    refine sum_congr rfl fun N _ => ?_
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, PhiM_C_mul]
  -- the orbit argument
  let U := redExps p
  let act : AddAction (Fin p) U :=
    { vadd := fun g N => ⟨Finsupp.mapDomain (rotY g) N.1, mapDomain_rotY_mem N.2⟩
      zero_vadd := fun N => Subtype.ext (by
        change Finsupp.mapDomain (rotY 0) N.1 = N.1
        rw [rotY_zero, Finsupp.mapDomain_id])
      add_vadd := fun g h N => Subtype.ext (by
        change Finsupp.mapDomain (rotY (g + h)) N.1 = Finsupp.mapDomain (rotY g) (Finsupp.mapDomain (rotY h) N.1)
        rw [rotY_add, Finsupp.mapDomain_comp]) }
  let f : U → MvPolynomial (Fin p ⊕ Unit) (ZMod p) := fun N => C (cN N.1) * PhiM (κ (monomial N.1 1))
  have hf : ∀ (g : Fin p) (N : U), f (g +ᵥ N) = f N := by
    intro g N
    change C (cN (Finsupp.mapDomain (rotY g) N.1)) * PhiM (κ (monomial (Finsupp.mapDomain (rotY g) N.1) 1)) = _
    rw [hcN]
    simp only
    rw [gN_rot, prod_factorial_rot, ← rename_monomial, hκ, PhiM_rename_rotV]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := 1) (by simp)
  have hp0 : ((p : ℕ) : MvPolynomial (Fin p ⊕ Unit) (ZMod p)) = 0 := by
    rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin p ⊕ Unit) (ZMod p)), ZMod.natCast_self, map_zero]
  rw [hp0, zero_mul, sub_eq_zero] at hy
  have h1 : ∑ N ∈ redExps p, C (cN N) * PhiM (κ (monomial N 1)) = ∑ N : U, f N :=
    (Finset.sum_coe_sort U (fun N => C (cN N) * PhiM (κ (monomial N 1)))).symm
  rw [hL, h1, hy]
  -- the fixed points are the circulants
  have hinvQ : ∀ d, InvR (κ (Qd d)) := fun d g => by rw [← hκ, rename_Qd]
  have hcirc_mem : ∀ v ∈ Fintype.piFinset (fun _ : Fin p => range p), expOf (circ v) ∈ U := by
    intro v hv
    exact mem_redExps.2 fun w => by
      simp only [AlonTarsiConstants.expOf_apply, circ]
      exact mem_range.1 (Fintype.mem_piFinset.1 hv _)
  have hfixval : ∀ v ∈ Fintype.piFinset (fun _ : Fin p => range p),
      C (cN (expOf (circ v))) * PhiM (κ (monomial (expOf (circ v)) 1)) =
        C (hcoef p s v * (∏ d, ((v d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ v d := by
    intro v _
    rw [hcN]
    simp only
    rw [prod_factorial_circ, monomial_circ, map_prod]
    simp only [map_pow]
    rw [PhiM_prod_pow _ hinvQ]
    simp only [hψ]
    rfl
  have h0mem : (0 : Fin p × Fin p →₀ ℕ) ∈ U := mem_redExps.2 fun w => by
    show (0 : Fin p × Fin p →₀ ℕ) w < p
    simp [hp.out.pos]
  have hfix : ∑ N ∈ univ.filter (fun N : U => ∀ g : Fin p, g +ᵥ N = N), f N =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin p => range p),
        C (hcoef p s v * (∏ d, ((v d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ v d := by
    refine Finset.sum_nbij' (fun N => fun d => N.1 (0, d))
      (fun v => if h : expOf (circ v) ∈ U then ⟨_, h⟩ else ⟨0, h0mem⟩) ?_ ?_ ?_ ?_ ?_
    · intro N _
      exact Fintype.mem_piFinset.2 fun d => mem_range.2 (mem_redExps.1 N.2 _)
    · intro v hv
      rw [mem_filter, dif_pos (hcirc_mem v hv)]
      refine ⟨mem_univ _, fun g => Subtype.ext ?_⟩
      change Finsupp.mapDomain (rotY g) (expOf (circ v)) = expOf (circ v)
      ext w
      simp only [mapDomain_rotY_apply, AlonTarsiConstants.expOf_apply, circ]
      congr 1; abel
    · intro N hN
      have hfx : ∀ g : Fin p, Finsupp.mapDomain (rotY g) N.1 = N.1 := fun g =>
        congrArg Subtype.val ((mem_filter.1 hN).2 g)
      have hN' := fixed_eq_circ hfx
      rw [dif_pos (by rw [← hN']; exact N.2)]
      exact Subtype.ext hN'.symm
    · intro v hv
      simp only [dif_pos (hcirc_mem v hv)]
      funext d
      simp [AlonTarsiConstants.expOf_apply, circ]
    · intro N hN
      have hfx : ∀ g : Fin p, Finsupp.mapDomain (rotY g) N.1 = N.1 := fun g =>
        congrArg Subtype.val ((mem_filter.1 hN).2 g)
      have hN' := fixed_eq_circ hfx
      change C (cN N.1) * PhiM (κ (monomial N.1 1)) = _
      rw [← hfixval _ (Fintype.mem_piFinset.2 fun d => mem_range.2 (mem_redExps.1 N.2 _)), ← hN']
  rw [hfix]
  -- the right side
  rw [H, map_sum]
  have hR : ∀ m ∈ profiles p s, aeval ψ (C (hcoef p s m) * divMonomial m) =
      C (hcoef p s m * (∏ d, ((m d)! : ZMod p))⁻¹) * ∏ d, ψ d ^ m d := by
    intro m _
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, divMonomial, aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp), map_mul]
    simp only [toExp_apply]
    ring
  rw [sum_congr rfl hR, profiles, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · rw [hcoef_eq_zero hv, zero_mul, map_zero, zero_mul]

end Kappa

end AlonTarsiFourP
