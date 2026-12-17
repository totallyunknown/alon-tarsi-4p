/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.Product
import AlonTarsiConstants.Divided
import AlonTarsiFourP.WeightedCoefficients.Transport
import AlonTarsiFourP.CyclicForms.Seeds

/-!
# Covariance of the truncated weighted coefficient form (first step of Lemma 3.1)

Let `Y` be the generic `p × p` matrix, `𝒢(Y) = ∑_T g_T Y^T/T!` the sum over the tables `T` with entries `< p`,
`g_T = G_s(T)/p^B(s) mod p`, and `L = I + t P_c` with the cyclic shift `P_c` (`(YL)_ik = Y_ik + t Y_(i,k-c)`).
For `s ≤ bp` (`claimA`): `𝒢(YL) ≡ (1 + t^p)^s 𝒢(Y)` modulo the monomials with an exponent `≥ p` in `Y`.

## Proof

Over `ℤ`, `det(YL)^s = det(L)^s det(Y)^s` (`sigma_detX`). The weighted divisibility of Proposition 2.2 in the language
of `AlonTarsiConstants.Divided` gives `p^B ∣ N! [Y^N] det(Y)^s`, and `p^(B+1)` for `N` with an entry `≥ p`; the
substitution `Y ↦ YL` keeps these divisibilities (`divided_sigma`, the factorials of the `Y`-variables only). So
modulo `p^(B+1)` only the reduced part of `det(Y)^s` contributes; dividing by `p^B` and reducing modulo `p` gives the
claim, with `det(L) ≡ (1 + t)^p = 1 + t^p` by equation (3.1).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat
open AlonTarsiConstants (detX expOf detCoeff Divided)

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Variables and the substitution -/

/-- The variables `Y_ij` and `t`. -/
abbrev Vt (p : ℕ) := (Fin p × Fin p) ⊕ Unit

/-- The substitution `Y_ik ↦ Y_ik + t Y_(i,k-c)`, i.e. `Y ↦ Y (I + t P_c)`. -/
noncomputable def sigmaV (R : Type*) [CommRing R] (c : Fin p) :
    MvPolynomial (Fin p × Fin p) R →ₐ[R] MvPolynomial (Vt p) R :=
  aeval fun w => X (Sum.inl w) + X (Sum.inr ()) * X (Sum.inl (w.1, w.2 - c))

/-- The `Y`-variables. -/
noncomputable def Ysupp (p : ℕ) : Finset (Vt p) := univ.map Function.Embedding.inl

lemma divided_sigma_gen (c : Fin p) (w : Fin p × Fin p) (n : ℕ) :
    Divided (Ysupp p) (n ! : ℤ) ((X (Sum.inl w) + X (Sum.inr ()) * X (Sum.inl (w.1, w.2 - c)) :
      MvPolynomial (Vt p) ℤ) ^ n) := by
  classical
  rw [add_pow]
  refine Divided.sum _ fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hw : (Sum.inl w : Vt p) ∈ Ysupp p := mem_map_of_mem _ (mem_univ _)
  have hw' : (Sum.inl (w.1, w.2 - c) : Vt p) ∈ Ysupp p := mem_map_of_mem _ (mem_univ _)
  have h1 := (Divided.X_pow hw m).mul ((Divided.one_left (S := Ysupp p) (X (Sum.inr ()) ^ (n - m))).mul
    (Divided.X_pow hw' (n - m)))
  have h2 := h1.C_mul (n.choose m : ℤ)
  rw [mul_pow, ← mul_assoc]
  rw [show (X (Sum.inl w) ^ m * X (Sum.inr ()) ^ (n - m) * X (Sum.inl (w.1, w.2 - c)) ^ (n - m) *
      ((n.choose m : ℕ) : MvPolynomial (Vt p) ℤ)) = C ((n.choose m : ℕ) : ℤ) *
      (X (Sum.inl w) ^ m * (X (Sum.inr ()) ^ (n - m) * X (Sum.inl (w.1, w.2 - c)) ^ (n - m))) by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Vt p) ℤ)]; push_cast; ring]
  refine h2.of_dvd ⟨1, ?_⟩
  rw [one_mul, mul_one, ← Nat.choose_mul_factorial_mul_factorial hmn]
  push_cast; ring

lemma divided_sigma {d : ℤ} {f : MvPolynomial (Fin p × Fin p) ℤ} (hf : Divided univ d f) (c : Fin p) :
    Divided (Ysupp p) d (sigmaV ℤ c f) := by
  classical
  exact Divided.aeval hf _ (divided_sigma_gen c)

/-! ## The reduced and the non-reduced part of `det(Y)^s` -/

section Integer

variable (p) in
/-- The exponents with all entries `< p`. -/
noncomputable def redExps : Finset (Fin p × Fin p →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin p × Fin p => range p).map Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_redExps {N : Fin p × Fin p →₀ ℕ} : N ∈ redExps p ↔ IsReducedExp p N := by
  constructor
  · intro h w
    obtain ⟨a, ha, rfl⟩ := mem_map.1 h
    simpa using (Fintype.mem_piFinset.1 ha) w
  · intro h
    refine mem_map.2 ⟨⇑N, Fintype.mem_piFinset.2 fun w => mem_range.2 (h w), ?_⟩
    simp

/-- The table of an exponent. -/
def tabOf (N : Fin p × Fin p →₀ ℕ) : Matrix (Fin p) (Fin p) ℕ := fun i j => N (i, j)

lemma expOf_tabOf (N : Fin p × Fin p →₀ ℕ) : expOf (tabOf N) = N := by ext w; rfl

lemma G_tabOf (s : ℕ) (N : Fin p × Fin p →₀ ℕ) :
    G s (tabOf N) = (∏ w, ((N w)! : ℤ)) * (detX p ^ s).coeff N := by
  rw [G_eq, AlonTarsiConstants.detCoeff, expOf_tabOf, ← Fintype.prod_prod_type']
  rfl

lemma divided_detX_pow (s : ℕ) : Divided univ ((p : ℤ) ^ B p p s) (detX p ^ s) := fun N => by
  rw [← G_tabOf]; exact pow_B_dvd_G s _

variable (p) in
/-- The reduced part of `det(Y)^s`. -/
noncomputable def fLo (s : ℕ) : MvPolynomial (Fin p × Fin p) ℤ :=
  ∑ N ∈ redExps p, monomial N ((detX p ^ s).coeff N)

lemma coeff_fLo (s : ℕ) (N : Fin p × Fin p →₀ ℕ) :
    (fLo p s).coeff N = if N ∈ redExps p then (detX p ^ s).coeff N else 0 := by
  classical
  rw [fLo, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']

lemma g_p_eq_zero {s : ℕ} (hs : s ≤ (p - 1) * p) : g p p s = 0 := by
  have hp1 := hp.out.one_lt
  rw [g, show s - p * (p - 1) = 0 by rw [mul_comm]; omega, zero_add]
  exact Nat.div_eq_of_lt (by omega)

lemma divided_fHi {s : ℕ} (hs : s ≤ (p - 1) * p) :
    Divided univ ((p : ℤ) ^ (B p p s + 1)) (detX p ^ s - fLo p s) := fun N => by
  classical
  rw [MvPolynomial.coeff_sub, coeff_fLo]
  split_ifs with hN
  · rw [sub_self, mul_zero]; exact dvd_zero _
  rw [sub_zero]
  by_cases h0 : (detX p ^ s).coeff N = 0
  · rw [h0, mul_zero]; exact dvd_zero _
  rw [← G_tabOf]
  have hreg : IsRegular s (tabOf N) :=
    ⟨fun i => AlonTarsiConstants.coeff_detX_pow_rowSum h0 i, fun j => AlonTarsiConstants.coeff_detX_pow_colSum h0 j⟩
  obtain ⟨w, hw⟩ : ∃ w, p ≤ N w := by
    by_contra h; push Not at h; exact hN (mem_redExps.2 h)
  refine pow_B_succ_dvd_G_of_row _ hreg w.1 ?_
  rw [g_p_eq_zero hs]
  have h1 : 1 ≤ padicValNat p (tabOf N w.1 w.2)! := by
    refine one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.out.pos ?_)
    simpa [tabOf] using hw
  calc 0 < padicValNat p (tabOf N w.1 w.2)! := h1
    _ ≤ ∑ j, padicValNat p (tabOf N w.1 j)! :=
      single_le_sum (f := fun j => padicValNat p (tabOf N w.1 j)!) (fun _ _ => Nat.zero_le _) (mem_univ _)

end Integer

/-! ## The determinant identity -/

section Det

variable (p) in
/-- `det(I + t P_c)` in the variable `t = X ()`. -/
noncomputable def detL1 (c : Fin p) : MvPolynomial Unit ℤ :=
  (Matrix.of fun j k : Fin p => (if k - j = 0 then (1 : MvPolynomial Unit ℤ) else 0) +
    if k - j = c then X () else 0).det

lemma sigma_detX (c : Fin p) :
    sigmaV ℤ c (detX p) = rename Sum.inl (detX p) * rename Sum.inr (detL1 p c) := by
  classical
  rw [AlonTarsiConstants.detX, detL1, AlgHom.map_det, AlgHom.map_det, AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun i k => ?_
  have hL : ∀ j, ((rename Sum.inr).mapMatrix (Matrix.of fun j k : Fin p =>
      (if k - j = 0 then (1 : MvPolynomial Unit ℤ) else 0) + if k - j = c then X () else 0)) j k =
      (if j = k then (1 : MvPolynomial (Vt p) ℤ) else 0) + if j = k - c then X (Sum.inr ()) else 0 := by
    intro j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add]
    have h1 : (k - j = 0) ↔ (j = k) := by rw [sub_eq_zero]; exact eq_comm
    have h2 : (k - j = c) ↔ (j = k - c) := by
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [h]; abel
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [hL, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, sigmaV, aeval_X, rename_X]
  ring

end Det

/-! ## Coefficients of products in disjoint variables -/

section Disjoint

variable {α β R : Type*} [CommSemiring R]

lemma mapDomain_inl_apply_inr (a : α →₀ ℕ) (y : β) : (Finsupp.mapDomain Sum.inl a) (Sum.inr y) = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, hx⟩; cases hx)

lemma mapDomain_inr_apply_inl (b : β →₀ ℕ) (x : α) : (Finsupp.mapDomain Sum.inr b) (Sum.inl x) = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by rintro ⟨y, hy⟩; cases hy)

lemma coeff_rename_inl_mul_inr (F : MvPolynomial α R) (Q : MvPolynomial β R) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    (rename Sum.inl F * rename Sum.inr Q).coeff (Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b) =
      F.coeff a * Q.coeff b := by
  classical
  rw [MvPolynomial.coeff_mul, sum_eq_single (Finsupp.mapDomain Sum.inl a, Finsupp.mapDomain Sum.inr b)]
  · rw [coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]
  · rintro ⟨x, y⟩ hxy hne
    rw [HasAntidiagonal.mem_antidiagonal] at hxy
    by_cases hx : ∃ x', Finsupp.mapDomain Sum.inl x' = x
    · obtain ⟨x', rfl⟩ := hx
      by_cases hy : ∃ y', Finsupp.mapDomain Sum.inr y' = y
      · obtain ⟨y', rfl⟩ := hy
        exfalso
        apply hne
        have h1 : x' = a := Finsupp.ext fun z => by
          have := congrArg (fun f : α ⊕ β →₀ ℕ => f (Sum.inl z)) hxy
          simpa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_apply_inl] using this
        have h2 : y' = b := Finsupp.ext fun z => by
          have := congrArg (fun f : α ⊕ β →₀ ℕ => f (Sum.inr z)) hxy
          simpa [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, mapDomain_inl_apply_inr] using this
        rw [h1, h2]
      · push Not at hy
        rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (hy u)), mul_zero]
    · push Not at hx
      rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (hx u)), zero_mul]
  · intro h; exfalso; apply h; rw [HasAntidiagonal.mem_antidiagonal]

end Disjoint

/-! ## Claim A -/

section ClaimA

variable (p) in
/-- `g_N = G_s(N)/p^B mod p`. -/
noncomputable def gN (s : ℕ) (N : Fin p × Fin p →₀ ℕ) : ZMod p :=
  ((G s (tabOf N) / (p : ℤ) ^ B p p s : ℤ) : ZMod p)

variable (p) in
/-- `𝒢 = ∑_(T < p) g_T Y^T/T!`. -/
noncomputable def Gform (s : ℕ) : MvPolynomial (Fin p × Fin p) (ZMod p) :=
  ∑ N ∈ redExps p, C (gN p s N * (∏ w, ((N w)! : ZMod p))⁻¹) * monomial N 1

/-- The exponent of `Y^E t^j`. -/
noncomputable def NX (E : Fin p × Fin p →₀ ℕ) (j : ℕ) : Vt p →₀ ℕ :=
  Finsupp.mapDomain Sum.inl E + Finsupp.mapDomain Sum.inr (Finsupp.single () j)

lemma prod_Ysupp_NX (E : Fin p × Fin p →₀ ℕ) (j : ℕ) :
    ∏ w ∈ Ysupp p, (((NX E j) w)! : ℤ) = ∏ w, ((E w)! : ℤ) := by
  rw [Ysupp, prod_map]
  refine prod_congr rfl fun w _ => ?_
  simp [NX, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_apply_inl]

lemma sigma_map (c : Fin p) (F : MvPolynomial (Fin p × Fin p) ℤ) :
    sigmaV (ZMod p) c (MvPolynomial.map (Int.castRingHom (ZMod p)) F) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (sigmaV ℤ c F) := by
  have : (sigmaV (ZMod p) c).toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p))) =
      (MvPolynomial.map (Int.castRingHom (ZMod p))).comp (sigmaV ℤ c).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun w => ?_)
    · simp
    · simp [sigmaV]
  exact congrArg (fun f => f F) this

lemma map_detL1 (c : Fin p) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (detL1 p c) = (1 + X ()) ^ p := by
  classical
  rw [detL1, RingHom.map_det]
  have h := circDet p hp.out (MvPolynomial Unit (ZMod p))
    (fun e : Fin p => (if e = 0 then (1 : MvPolynomial Unit (ZMod p)) else 0) + if e = c then X () else 0)
  have hm : (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix (Matrix.of fun j k : Fin p =>
      (if k - j = 0 then (1 : MvPolynomial Unit ℤ) else 0) + if k - j = c then X () else 0) =
      Matrix.of fun j k : Fin p =>
        (if k - j = 0 then (1 : MvPolynomial Unit (ZMod p)) else 0) + if k - j = c then X () else 0 := by
    ext j k : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add]
    split_ifs <;> simp
  rw [hm, h, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]

lemma prod_factorial_ne_zero {N : Fin p × Fin p →₀ ℕ} (hN : N ∈ redExps p) :
    (∏ w, ((N w)! : ZMod p)) ≠ 0 :=
  prod_ne_zero_iff.2 fun w _ => by
    have := factorial_ne_zero_zmod (p := p) (mem_redExps.1 hN w); exact_mod_cast this

lemma coeff_Gform (s : ℕ) {E : Fin p × Fin p →₀ ℕ} (hE : E ∈ redExps p) :
    (Gform p s).coeff E = gN p s E * (∏ w, ((E w)! : ZMod p))⁻¹ := by
  classical
  rw [Gform, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', if_pos hE]

/-- **Claim A** (truncated covariance): for `s ≤ bp` and `E` with entries `< p`,
`[Y^E t^j] 𝒢(Y(I + t P_c)) = [t^j] (1 + t)^(ps) · [Y^E] 𝒢(Y)`. -/
theorem claimA {s : ℕ} (hs : s ≤ (p - 1) * p) (c : Fin p) {E : Fin p × Fin p →₀ ℕ} (hE : E ∈ redExps p) (j : ℕ) :
    (sigmaV (ZMod p) c (Gform p s)).coeff (NX E j) =
      (((1 + X ()) ^ p) ^ s : MvPolynomial Unit (ZMod p)).coeff (Finsupp.single () j) * (Gform p s).coeff E := by
  classical
  set N := NX E j with hN
  set wE : ℤ := ∏ w, ((E w)! : ℤ) with hwE
  set fZ := detX p ^ s with hfZ
  have hσf : sigmaV ℤ c fZ = rename Sum.inl fZ * rename Sum.inr (detL1 p c ^ s) := by
    rw [hfZ, map_pow, sigma_detX, mul_pow, map_pow, map_pow]
  have hb : wE * (sigmaV ℤ c fZ).coeff N = G s (tabOf E) * (detL1 p c ^ s).coeff (Finsupp.single () j) := by
    rw [hσf, hN, NX, coeff_rename_inl_mul_inr, G_tabOf, ← hwE]; ring
  have hc : (p : ℤ) ^ (B p p s + 1) ∣ wE * (sigmaV ℤ c (fZ - fLo p s)).coeff N := by
    have := divided_sigma (divided_fHi hs) c N
    rwa [hN, prod_Ysupp_NX] at this
  have hmono : ∀ N' : Fin p × Fin p →₀ ℕ,
      (∏ w, ((N' w)! : ℤ)) ∣ wE * (sigmaV ℤ c (monomial N' 1)).coeff N := by
    intro N'
    have hd : Divided univ (∏ w, ((N' w)! : ℤ)) (monomial N' (1 : ℤ)) := Divided.monomial N' 1 (by rw [mul_one])
    have := divided_sigma hd c N
    rwa [hN, prod_Ysupp_NX] at this
  choose M hM using hmono
  choose q hq using fun N' : Fin p × Fin p →₀ ℕ => pow_B_dvd_G (p := p) s (tabOf N')
  have hlo : wE * (sigmaV ℤ c (fLo p s)).coeff N = ∑ N' ∈ redExps p, (p : ℤ) ^ B p p s * (q N' * M N') := by
    rw [fLo, map_sum, MvPolynomial.coeff_sum, mul_sum]
    refine sum_congr rfl fun N' _ => ?_
    rw [show monomial N' (fZ.coeff N') = C (fZ.coeff N') * monomial N' 1 by rw [C_mul_monomial, mul_one],
      map_mul, algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, mul_left_comm, hM N']
    have := G_tabOf (p := p) s N'
    rw [hq N'] at this
    rw [← mul_assoc, mul_comm (fZ.coeff N'), ← this]
    ring
  obtain ⟨k, hk⟩ := hc
  have htot : wE * (sigmaV ℤ c fZ).coeff N =
      wE * (sigmaV ℤ c (fLo p s)).coeff N + wE * (sigmaV ℤ c (fZ - fLo p s)).coeff N := by
    rw [← mul_add, ← MvPolynomial.coeff_add, ← map_add, add_sub_cancel]
  rw [hb, hlo, hk, hq E, ← mul_sum] at htot
  have hpB : ((p : ℤ) ^ B p p s) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hint : q E * (detL1 p c ^ s).coeff (Finsupp.single () j) = ∑ N' ∈ redExps p, q N' * M N' + p * k := by
    apply mul_left_cancel₀ hpB
    rw [pow_succ] at htot
    linear_combination htot
  have hmod := congrArg (Int.cast : ℤ → ZMod p) hint
  push_cast at hmod
  rw [ZMod.natCast_self, zero_mul, add_zero] at hmod
  -- the `ZMod p` side
  have hgN : ∀ N', gN p s N' = (q N' : ZMod p) := fun N' => by
    rw [gN, hq N', Int.mul_ediv_cancel_left _ hpB]
  have hwE0 : (wE : ZMod p) ≠ 0 := by rw [hwE]; push_cast; exact prod_factorial_ne_zero hE
  have hcoe : ∀ N' ∈ redExps p, (sigmaV (ZMod p) c (monomial N' 1)).coeff N =
      (∏ w, ((N' w)! : ZMod p)) * (M N' : ZMod p) * (wE : ZMod p)⁻¹ := by
    intro N' hN'
    have h1 : (sigmaV (ZMod p) c (monomial N' 1)).coeff N = (((sigmaV ℤ c (monomial N' 1)).coeff N : ℤ) : ZMod p) := by
      rw [show (monomial N' (1 : ZMod p)) = MvPolynomial.map (Int.castRingHom (ZMod p)) (monomial N' 1) by
        rw [MvPolynomial.map_monomial, (Int.castRingHom (ZMod p)).map_one], sigma_map, coeff_map]
      rfl
    have h2 := congrArg (Int.cast : ℤ → ZMod p) (hM N')
    push_cast at h2
    rw [h1, eq_mul_inv_iff_mul_eq₀ hwE0, mul_comm]
    exact_mod_cast h2
  rw [coeff_Gform s hE, Gform, map_sum, MvPolynomial.coeff_sum, hgN]
  have hLj : (((1 + X ()) ^ p) ^ s : MvPolynomial Unit (ZMod p)).coeff (Finsupp.single () j) =
      (((detL1 p c ^ s).coeff (Finsupp.single () j) : ℤ) : ZMod p) := by
    rw [← map_detL1, ← map_pow, coeff_map]; rfl
  rw [hLj]
  have hsum : ∑ N' ∈ redExps p, (sigmaV (ZMod p) c (C (gN p s N' * (∏ w, ((N' w)! : ZMod p))⁻¹) *
      monomial N' 1)).coeff N = (∑ N' ∈ redExps p, (q N' : ZMod p) * (M N' : ZMod p)) * (wE : ZMod p)⁻¹ := by
    rw [sum_mul]
    refine sum_congr rfl fun N' hN' => ?_
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, hcoe N' hN', hgN]
    field_simp [prod_factorial_ne_zero hN']
  rw [hsum, ← hmod, hwE]
  push_cast
  ring

end ClaimA

end AlonTarsiFourP
