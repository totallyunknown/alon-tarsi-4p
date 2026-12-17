/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.NilpotentSeries

/-!
# Lemma 3.4 (c), (d), (e)

* **Lemma 3.4 (c)** (`nilpotentC`), **(d)** (`nilpotentD`), **(e)** (`nilpotentE`); the wrappers `nilpotentA`,
  `nilpotentB` restate (a), (b) for every prime.
* `calN_coeff_eq_zero`: `[u^(m-1)] 𝒩(A) = 0` for `p ∣ m ≥ 1` (needed for (d)), from the identity
  `(x+y)^b (x+y)' = x^b x' + y^b y' - G(x,y)'` (`frob_identity`), which makes `𝒩(A)` a derivative.
* (d) and (e) use the ring homomorphism `x ↦ x + ε δ(x)` into the dual numbers (`dualOf`) and (c) over the dual
  numbers; (c) itself uses `Pprod_add_eps` and the derivative in `T` of `𝒫_l(A + cT u^m)`.
* `Pprod_add_eps` (first-order invariance): if `E^2 = 0`, then `𝒫_l(B + E u^p V) = 𝒫_l(B)` for `B` with
  coefficients in `I`, any `V` and `1 ≤ l_i ≤ b`. The quotient for `B + E u^p V` is written down explicitly:
  `Q_B + E ∑_i u_i^p ∂_i G_i`, where `Δ^p G_i = B(u_i)^b V(u_i) ∏_{j ≠ i} 𝒩_B(u_j)` (Lemma 3.4 (a)); its coefficient
  at `u^(b - l)` is that of `Q_B`, and Lemma 3.4 (b) applies to any quotient.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

section Eps

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

lemma natCast_p_eq_zero : (p : S) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) S) p, ZMod.natCast_self, map_zero]

/-- `∏ (x_i + e y_i) = ∏ x_i + e ∑_i y_i ∏_{j ≠ i} x_j` when `e^2 = 0`. -/
lemma prod_add_mul_sqZero {R ι : Type*} [CommRing R] [DecidableEq ι] (e : R) (he : e * e = 0) (s : Finset ι)
    (x y : ι → R) :
    ∏ i ∈ s, (x i + e * y i) = ∏ i ∈ s, x i + e * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, sum_insert ha, erase_insert ha]
    have h2 : ∑ i ∈ s, y i * ∏ j ∈ (insert a s).erase i, x j = x a * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne (Ne.symm hia), prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [h2]
    linear_combination (y a * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j) * he

lemma derivation_prod_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} [DecidableEq ι]
    (D : Derivation R A A) (s : Finset ι) (f : ι → A) (h : ∀ j ∈ s, D (f j) = 0) : D (∏ j ∈ s, f j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, h a (mem_insert_self a s), ih fun j hj => h j (mem_insert_of_mem hj)]
    simp

lemma add_pow_sqZero {R : Type*} [CommRing R] (b e : R) (he : e * e = 0) (n : ℕ) :
    (b + e) ^ n = b ^ n + (n : R) * b ^ (n - 1) * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
      linear_combination ((n + 1 : R) * b ^ n) * he

/-- The polynomial identity behind the first-order invariance:
`𝒩(B + E X^p V) = 𝒩(B) + E X^p (B^b V)'` when `E^2 = 0`. -/
lemma calN_add_eps (B V : Polynomial S) (E : S) (hE : E * E = 0) :
    calN p (B + Polynomial.C E * Polynomial.X ^ p * V) =
      calN p B + Polynomial.C E * Polynomial.X ^ p * Polynomial.derivative (B ^ (p - 1) * V) := by
  have hCE : Polynomial.C E * Polynomial.C E = 0 := by rw [← map_mul, hE, map_zero]
  have hp0 : (p : Polynomial S) = 0 := by
    rw [← map_natCast Polynomial.C p, natCast_p_eq_zero, map_zero]
  have hXp : Polynomial.derivative (Polynomial.X ^ p : Polynomial S) = 0 := by
    rw [Polynomial.derivative_X_pow, map_natCast, hp0, zero_mul]
  rw [calN, calN]
  rw [show B + Polynomial.C E * Polynomial.X ^ p * V = B + Polynomial.C E * (Polynomial.X ^ p * V) by ring,
    add_pow_sqZero B _ (by linear_combination (Polynomial.X ^ p * V) ^ 2 * hCE)]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, hXp, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.derivative_pow]
  rw [map_natCast]
  linear_combination ((p - 1 : ℕ) * B ^ (p - 1 - 1) * (Polynomial.X ^ p * V) *
    (Polynomial.X ^ p * Polynomial.derivative V)) * hCE

lemma pderiv_aeval_X_self {k : ℕ} (f : Polynomial S) (i : Fin k) :
    pderiv i (Polynomial.aeval (X i : MvPolynomial (Fin k) S) f) =
      Polynomial.aeval (X i : MvPolynomial (Fin k) S) (Polynomial.derivative f) := by
  rw [Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]

lemma pderiv_aeval_X_ne {k : ℕ} (f : Polynomial S) {i j : Fin k} (hij : j ≠ i) :
    pderiv i (Polynomial.aeval (X j : MvPolynomial (Fin k) S) f) = 0 := by
  rw [Derivation.map_aeval, pderiv_X_of_ne hij, smul_zero]

lemma pderiv_vdm_pow {k : ℕ} (i : Fin k) :
    pderiv i (vdm (fun t : Fin k => (X t : MvPolynomial (Fin k) S)) ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul]
  have : (p : MvPolynomial (Fin k) S) = 0 := by rw [← map_natCast C p, natCast_p_eq_zero, map_zero]
  rw [this, zero_mul]

/-- **First-order invariance.** If `E^2 = 0`, `B` has coefficients in `I` and `1 ≤ l_i ≤ b`, then
`𝒫_l(B + E u^p V) = 𝒫_l(B)`. -/
theorem Pprod_add_eps {I : Ideal S} {B : Polynomial S} (hIB : NilpHyp p I B) (V : Polynomial S) (E : S)
    (hE : E * E = 0) {k : ℕ} (l : Fin k → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    Pprod p l (B + Polynomial.C E * Polynomial.X ^ p * V) = Pprod p l B := by
  classical
  have hA := nilpotentA_of_prime (p := p) hp.out S I B hIB k
  obtain ⟨Q, hQ⟩ := hA.1
  choose G hG using fun i : Fin k => hA.2 V i
  set Δp := vdm (fun t : Fin k => (X t : MvPolynomial (Fin k) S)) ^ p
  set x : Fin k → MvPolynomial (Fin k) S := fun i => Polynomial.aeval (X i) (calN p B)
  set y : Fin k → MvPolynomial (Fin k) S := fun i =>
    X i ^ p * Polynomial.aeval (X i) (Polynomial.derivative (B ^ (p - 1) * V))
  set Z : MvPolynomial (Fin k) S := ∑ i, X i ^ p * pderiv i (G i)
  have hy : ∀ i, y i * ∏ j ∈ univ.erase i, x j = Δp * (X i ^ p * pderiv i (G i)) := by
    intro i
    have h1 := congrArg (pderiv i) (hG i)
    change pderiv i (Polynomial.aeval (X i) (B ^ (p - 1) * V) * ∏ j ∈ univ.erase i, x j) =
      pderiv i (Δp * G i) at h1
    rw [Derivation.leibniz, derivation_prod_eq_zero _ _ _ fun j hj => pderiv_aeval_X_ne _ (ne_of_mem_erase hj),
      smul_zero, zero_add, smul_eq_mul, pderiv_aeval_X_self, Derivation.leibniz, pderiv_vdm_pow, smul_zero,
      add_zero, smul_eq_mul] at h1
    simp only [y]
    rw [mul_assoc, mul_comm (Polynomial.aeval _ _), h1]
    ring
  have hQ2 : ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S)
      (calN p (B + Polynomial.C E * Polynomial.X ^ p * V)) = Δp * (Q + C E * Z) := by
    have hfac : ∀ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S)
        (calN p (B + Polynomial.C E * Polynomial.X ^ p * V)) = x i + C E * y i := by
      intro i
      rw [calN_add_eps B V E hE, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        algebraMap_eq]
      simp only [x, y]; ring
    simp only [hfac]
    rw [prod_add_mul_sqZero (C E) (by rw [← map_mul, hE, map_zero]) univ x y]
    change ∏ i, x i + C E * ∑ i, y i * ∏ j ∈ univ.erase i, x j = Δp * (Q + C E * Z)
    simp only [hy]
    rw [← mul_sum, show ∏ i, x i = Δp * Q from hQ]
    ring
  have hm1 := coeff_quotient_eq B l Q hl hQ
  have hm2 := coeff_quotient_eq (B + Polynomial.C E * Polynomial.X ^ p * V) l (Q + C E * Z) hl hQ2
  have hZ : Z.coeff (lowExp p l) = 0 := by
    simp only [Z, coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro hle
    have h1 := hle i
    rw [Finsupp.single_apply, if_pos rfl] at h1
    simp only [lowExp, Finsupp.coe_equivFunOnFinite_symm] at h1
    have := hp.out.one_lt
    omega
  rw [MvPolynomial.coeff_add, coeff_C_mul, hZ, mul_zero, add_zero, hm1] at hm2
  have hu : IsUnit (algebraMap (ZMod p) S (∏ i, (l i : ZMod p))) := by
    refine (IsUnit.map _ ?_)
    refine isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => ?_)
    exact (natCast_sub_ne_zero (i := 0) (hl i)).2
  exact (hu.mul_left_cancel hm2).symm

end Eps

/-! ## Naturality -/

section Naturality

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra (ZMod p) R] [Algebra (ZMod p) R']

lemma algebraMap_comp_zmod (ff : R →+* R') (x : ZMod p) : ff (algebraMap (ZMod p) R x) = algebraMap (ZMod p) R' x := by
  have := RingHom.ext_zmod (ff.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) R')
  exact congrArg (fun f : ZMod p →+* R' => f x) this

lemma P_map (ff : R →+* R') (n : ℕ) (A : Polynomial R) : P p n (A.map ff) = ff (P p n A) := by
  have h : (A.map ff) ^ (p - 1) * Polynomial.derivative (A.map ff) =
      (A ^ (p - 1) * Polynomial.derivative A).map ff := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]
  rw [P, P, h, Polynomial.coeff_map, map_mul, map_neg, algebraMap_comp_zmod]

lemma Pprod_map (ff : R →+* R') {k : ℕ} (l : Fin k → ℕ) (A : Polynomial R) :
    Pprod p l (A.map ff) = ff (Pprod p l A) := by
  rw [Pprod, Pprod, map_prod]
  exact prod_congr rfl fun i _ => P_map ff _ A

end Naturality

/-! ## Lemma 3.4 (c) -/

section PartC

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

lemma pow_eq_zero_of_mem_map_poly {I : Ideal S} (hI : ∀ x ∈ I, x ^ p = 0) {f : Polynomial S}
    (hf : f ∈ I.map (Polynomial.C : S →+* Polynomial S)) : f ^ p = 0 := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
  rw [Ideal.mem_map_C_iff] at hf
  rw [f.as_sum_support_C_mul_X_pow, sum_pow_char]
  refine sum_eq_zero fun m _ => ?_
  rw [mul_pow, ← map_pow, hI _ (hf m), map_zero, zero_mul]

lemma aeval_C_mul_X_coeff (c : S) (G : Polynomial S) (t : ℕ) :
    (Polynomial.aeval (Polynomial.C c * Polynomial.X) G).coeff t = c ^ t * G.coeff t := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_pow, ← map_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]

/-- In the dual numbers over `R`, an element whose first component lies in an ideal with vanishing `p`-th powers
has vanishing `p`-th power. -/
lemma dual_pow_eq_zero {R : Type} [CommRing R] [Algebra (ZMod p) R] {J : Ideal R} (hJ : ∀ x ∈ J, x ^ p = 0)
    (x : DualNumber R) (hx : x.fst ∈ J) : x ^ p = 0 := by
  have hdec : x = TrivSqZeroExt.inl x.fst + DualNumber.eps * TrivSqZeroExt.inl x.snd := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.fst_mul]
    · simp [DualNumber.snd_mul]
  have hee : (DualNumber.eps * TrivSqZeroExt.inl x.snd) * (DualNumber.eps * TrivSqZeroExt.inl x.snd) =
      (0 : DualNumber R) := by
    rw [mul_mul_mul_comm, DualNumber.eps_mul_eps, zero_mul]
  rw [hdec, add_pow_sqZero _ _ hee, TrivSqZeroExt.inl_pow, hJ _ hx, TrivSqZeroExt.inl_zero, zero_add]
  have : (p : DualNumber R) = 0 := by
    rw [← TrivSqZeroExt.inl_natCast, natCast_p_eq_zero, TrivSqZeroExt.inl_zero]
  rw [this, zero_mul, zero_mul]

/-- The ring homomorphism `S[T] → S[T][ε]`, `T ↦ T + ε`. -/
noncomputable def shiftEps (S : Type) [CommRing S] : Polynomial S →+* DualNumber (Polynomial S) :=
  Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S)).comp Polynomial.C)
    (TrivSqZeroExt.inl Polynomial.X + DualNumber.eps)

lemma shiftEps_C (a : S) : shiftEps S (Polynomial.C a) = TrivSqZeroExt.inl (Polynomial.C a) := by
  simp [shiftEps]

lemma shiftEps_comp_C : (shiftEps S).comp Polynomial.C =
    (TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S)).comp Polynomial.C :=
  RingHom.ext fun a => shiftEps_C a

lemma shiftEps_X : shiftEps S Polynomial.X = TrivSqZeroExt.inl Polynomial.X + DualNumber.eps := by
  simp [shiftEps]

/-- Taylor's formula to first order: `F(T + ε) = F(T) + ε F'(T)`. -/
lemma shiftEps_apply (F : Polynomial S) :
    shiftEps S F = TrivSqZeroExt.inl F + TrivSqZeroExt.inl (Polynomial.derivative F) * DualNumber.eps := by
  have hev : ∀ G : Polynomial S, Polynomial.eval (TrivSqZeroExt.inl Polynomial.X)
      (G.map ((TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S)).comp Polynomial.C)) =
      TrivSqZeroExt.inl G := fun G => by
    rw [Polynomial.eval_map, ← TrivSqZeroExt.inlHom_apply (R := Polynomial S) (M := Polynomial S),
      ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X, TrivSqZeroExt.inlHom_apply]
  have := Polynomial.eval_add_of_sq_eq_zero
    (F.map ((TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S)).comp Polynomial.C))
    (TrivSqZeroExt.inl Polynomial.X) DualNumber.eps DualNumber.eps_pow_two
  rw [Polynomial.derivative_map, hev, hev] at this
  rw [← this, shiftEps, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]

lemma derivative_eq_zero_of_shiftEps (F : Polynomial S) (h : shiftEps S F = TrivSqZeroExt.inl F) :
    Polynomial.derivative F = 0 := by
  rw [shiftEps_apply] at h
  have h2 : TrivSqZeroExt.inl (Polynomial.derivative F) * DualNumber.eps = (0 : DualNumber (Polynomial S)) := by
    have := congrArg (fun x => x - TrivSqZeroExt.inl F) h
    simpa using this
  have := congrArg TrivSqZeroExt.snd h2
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
    DualNumber.fst_eps, mul_one, zero_mul, add_zero, TrivSqZeroExt.snd_zero] at this
  exact this

/-- A polynomial over an `𝔽_p`-algebra with zero derivative and no coefficients of degree `≥ p` is constant. -/
lemma eq_C_of_derivative_eq_zero (F : Polynomial S) (hd : Polynomial.derivative F = 0)
    (hbig : ∀ t, p ≤ t → F.coeff t = 0) : F = Polynomial.C (F.coeff 0) := by
  ext t
  rw [Polynomial.coeff_C]
  split_ifs with ht
  · rw [ht]
  · by_cases htp : t < p
    · have h1 := congrArg (fun f => Polynomial.coeff f (t - 1)) hd
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ht)] at h1
      have hu : IsUnit ((t - 1 : ℕ) + 1 : S) := by
        rw [show ((t - 1 : ℕ) : S) + 1 = ((t : ℕ) : S) by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ht)]]
        rw [← map_natCast (algebraMap (ZMod p) S)]
        refine IsUnit.map _ (isUnit_iff_ne_zero.2 ?_)
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdv; have := Nat.le_of_dvd (by omega) hdv; omega
      exact (hu.mul_left_eq_zero).1 h1
    · exact hbig t (by omega)

/-- One step of Lemma 3.4 (c): adding `c u^m` with `c ∈ I` and `m ≥ p` does not change `𝒫_l(A)`. -/
theorem Pprod_add_monomial {I : Ideal S} {A : Polynomial S} (hIA : NilpHyp p I A) {c : S} (hc : c ∈ I)
    {m : ℕ} (hm : p ≤ m) {k : ℕ} (l : Fin k → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    Pprod p l (A + Polynomial.C c * Polynomial.X ^ m) = Pprod p l A := by
  classical
  -- the family `A_T = A + c T u^m` over `S[T]`
  have hIT : ∀ x ∈ I.map (Polynomial.C : S →+* Polynomial S), x ^ p = 0 :=
    fun x hx => pow_eq_zero_of_mem_map_poly hIA.1 hx
  obtain ⟨AT, hATdef⟩ : ∃ AT : Polynomial (Polynomial S),
      AT = A.map Polynomial.C + Polynomial.C (Polynomial.C c * Polynomial.X) * Polynomial.X ^ m := ⟨_, rfl⟩
  have hAT : NilpHyp p (I.map (Polynomial.C : S →+* Polynomial S)) AT := by
    refine ⟨hIT, fun n => ?_⟩
    rw [hATdef, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
    refine Ideal.add_mem _ (Ideal.mem_map_of_mem _ (hIA.2 n)) ?_
    split_ifs
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc)
    · exact Ideal.zero_mem _
  obtain ⟨F, hFdef⟩ : ∃ F, F = Pprod p l AT := ⟨_, rfl⟩
  -- Step 1: `F' = 0`, by the first-order invariance over the dual numbers
  have hB : NilpHyp p ((I.map (Polynomial.C : S →+* Polynomial S)).comap
      (TrivSqZeroExt.fstHom (Polynomial S) (Polynomial S) (Polynomial S)).toRingHom)
      (AT.map (TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S))) := by
    refine ⟨fun x hx => dual_pow_eq_zero hIT x hx, fun n => ?_⟩
    rw [Ideal.mem_comap, Polynomial.coeff_map]
    simpa using hAT.2 n
  have hτmap : AT.map (shiftEps S) = AT.map (TrivSqZeroExt.inlHom (Polynomial S) (Polynomial S)) +
      Polynomial.C DualNumber.eps * Polynomial.X ^ p *
        (Polynomial.C (TrivSqZeroExt.inl (Polynomial.C c)) * Polynomial.X ^ (m - p)) := by
    have hXm : (Polynomial.X : Polynomial (DualNumber (Polynomial S))) ^ m =
        Polynomial.X ^ p * Polynomial.X ^ (m - p) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    rw [hATdef, Polynomial.map_add, Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, shiftEps_comp_C]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_mul, shiftEps_C,
      shiftEps_X, TrivSqZeroExt.inlHom_apply, hXm]
    rw [Polynomial.C_add]
    ring
  have hτF : shiftEps S F = TrivSqZeroExt.inl F := by
    rw [hFdef, ← Pprod_map, hτmap, Pprod_add_eps hB _ _ DualNumber.eps_mul_eps l hl, Pprod_map]
    rfl
  have hderiv := derivative_eq_zero_of_shiftEps F hτF
  -- Step 2: `F` is constant
  obtain ⟨G, hGdef⟩ : ∃ G, G = Pprod p l (A.map Polynomial.C + Polynomial.C Polynomial.X * Polynomial.X ^ m) :=
    ⟨_, rfl⟩
  have hFG : F = Polynomial.aeval (Polynomial.C c * Polynomial.X) G := by
    have h := Pprod_map (p := p) (Polynomial.aeval (R := S) (Polynomial.C c * Polynomial.X)).toRingHom l
      (A.map Polynomial.C + Polynomial.C Polynomial.X * Polynomial.X ^ m)
    rw [hFdef, hGdef, hATdef]
    refine Eq.trans ?_ h
    congr 1
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map]
    congr 2
    · congr 1; ext a : 1; simp
    · simp
  have hFconst : F = Polynomial.C (F.coeff 0) := by
    refine eq_C_of_derivative_eq_zero (p := p) F hderiv fun t ht => ?_
    rw [hFG, aeval_C_mul_X_coeff, show t = p + (t - p) by omega, pow_add, hIA.1 c hc, zero_mul, zero_mul]
  -- Step 3: evaluate at `T = 1` and `T = 0`
  have hevx : ∀ x : S, (Polynomial.evalRingHom x) F =
      Pprod p l (A + Polynomial.C (c * x) * Polynomial.X ^ m) := by
    intro x
    rw [hFdef, ← Pprod_map, hATdef]
    congr 1
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map]
    have hk : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id S := RingHom.ext fun a => by simp
    rw [hk, Polynomial.map_id]
    simp
  have h1 := hevx 1
  have h0 := hevx 0
  rw [mul_one] at h1
  rw [mul_zero, map_zero, zero_mul, add_zero] at h0
  rw [← h1, ← h0, hFconst]
  simp

/-- **Lemma 3.4 (c).** `𝒫_l(A)` depends only on `A` modulo `u^p`, among polynomials with coefficients in `I`. -/
theorem nilpotentC_of_prime : NilpotentC p := by
  intro _ S _ _ I A A₂ hA hA₂ heq k l hl
  classical
  set d : ℕ → S := fun m => (A₂ - A).coeff m
  have hd : ∀ m, d m ∈ I := fun m => by
    simp only [d, Polynomial.coeff_sub]; exact I.sub_mem (hA₂.2 m) (hA.2 m)
  have hdp : ∀ m ∈ (A₂ - A).support, p ≤ m := fun m hm => by
    by_contra h
    push Not at h
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, heq m h, sub_self] at hm
    exact hm rfl
  have key : ∀ s : Finset ℕ, (∀ m ∈ s, p ≤ m) →
      NilpHyp p I (A + ∑ m ∈ s, Polynomial.C (d m) * Polynomial.X ^ m) ∧
        Pprod p l (A + ∑ m ∈ s, Polynomial.C (d m) * Polynomial.X ^ m) = Pprod p l A := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hA
    | insert a s ha ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih fun m hm => hs m (mem_insert_of_mem hm)
      have e : A + (Polynomial.C (d a) * Polynomial.X ^ a + ∑ m ∈ s, Polynomial.C (d m) * Polynomial.X ^ m) =
          (A + ∑ m ∈ s, Polynomial.C (d m) * Polynomial.X ^ m) + Polynomial.C (d a) * Polynomial.X ^ a := by ring
      rw [sum_insert ha, e]
      refine ⟨⟨hA.1, fun n => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
        refine I.add_mem (h1.2 n) ?_
        split_ifs
        · exact hd a
        · exact I.zero_mem
      · rw [Pprod_add_monomial h1 (hd a) (hs a (mem_insert_self a s)) l hl, h2]
  have hA₂eq : A₂ = A + ∑ m ∈ (A₂ - A).support, Polynomial.C (d m) * Polynomial.X ^ m := by
    have := (A₂ - A).as_sum_support_C_mul_X_pow
    rw [← this]; ring
  rw [hA₂eq]
  exact ((key _ hdp).2).symm

/-! ## The vanishing of `[u^(m-1)] 𝒩` for `p ∣ m` -/

/-- The two-variable identity `(x+y)^b (x+y)' = x^b x' + y^b y' - G(x, y)'` in characteristic `p`, with
`G = ∑_{t=1}^{b} x^t y^(p-t) / (t! (p-t)!)`. -/
noncomputable def frobG (x y : Polynomial S) : Polynomial S :=
  ∑ t ∈ Finset.Ico 1 p,
    Polynomial.C (algebraMap (ZMod p) S (((t ! : ZMod p) * ((p - t)! : ZMod p))⁻¹)) * x ^ t * y ^ (p - t)

lemma choose_coeff_one {t : ℕ} (ht1 : 1 ≤ t) (htp : t < p) :
    (((t ! : ZMod p) * ((p - t)! : ZMod p))⁻¹) * (t : ZMod p) = -(((p - 1).choose (t - 1) : ℕ) : ZMod p) := by
  have hu : ((t ! : ZMod p) * ((p - t)! : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> rw [Ne, ZMod.natCast_eq_zero_iff] <;> intro h <;>
      exact absurd ((Nat.Prime.dvd_factorial hp.out).1 h) (by omega)
  rw [inv_mul_eq_iff_eq_mul₀ hu]
  have h1 : (p - 1).choose (t - 1) * (t - 1)! * (p - 1 - (t - 1))! = (p - 1)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : t ! = t * (t - 1)! := by
    rw [← Nat.mul_factorial_pred (by omega)]
  have h3 : p - 1 - (t - 1) = p - t := by omega
  rw [h3] at h1
  have h4 := congrArg (fun n : ℕ => (n : ZMod p)) h1
  push_cast at h4
  rw [ZMod.wilsons_lemma] at h4
  rw [h2]; push_cast
  linear_combination (t : ZMod p) * h4

lemma choose_coeff_two {t : ℕ} (ht1 : 1 ≤ t) (htp : t < p) :
    (((t ! : ZMod p) * ((p - t)! : ZMod p))⁻¹) * ((p - t : ℕ) : ZMod p) = -(((p - 1).choose t : ℕ) : ZMod p) := by
  have hu : ((t ! : ZMod p) * ((p - t)! : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> rw [Ne, ZMod.natCast_eq_zero_iff] <;> intro h <;>
      exact absurd ((Nat.Prime.dvd_factorial hp.out).1 h) (by omega)
  rw [inv_mul_eq_iff_eq_mul₀ hu]
  have h1 : (p - 1).choose t * t ! * (p - 1 - t)! = (p - 1)! := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (p - t)! = (p - t) * (p - 1 - t)! := by
    rw [show p - 1 - t = p - t - 1 by omega, Nat.mul_factorial_pred (by omega)]
  have h4 := congrArg (fun n : ℕ => (n : ZMod p)) h1
  push_cast at h4
  rw [ZMod.wilsons_lemma] at h4
  rw [h2]; push_cast
  linear_combination ((p - t : ℕ) : ZMod p) * h4

lemma frob_identity (x y : Polynomial S) :
    (x + y) ^ (p - 1) * Polynomial.derivative (x + y) =
      x ^ (p - 1) * Polynomial.derivative x + y ^ (p - 1) * Polynomial.derivative y -
        Polynomial.derivative (frobG (p := p) x y) := by
  have hp1 := hp.out.one_lt
  set b := p - 1 with hb
  have hpb : p = b + 1 := by omega
  -- the derivative of `G`
  have hG : Polynomial.derivative (frobG (p := p) x y) =
      -(Polynomial.derivative x * ((x + y) ^ b - x ^ b)) - Polynomial.derivative y * ((x + y) ^ b - y ^ b) := by
    have e1 : (x + y) ^ b - x ^ b = ∑ k ∈ range b, x ^ k * y ^ (b - k) * (b.choose k : Polynomial S) := by
      rw [add_pow, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        add_sub_cancel_right]
    have e2 : (x + y) ^ b - y ^ b = ∑ k ∈ range b, x ^ (k + 1) * y ^ (b - (k + 1)) * (b.choose (k + 1) : Polynomial S) := by
      rw [add_pow, sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_right]
    rw [e1, e2, frobG, Polynomial.derivative_sum, Finset.sum_Ico_eq_sum_range, ← hb]
    rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkb : k < b := mem_range.1 hk
    rw [show 1 + k = k + 1 from add_comm 1 k, show p - (k + 1) = b - k by omega]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Polynomial.derivative_pow, map_natCast, map_natCast, Nat.add_sub_cancel]
    have c1 := choose_coeff_one (p := p) (t := k + 1) (by omega) (by omega)
    have c2 := choose_coeff_two (p := p) (t := k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, ← hb, show p - (k + 1) = b - k by omega] at c1
    rw [← hb, show p - (k + 1) = b - k by omega] at c2
    have c1' := congrArg (fun z => Polynomial.C (algebraMap (ZMod p) S z)) c1
    have c2' := congrArg (fun z => Polynomial.C (algebraMap (ZMod p) S z)) c2
    simp only [map_mul, map_neg, map_natCast] at c1' c2'
    rw [show b - k - 1 = b - (k + 1) by omega]
    linear_combination (x ^ k * Polynomial.derivative x * y ^ (b - k)) * c1' +
      (x ^ (k + 1) * y ^ (b - (k + 1)) * Polynomial.derivative y) * c2'
  rw [hG, Polynomial.derivative_add]
  ring

/-- Polynomials with coefficients in `I` have vanishing `p`-th power. -/
lemma poly_pow_eq_zero {I : Ideal S} (hI : ∀ x ∈ I, x ^ p = 0) {A : Polynomial S} (hA : ∀ n, A.coeff n ∈ I) :
    A ^ p = 0 :=
  pow_eq_zero_of_mem_map_poly hI ((Ideal.mem_map_C_iff).2 hA)

/-- `𝒩(A)` is a derivative when the coefficients of `A` lie in `I`. -/
lemma calN_eq_derivative {I : Ideal S} (hI : ∀ x ∈ I, x ^ p = 0) {A : Polynomial S} (hA : ∀ n, A.coeff n ∈ I) :
    ∃ H : Polynomial S, calN p A = Polynomial.derivative H := by
  classical
  have key : ∀ s : Finset ℕ, ∃ H : Polynomial S,
      calN p (∑ n ∈ s, Polynomial.C (A.coeff n) * Polynomial.X ^ n) = Polynomial.derivative H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      have : (0 : Polynomial S) ^ (p - 1) = 0 := zero_pow (by have := hp.out.two_le; omega)
      simp [calN, this]
    | insert a s ha ih =>
      obtain ⟨H, hH⟩ := ih
      refine ⟨H - frobG (p := p) (∑ n ∈ s, Polynomial.C (A.coeff n) * Polynomial.X ^ n)
        (Polynomial.C (A.coeff a) * Polynomial.X ^ a), ?_⟩
      rw [sum_insert ha, add_comm, calN, frob_identity, ← calN, hH]
      have hy : (Polynomial.C (A.coeff a) * Polynomial.X ^ a) ^ (p - 1) *
          Polynomial.derivative (Polynomial.C (A.coeff a) * Polynomial.X ^ a) = 0 := by
        rw [Polynomial.derivative_C_mul_X_pow, mul_pow, ← map_pow]
        have : Polynomial.C (A.coeff a ^ (p - 1)) * (Polynomial.X ^ a) ^ (p - 1) *
            (Polynomial.C (A.coeff a * (a : S)) * Polynomial.X ^ (a - 1)) =
            Polynomial.C (A.coeff a ^ p * (a : S)) * ((Polynomial.X ^ a) ^ (p - 1) * Polynomial.X ^ (a - 1)) := by
          rw [show A.coeff a ^ p = A.coeff a ^ (p - 1) * A.coeff a by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]]
          simp only [map_mul]; ring
        rw [this, hI _ (hA a), zero_mul, map_zero, zero_mul]
      rw [hy, add_zero, Polynomial.derivative_sub]
  obtain ⟨H, hH⟩ := key A.support
  exact ⟨H, by rw [← hH, ← A.as_sum_support_C_mul_X_pow]⟩

/-- `[u^(m-1)] 𝒩(A) = 0` when `p ∣ m ≥ 1` and the coefficients of `A` lie in `I`. -/
lemma calN_coeff_eq_zero {I : Ideal S} (hI : ∀ x ∈ I, x ^ p = 0) {A : Polynomial S} (hA : ∀ n, A.coeff n ∈ I)
    {m : ℕ} (hm : 1 ≤ m) (hpm : p ∣ m) : (calN p A).coeff (m - 1) = 0 := by
  obtain ⟨H, hH⟩ := calN_eq_derivative hI hA
  rw [hH, Polynomial.coeff_derivative, Nat.sub_add_cancel hm]
  have : ((m - 1 : ℕ) : S) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hm, ← map_natCast (algebraMap (ZMod p) S),
      (ZMod.natCast_eq_zero_iff m p).2 hpm, map_zero]
  rw [this, mul_zero]

end PartC

/-! ## Lemma 3.4 (d), (e) -/

section PartDE

variable {S : Type} [CommRing S] [Algebra (ZMod p) S]

/-- The ring homomorphism `x ↦ x + ε δ(x)` of a derivation. -/
noncomputable def dualOf (δ : Derivation (ZMod p) S S) : S →+* DualNumber S where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (δ x)
  map_one' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.fst_mul]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' x y := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [add_add_add_comm]

lemma snd_dualOf (δ : Derivation (ZMod p) S S) (x : S) : (dualOf δ x).snd = δ x := by simp [dualOf]

lemma eps_mul_inl (r : S) : (DualNumber.eps * TrivSqZeroExt.inl r : DualNumber S) = TrivSqZeroExt.inr r := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [DualNumber.snd_mul, TrivSqZeroExt.fst_mul]

lemma snd_inl_add_eps_mul (a r : S) :
    (TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl r : DualNumber S).snd = r := by
  rw [eps_mul_inl]; simp

/-- The coefficientwise derivative of a polynomial. -/
noncomputable def dPoly (δ : Derivation (ZMod p) S S) (A : Polynomial S) : Polynomial S :=
  ∑ n ∈ A.support, Polynomial.C (δ (A.coeff n)) * Polynomial.X ^ n

lemma coeff_dPoly (δ : Derivation (ZMod p) S S) (A : Polynomial S) (n : ℕ) : (dPoly δ A).coeff n = δ (A.coeff n) := by
  classical
  rw [dPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

lemma map_dualOf (δ : Derivation (ZMod p) S S) (A : Polynomial S) :
    A.map (dualOf δ) = A.map (TrivSqZeroExt.inlHom S S) + Polynomial.C DualNumber.eps *
      (dPoly δ A).map (TrivSqZeroExt.inlHom S S) := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, coeff_dPoly, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inlHom_apply, eps_mul_inl]
  rfl

/-- The key step for (d) and (e): `dualOf δ (𝒫_l(A)) = 𝒫_l(A + ε V)` when `V ≡ δA` modulo `u^p`. -/
lemma dualOf_Pprod {I : Ideal S} {A : Polynomial S} (hIA : NilpHyp p I A) (δ : Derivation (ZMod p) S S)
    (hδ : ∀ x ∈ I, δ x ∈ I) (V : Polynomial S) (hV : ∀ n, V.coeff n ∈ I)
    (hVδ : ∀ n < p, δ (A.coeff n) = V.coeff n) {k : ℕ} (l : Fin k → ℕ) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ p - 1) :
    dualOf δ (Pprod p l A) = Pprod p l (A.map (TrivSqZeroExt.inlHom S S) + Polynomial.C DualNumber.eps *
      V.map (TrivSqZeroExt.inlHom S S)) := by
  rw [← Pprod_map, map_dualOf]
  set I₂ : Ideal (DualNumber S) := I.comap (TrivSqZeroExt.fstHom S S S).toRingHom
  have hI₂ : ∀ x ∈ I₂, x ^ p = 0 := fun x hx => dual_pow_eq_zero hIA.1 x hx
  have hfst : ∀ (W : Polynomial S) n, (A.map (TrivSqZeroExt.inlHom S S) + Polynomial.C DualNumber.eps *
      W.map (TrivSqZeroExt.inlHom S S)).coeff n =
      TrivSqZeroExt.inl (A.coeff n) + DualNumber.eps * TrivSqZeroExt.inl (W.coeff n) := fun W n => by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
    rfl
  have hmem : ∀ (W : Polynomial S) n, (A.map (TrivSqZeroExt.inlHom S S) + Polynomial.C DualNumber.eps *
      W.map (TrivSqZeroExt.inlHom S S)).coeff n ∈ I₂ := fun W n => by
    rw [hfst]
    show (TrivSqZeroExt.inl (A.coeff n) + DualNumber.eps * TrivSqZeroExt.inl (W.coeff n) : DualNumber S).fst ∈ I
    rw [eps_mul_inl]; simpa using hIA.2 n
  refine nilpotentC_of_prime (p := p) hp.out (DualNumber S) I₂ _ _ ⟨hI₂, hmem _⟩ ⟨hI₂, hmem _⟩ (fun n hn => ?_) k l hl
  rw [hfst, hfst, coeff_dPoly, hVδ n hn]

section GeneralRing

variable {R : Type} [CommRing R] [Algebra (ZMod p) R]

lemma sqZero_C_mul_X_pow (e : R) (he : e * e = 0) (j : ℕ) :
    (Polynomial.C e * Polynomial.X ^ j) * (Polynomial.C e * Polynomial.X ^ j) = 0 := by
  have : (Polynomial.C e : Polynomial R) * Polynomial.C e = 0 := by rw [← map_mul, he, map_zero]
  linear_combination (Polynomial.X ^ j * Polynomial.X ^ j : Polynomial R) * this

lemma sqZero_C_mul_X_pow_deriv (e : R) (he : e * e = 0) (j : ℕ) :
    (Polynomial.C e * Polynomial.X ^ j) * Polynomial.derivative (Polynomial.C e * Polynomial.X ^ j) = 0 := by
  have : (Polynomial.C e : Polynomial R) * Polynomial.C e = 0 := by rw [← map_mul, he, map_zero]
  rw [Polynomial.derivative_C_mul]
  linear_combination (Polynomial.X ^ j * Polynomial.derivative (Polynomial.X ^ j) : Polynomial R) * this

lemma calN_one_add_mul (A₁ w : Polynomial R) (hw : w * w = 0) (hww : w * Polynomial.derivative w = 0)
    (hA₁p : A₁ ^ p = 0) : calN p (A₁ + w * A₁) = calN p A₁ := by
  have hp1 := hp.out.one_lt
  have hp0 : (p : Polynomial R) = 0 := by
    rw [← map_natCast Polynomial.C p, natCast_p_eq_zero, map_zero]
  have hsq : (w * A₁) * (w * A₁) = 0 := by linear_combination (A₁ * A₁) * hw
  rw [calN, calN, add_pow_sqZero _ _ hsq, Polynomial.derivative_add, Polynomial.derivative_mul]
  have hAb : A₁ ^ (p - 1 - 1) * A₁ = A₁ ^ (p - 1) := by rw [← pow_succ]; congr 1; omega
  have hAp' : A₁ ^ (p - 1) * A₁ = 0 := by rw [← pow_succ, Nat.sub_add_cancel hp1.le, hA₁p]
  have hpc : ((p - 1 : ℕ) : Polynomial R) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp1.le, hp0]
  linear_combination (Polynomial.derivative w) * hAp' +
    (w * A₁ ^ (p - 1) * Polynomial.derivative A₁) * hpc +
    (((p - 1 : ℕ) : Polynomial R) * w * Polynomial.derivative A₁) * hAb +
    (((p - 1 : ℕ) : Polynomial R) * A₁ ^ (p - 1 - 1) * A₁ ^ 2) * hww +
    (((p - 1 : ℕ) : Polynomial R) * A₁ ^ (p - 1 - 1) * A₁ * Polynomial.derivative A₁) * hw

lemma calN_add_eps_deriv (A₁ : Polynomial R) (e : R) (he : e * e = 0) (j : ℕ) :
    calN p (A₁ + Polynomial.C e * (Polynomial.X ^ j * Polynomial.derivative A₁)) =
      calN p A₁ + Polynomial.C e * Polynomial.derivative (Polynomial.X ^ j * calN p A₁) := by
  have hCe : (Polynomial.C e : Polynomial R) * Polynomial.C e = 0 := by rw [← map_mul, he, map_zero]
  have hsq : (Polynomial.C e * (Polynomial.X ^ j * Polynomial.derivative A₁)) *
      (Polynomial.C e * (Polynomial.X ^ j * Polynomial.derivative A₁)) = 0 := by
    linear_combination ((Polynomial.X ^ j * Polynomial.derivative A₁) * (Polynomial.X ^ j * Polynomial.derivative A₁)) * hCe
  have hV' : Polynomial.derivative (Polynomial.X ^ j * Polynomial.derivative A₁) =
      Polynomial.derivative (Polynomial.X ^ j) * Polynomial.derivative A₁ +
        Polynomial.X ^ j * Polynomial.derivative (Polynomial.derivative A₁) := Polynomial.derivative_mul
  have hAb' : Polynomial.derivative (A₁ ^ (p - 1)) =
      ((p - 1 : ℕ) : Polynomial R) * A₁ ^ (p - 1 - 1) * Polynomial.derivative A₁ := by
    rw [Polynomial.derivative_pow, map_natCast]
  have h3 : Polynomial.derivative (Polynomial.X ^ j * (A₁ ^ (p - 1) * Polynomial.derivative A₁)) =
      Polynomial.derivative (Polynomial.X ^ j) * (A₁ ^ (p - 1) * Polynomial.derivative A₁) +
        Polynomial.X ^ j * (Polynomial.derivative (A₁ ^ (p - 1)) * Polynomial.derivative A₁ +
          A₁ ^ (p - 1) * Polynomial.derivative (Polynomial.derivative A₁)) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
  rw [calN, calN, add_pow_sqZero _ _ hsq, Polynomial.derivative_add, Polynomial.derivative_C_mul, hV', h3, hAb']
  linear_combination (((p - 1 : ℕ) : Polynomial R) * A₁ ^ (p - 1 - 1) *
    (Polynomial.X ^ j * Polynomial.derivative A₁) *
    (Polynomial.derivative (Polynomial.X ^ j) * Polynomial.derivative A₁ +
      Polynomial.X ^ j * Polynomial.derivative (Polynomial.derivative A₁))) * hCe

end GeneralRing

/-- **Lemma 3.4 (e).** If `δ I ⊆ I` and `δ A ≡ u^j A` modulo `u^p`, then `δ 𝒫_l(A) = 0`. -/
theorem nilpotentE_of_prime : NilpotentE p := by
  intro _ S _ _ I A hIA δ j hδ hδA k l hl
  have hV : ∀ n, (Polynomial.X ^ j * A).coeff n ∈ I := fun n => by
    rw [Polynomial.coeff_X_pow_mul']; split_ifs
    · exact hIA.2 _
    · exact I.zero_mem
  have h := dualOf_Pprod hIA δ hδ (Polynomial.X ^ j * A) hV hδA l hl
  set A₁ := A.map (TrivSqZeroExt.inlHom S S)
  obtain ⟨w, hwdef⟩ : ∃ w : Polynomial (DualNumber S), w = Polynomial.C DualNumber.eps * Polynomial.X ^ j :=
    ⟨_, rfl⟩
  have hw : w * w = 0 := by rw [hwdef]; exact sqZero_C_mul_X_pow _ DualNumber.eps_mul_eps j
  have hww : w * Polynomial.derivative w = 0 := by
    rw [hwdef]; exact sqZero_C_mul_X_pow_deriv _ DualNumber.eps_mul_eps j
  set I₂ : Ideal (DualNumber S) := I.comap (TrivSqZeroExt.fstHom S S S).toRingHom
  have hA₁p : A₁ ^ p = 0 := poly_pow_eq_zero (I := I₂) (fun x hx => dual_pow_eq_zero hIA.1 x hx)
    (fun n => by rw [Polynomial.coeff_map]; show (TrivSqZeroExt.inl (A.coeff n) : DualNumber S).fst ∈ I; simpa using hIA.2 n)
  have hB : A₁ + Polynomial.C DualNumber.eps * (Polynomial.X ^ j * A).map (TrivSqZeroExt.inlHom S S) = A₁ + w * A₁ := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hwdef, mul_assoc]
  have hN : calN p (A₁ + w * A₁) = calN p A₁ := calN_one_add_mul A₁ w hw hww hA₁p
  have hP : ∀ n, P p n (A₁ + w * A₁) = P p n A₁ := fun n => by
    show _ * (calN p _).coeff _ = _ * (calN p _).coeff _
    rw [hN]
  have hPP : Pprod p l (A₁ + w * A₁) = Pprod p l A₁ := by
    simp only [Pprod, hP]
  rw [hB, hPP, Pprod_map] at h
  have := congrArg TrivSqZeroExt.snd h
  rw [snd_dualOf, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl] at this
  exact this

/-- The `ε`-part of `P_n(A + ε u^j A')`: `-(1/n) [u^(n-1)] (u^j 𝒩)' = (n + 1 - j) P_(n+1-j)(A)`. -/
lemma eps_part_eq {I : Ideal S} {A : Polynomial S} (hIA : NilpHyp p I A) (j : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (n : ZMod p) ≠ 0) :
    -(algebraMap (ZMod p) S ((n : ZMod p)⁻¹)) *
        (Polynomial.derivative (Polynomial.X ^ j * calN p A)).coeff (n - 1) =
      ((n + 1 - j : ℕ) : S) * P p (n + 1 - j) A := by
  have hn' : algebraMap (ZMod p) S ((n : ZMod p)⁻¹) * (n : S) = 1 := by
    rw [← map_natCast (algebraMap (ZMod p) S) n, ← map_mul, inv_mul_cancel₀ hn, map_one]
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn1, Polynomial.coeff_X_pow_mul']
  have hcast : ((n - 1 : ℕ) : S) + 1 = (n : S) := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hn1]
  rw [hcast]
  split_ifs with hj
  · set m := n + 1 - j with hm
    have hm1 : 1 ≤ m := by omega
    have hmn : m - 1 = n - j := by omega
    by_cases hpm : p ∣ m
    · rw [← hmn, calN_coeff_eq_zero hIA.1 hIA.2 hm1 hpm]
      have : (m : S) = 0 := by
        rw [← map_natCast (algebraMap (ZMod p) S), (ZMod.natCast_eq_zero_iff m p).2 hpm, map_zero]
      rw [this]; ring
    · have hm0 : (m : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpm
      have hm' : (m : S) * algebraMap (ZMod p) S ((m : ZMod p)⁻¹) = 1 := by
        rw [← map_natCast (algebraMap (ZMod p) S) m, ← map_mul, mul_inv_cancel₀ hm0, map_one]
      rw [P, ← calN, hmn]
      linear_combination (-(calN p A).coeff (n - j)) * hn' + ((calN p A).coeff (n - j)) * hm'
  · have : n + 1 - j = 0 := by omega
    rw [this]; simp

/-- **Lemma 3.4 (d).** If `δ I ⊆ I` and `δ A ≡ u^j A'` modulo `u^p`, then `δ 𝒫_l(A)` is the sum over the factors with
`P_n` replaced by `(n + 1 - j) P_(n+1-j)`. -/
theorem nilpotentD_of_prime : NilpotentD p := by
  intro _ S _ _ I A hIA δ j hδ hδA k l hl
  classical
  have hV : ∀ n, (Polynomial.X ^ j * Polynomial.derivative A).coeff n ∈ I := fun n => by
    rw [Polynomial.coeff_X_pow_mul']; split_ifs
    · rw [Polynomial.coeff_derivative]; exact I.mul_mem_right _ (hIA.2 _)
    · exact I.zero_mem
  have h := dualOf_Pprod hIA δ hδ (Polynomial.X ^ j * Polynomial.derivative A) hV hδA l hl
  set ι := TrivSqZeroExt.inlHom S S
  have hB : A.map ι + Polynomial.C DualNumber.eps * (Polynomial.X ^ j * Polynomial.derivative A).map ι =
      A.map ι + Polynomial.C DualNumber.eps * (Polynomial.X ^ j * Polynomial.derivative (A.map ι)) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.derivative_map]
  have hN := calN_add_eps_deriv (p := p) (A.map ι) DualNumber.eps DualNumber.eps_mul_eps j
  have hcalN : calN p (A.map ι) = (calN p A).map ι := by
    rw [calN, calN, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]
  -- each factor
  have hfac : ∀ i : Fin k, P p (((i : ℕ) + 1) * p - l i) (A.map ι + Polynomial.C DualNumber.eps *
      (Polynomial.X ^ j * Polynomial.derivative (A.map ι))) =
      ι (P p (((i : ℕ) + 1) * p - l i) A) + DualNumber.eps *
        ι (((((i : ℕ) + 1) * p - l i + 1 - j : ℕ) : S) * P p (((i : ℕ) + 1) * p - l i + 1 - j) A) := by
    intro i
    set n := ((i : ℕ) + 1) * p - l i
    obtain ⟨h1, h2⟩ := natCast_sub_ne_zero (p := p) (i := (i : ℕ)) (hl i)
    have hn : (n : ZMod p) ≠ 0 := by rw [h1]; exact neg_ne_zero.2 h2
    have hn1 : 1 ≤ n := by
      by_contra hc; push Not at hc
      have : n = 0 := by omega
      rw [this, Nat.cast_zero] at hn; exact hn rfl
    rw [← eps_part_eq hIA j hn1 hn]
    show -(algebraMap (ZMod p) (DualNumber S) ((n : ZMod p)⁻¹)) * (calN p _).coeff (n - 1) = _
    have hmapd : Polynomial.derivative (Polynomial.X ^ j * (calN p A).map ι) =
        (Polynomial.derivative (Polynomial.X ^ j * calN p A)).map ι := by
      rw [← Polynomial.derivative_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [hN, hcalN, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, hmapd, Polynomial.coeff_map,
      ← algebraMap_comp_zmod ι]
    change _ = ι (-(algebraMap (ZMod p) S ((n : ZMod p)⁻¹)) * (calN p A).coeff (n - 1)) + _
    simp only [map_mul, map_neg]
    ring
  have h' : dualOf δ (Pprod p l A) = ∏ i : Fin k, (ι (P p (((i : ℕ) + 1) * p - l i) A) + DualNumber.eps *
      ι (((((i : ℕ) + 1) * p - l i + 1 - j : ℕ) : S) * P p (((i : ℕ) + 1) * p - l i + 1 - j) A)) := by
    rw [h, hB, Pprod]
    exact Finset.prod_congr rfl fun i _ => hfac i
  clear h
  have h := h'
  rw [prod_add_mul_sqZero DualNumber.eps DualNumber.eps_mul_eps univ] at h
  have := congrArg TrivSqZeroExt.snd h
  rw [snd_dualOf, TrivSqZeroExt.snd_add, ← map_prod, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl, zero_add,
    DualNumber.snd_mul, DualNumber.fst_eps, zero_mul, zero_add, DualNumber.snd_eps, one_mul] at this
  rw [this]
  have hfst : ∀ x : S, (ι x).fst = x := fun x => rfl
  simp only [← map_prod, ← map_mul, ← map_sum, hfst]
  exact sum_congr rfl fun i _ => mul_comm _ _

end PartDE

/-! ## Lemma 3.4 in the form of the statements -/

/-- **Lemma 3.4 (a)** for every prime `p`. -/
theorem nilpotentA (p : ℕ) : NilpotentA p := fun hp => @nilpotentA_of_prime p ⟨hp⟩ hp

/-- **Lemma 3.4 (b)** for every prime `p`. -/
theorem nilpotentB (p : ℕ) : NilpotentB p := fun hp => @nilpotentB_of_prime p ⟨hp⟩ hp

/-- **Lemma 3.4 (c)** for every prime `p`. -/
theorem nilpotentC (p : ℕ) : NilpotentC p := fun hp => @nilpotentC_of_prime p ⟨hp⟩ hp

/-- **Lemma 3.4 (d)** for every prime `p`. -/
theorem nilpotentD (p : ℕ) : NilpotentD p := fun hp => @nilpotentD_of_prime p ⟨hp⟩ hp

/-- **Lemma 3.4 (e)** for every prime `p`. -/
theorem nilpotentE (p : ℕ) : NilpotentE p := fun hp => @nilpotentE_of_prime p ⟨hp⟩ hp

end AlonTarsiFourP
