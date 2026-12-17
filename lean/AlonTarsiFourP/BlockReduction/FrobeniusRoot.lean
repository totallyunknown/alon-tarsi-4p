/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.BlockReduction.ProfileRepresentatives

/-!
# `Φ` at binary block circulants modulo `p` (the Frobenius root)

* `projSeed n`: the projection of polynomials in the seed variables onto the monomials of degree exactly `n` in every
  seed.
* `kappa_projB`: the substitution `X ↦ C(x)` takes the projection `Π` (degree `p^2` in every block) to `projSeed (p^2)`.
* `Rbar 𝓜 = -∑_(m ∈ 𝓜) h(m) a_m(L) + η a_(d𝟏)(L)` over `𝔽_p`, and `F'(C(x)) ≡ Rbar^p` modulo `p`.
* `phi_circ`: at binary seeds `x`, `Φ(C(x)) ≡ (projSeed p Rbar)(x)` modulo `p`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial

variable {d' p : ℕ} [hp : Fact p.Prime]

section Proj

variable {R : Type*} [CommSemiring R]

/-- The degree of a seed monomial in the seed `b`. -/
def sdeg (m : Blk d' × Fin p →₀ ℕ) (b : Blk d') : ℕ := m.sum fun e k => if e.1 = b then k else 0

/-- The projection onto the monomials of degree exactly `n` in every seed. -/
noncomputable def projSeed (n : ℕ) (P : MvPolynomial (Blk d' × Fin p) R) : MvPolynomial (Blk d' × Fin p) R :=
  ∑ m ∈ P.support, if ∀ b, sdeg m b = n then monomial m (P.coeff m) else 0

lemma coeff_projSeed (n : ℕ) (P : MvPolynomial (Blk d' × Fin p) R) (m : Blk d' × Fin p →₀ ℕ) :
    (projSeed n P).coeff m = if ∀ b, sdeg m b = n then P.coeff m else 0 := by
  classical
  rw [projSeed, coeff_sum, Finset.sum_eq_single m]
  · split_ifs <;> simp
  · intro m' _ hm'
    split_ifs
    · rw [coeff_monomial, if_neg hm']
    · rfl
  · intro hm; rw [notMem_support_iff.mp hm]; split_ifs <;> simp

lemma projSeed_add (n : ℕ) (P Q : MvPolynomial (Blk d' × Fin p) R) :
    projSeed n (P + Q) = projSeed n P + projSeed n Q := by
  ext m; rw [MvPolynomial.coeff_add, coeff_projSeed, coeff_projSeed, coeff_projSeed, MvPolynomial.coeff_add]
  split_ifs <;> simp

lemma projSeed_sum (n : ℕ) {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Blk d' × Fin p) R) :
    projSeed n (∑ i ∈ s, P i) = ∑ i ∈ s, projSeed n (P i) := by
  ext m; simp only [coeff_projSeed, coeff_sum]; split_ifs <;> simp

lemma projSeed_monomial (n : ℕ) (m : Blk d' × Fin p →₀ ℕ) (c : R) :
    projSeed n (monomial m c) = if ∀ b, sdeg m b = n then monomial m c else 0 := by
  ext m'
  rw [coeff_projSeed, coeff_monomial]
  by_cases h : m = m'
  · subst h; split_ifs <;> simp_all
  · rw [if_neg h]; split_ifs <;> simp [coeff_monomial, h]

end Proj

/-- The position map `v ↦ (blk v, c - r)`. -/
def posMap (v : Vup d' p) : Blk d' × Fin p := (blk v, dPos v)

lemma kappa_eq_rename : (kappa : MvPolynomial (Vup d' p) ℤ →ₐ[ℤ] SeedR d' p) = rename posMap := by
  apply MvPolynomial.algHom_ext
  intro v
  simp [kappa, posMap]

lemma sdeg_mapDomain (E : Vup d' p →₀ ℕ) (b : Blk d') : sdeg (E.mapDomain posMap) b = bdeg E b := by
  classical
  rw [sdeg, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> rfl), bdeg, Finset.sum_filter]
  rfl

lemma kappa_projB (P : MvPolynomial (Vup d' p) ℤ) : kappa (projB P) = projSeed (p ^ 2) (kappa P) := by
  classical
  rw [kappa_eq_rename]
  conv_rhs => rw [P.as_sum]
  rw [projB, map_sum, map_sum, projSeed_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [rename_monomial, projSeed_monomial]
  simp only [sdeg_mapDomain]
  split_ifs <;> simp [rename_monomial]

/-! ### Reduction modulo `p` -/

variable (d' p) in
/-- The seed polynomials over `𝔽_p`. -/
abbrev SeedP := MvPolynomial (Blk d' × Fin p) (ZMod p)

/-- The reduction modulo `p`. -/
noncomputable def red : SeedR d' p →+* SeedP d' p := MvPolynomial.map (Int.castRingHom (ZMod p))

/-- `Rbar = -∑_(m ∈ 𝓜) h(m) a_m(L) + η a_(d𝟏)(L)` over `𝔽_p`. -/
noncomputable def Rbar (𝓜 : Finset (Prof p ((d' + 1) * p))) : SeedP d' p :=
  -∑ m ∈ 𝓜, C ((hZ d' p m : ZMod p)) * red (aCoef (Lc d' p) (fun c => (m c : ℕ))) +
    C ((etaZ d' p : ZMod p)) * red (aCoef (Lc d' p) (fun _ => d' + 1))

lemma red_intCast (z : ℤ) : red (z : SeedR d' p) = C (z : ZMod p) := by
  rw [red, map_intCast]
  exact (map_intCast (C : ZMod p →+* SeedP d' p) z).symm

lemma red_kappaF' (H : SecHyp d' p) {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜) :
    red (kappa (divPolyB (Flow (UB d' p) p) ((p : ℤ) ^ ((d' + 2).choose 2 + 1)))) = Rbar 𝓜 ^ p := by
  obtain ⟨β, hβ⟩ := kappa_F' H h𝓜
  rw [hβ]
  have hp0 : red ((p : SeedR d' p)) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  rw [show Rbar 𝓜 ^ p = frobenius (SeedP d' p) p (Rbar 𝓜) from (frobenius_def _ _).symm, Rbar]
  simp only [map_add, map_mul, map_sub, map_one, map_sum, map_neg, hp0, zero_mul, zero_add, zero_sub, map_pow,
    red_intCast, frobenius_def]
  simp only [← C_pow, ZMod.pow_card]
  ring

lemma cast_eval (y : Blk d' × Fin p → ℤ) (Q : SeedR d' p) :
    ((eval y Q : ℤ) : ZMod p) = eval (fun i => (y i : ZMod p)) (red Q) := by
  rw [red, eval_map]
  change Int.castRingHom (ZMod p) (eval₂ (RingHom.id ℤ) y Q) = _
  rw [eval₂_comp_left]
  rfl

lemma red_projSeed (n : ℕ) (Q : SeedR d' p) : red (projSeed n Q) = projSeed n (red Q) := by
  ext m
  rw [red, coeff_map, coeff_projSeed, coeff_projSeed, coeff_map]
  split_ifs <;> simp

lemma projSeed_expand (R : SeedP d' p) : projSeed (p ^ 2) (expand p R) = expand p (projSeed p R) := by
  classical
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, projSeed_sum, projSeed_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [expand_monomial, projSeed_monomial, projSeed_monomial]
  have hs : ∀ b, sdeg (p • m) b = p * sdeg m b := by
    intro b
    simp only [sdeg]
    rw [Finsupp.sum_smul_index (fun _ => by split_ifs <;> rfl), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun e _ => ?_
    split_ifs <;> simp
  have hiff : (∀ b, sdeg (p • m) b = p ^ 2) ↔ ∀ b, sdeg m b = p := by
    simp only [hs, sq]
    exact forall_congr' fun b => ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.out.pos h, fun h => by rw [h]⟩
  by_cases h : ∀ b, sdeg m b = p
  · rw [if_pos (hiff.mpr h), if_pos h, expand_monomial]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, map_zero]

/-- The binary point of the seeds `x`. -/
def seedPt {R : Type*} [Zero R] [One R] (x : Blk d' → Finset (Fin p)) : Blk d' × Fin p → R :=
  fun e => if e.2 ∈ x e.1 then 1 else 0

lemma eval_expand_seedPt (x : Blk d' → Finset (Fin p)) (R : SeedP d' p) :
    eval (seedPt x) (expand p R) = eval (seedPt x) R := by
  change eval₂Hom (RingHom.id _) (seedPt x) (bind₁ (fun i => X i ^ p) R) = eval₂Hom (RingHom.id _) (seedPt x) R
  rw [eval₂Hom_bind₁]
  congr 2
  funext e
  simp only [map_pow, eval₂Hom_X', seedPt]
  split_ifs <;> simp [zero_pow hp.out.ne_zero]

/-- **`Φ` at binary block circulants.** `Φ(C(x)) ≡ (projSeed p Rbar)(x)` modulo `p`. -/
theorem phi_circ (H : SecHyp d' p) {𝓜 : Finset (Prof p ((d' + 1) * p))} (h𝓜 : ProfReps 𝓜)
    (x : Blk d' → Finset (Fin p)) :
    ((eval (binPt (circS x)) (PhiU d' p) : ℤ) : ZMod p) = eval (seedPt x) (projSeed p (Rbar 𝓜)) := by
  have h1 : (binPt (circS x) : Vup d' p → ℤ) = (seedPt x) ∘ posMap := by
    funext v
    by_cases h : dPos v ∈ x (blk v) <;> simp [binPt, circS, seedPt, posMap, h]
  have h2 : eval (binPt (circS x)) (PhiU d' p) = eval (seedPt x) (kappa (PhiU d' p)) := by
    rw [h1, kappa_eq_rename, eval_rename]
  rw [h2, PhiU, kappa_projB, cast_eval, red_projSeed, red_kappaF' H h𝓜, ← expand_zmod, projSeed_expand]
  have h3 : (fun i => ((seedPt x i : ℤ) : ZMod p)) = seedPt x := by
    funext e; simp only [seedPt]; split_ifs <;> simp
  rw [h3, eval_expand_seedPt]

end AlonTarsiFourP
