/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Basic.Defs

/-!
# Statements of the results of Sections 2 and 3

Each result of Sections 2 and 3 that is used elsewhere is stated here as a proposition, so that later sections can
refer to a fixed statement. The theorem proving a statement lives in the file of the respective section and is named
in its docstring here; a statement that is not (yet) proved enters other proofs only as an explicit hypothesis.

Numbering as in the paper. Throughout, `p` is an odd prime, `b = p - 1`, and moment polynomials live in
`MvPolynomial (Fin p) (ZMod p)` with `X i = Y_i`.
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

/-! ## Section 2 -/

/-- **Proposition 2.4.** Let `Y` be an `n × n` matrix of elements of an abelian group `Γ` of exponent `p` and
`X_ij = Y_ij - 1` in the integral group ring. Then `det(X)^s ∈ p^(B_n(s)) ℤ[Γ]`. -/
def GroupRingStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Γ : Type) [CommGroup Γ], (∀ γ : Γ, γ ^ p = 1) → ∀ (n s : ℕ) (Y : Matrix (Fin n) (Fin n) Γ),
    ∃ Z : MonoidAlgebra ℤ Γ,
      (Matrix.of fun i j => (MonoidAlgebra.of ℤ Γ (Y i j) - 1 : MonoidAlgebra ℤ Γ)).det ^ s =
        (p : MonoidAlgebra ℤ Γ) ^ B p n s * Z

/-- **Lemma 2.5.** Over a field `K` of characteristic `p`, a linear change of variables `z ↦ Gz` multiplies the
coefficient of `z_1^b ⋯ z_n^b` by `det(G)^b`, for every polynomial `F`. -/
def TopCoefficientStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (K : Type) [Field K] [CharP K p] (n : ℕ) (G : Matrix (Fin n) (Fin n) K) (F : MvPolynomial (Fin n) K),
    (aeval (fun i => ∑ k, C (G i k) * X k) F).coeff (Finsupp.equivFunOnFinite.symm fun _ => p - 1) =
      G.det ^ (p - 1) * F.coeff (Finsupp.equivFunOnFinite.symm fun _ => p - 1)

/-- **Lemma 2.6.** For even `d ≥ 2` and a prime `p > d + 1`, `p^(q+1)` divides `G_dp(dJ_p)`, `q = binom(d+1, 2)`. -/
def ConstantTableStatement : Prop :=
  ∀ p d : ℕ, p.Prime → Even d → 2 ≤ d → d + 1 < p →
    (p : ℤ) ^ ((d + 1).choose 2 + 1) ∣ G (d * p) (constTable p d)

/-! ## Section 3.1 and 3.2: circulants and covariance -/

/-- **Equation (3.1)**, in characteristic `p`: `det C(x) = x̄^p` for a seed `x` over a commutative ring of
characteristic `p` (for integral seeds this is `det C(x) ≡ x̄^p mod p`). -/
def CircDetStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [CharP S p] (x : Fin p → S),
    (Matrix.of fun i j : Fin p => x (j - i)).det = (∑ j, x j) ^ p

/-- **Lemma 3.1 (covariance).** `H_s(xu) = ū^s H_s(x)` in `R[u]`, with `R` the truncated ring of the seed variables and
`u` a seed of independent variables. -/
def CovarianceStatement (p s : ℕ) : Prop :=
  aeval (seedMul (fun j => C (mkT (Fin p) p (X j))) (fun j => (X j : MvPolynomial (Fin p) (TruncRing (Fin p) p))))
      (H p s) =
    (∑ j : Fin p, (X j : MvPolynomial (Fin p) (TruncRing (Fin p) p))) ^ s * C (mkT (Fin p) p (H p s))

/-! ## Section 3.3: moments -/

/-- **Equation (3.2) (lowering equations).** `D_k H_s = 0` for `1 ≤ k ≤ b`, in the truncated moment ring. -/
def LoweringStatement (p s : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ p - 1 → trunc p (lowering p k (Hmom p s)) = 0

/-- **Corollary 3.3.** A nonzero element of `𝒦_d` does not vanish on the seeds supported on any set of `d + 1`
positions. -/
def SupportStatement (p d : ℕ) : Prop :=
  ∀ F ∈ kernelSpace p d, F ≠ 0 → ∀ S : Finset (Fin p), S.card = d + 1 →
    trunc p (restrictSeeds p S (ofMoments p F)) ≠ 0

/-! ## Section 3.4: Lemma 3.4 -/

section Nilpotent

variable (p : ℕ) {S : Type} [CommRing S] [Algebra (ZMod p) S]

/-- `𝒩(u) = A(u)^b A'(u)`. -/
noncomputable def calN (A : Polynomial S) : Polynomial S := A ^ (p - 1) * Polynomial.derivative A

/-- The Vandermonde product `Δ(u) = ∏_{i<j} (u_j - u_i)`. -/
noncomputable def vandermonde (k : ℕ) : MvPolynomial (Fin k) S :=
  ∏ i : Fin k, ∏ j ∈ Ioi i, (X j - X i)

/-- The hypotheses of Lemma 3.4: `I` is an ideal in which every element has vanishing `p`-th power, and the
coefficients of `A` lie in `I`. -/
def NilpHyp (I : Ideal S) (A : Polynomial S) : Prop :=
  (∀ x ∈ I, x ^ p = 0) ∧ ∀ n, A.coeff n ∈ I

/-- **Lemma 3.4 (a).** `Δ(u)^p` divides `∏_i 𝒩(u_i)` and `A(u_i)^b C(u_i) ∏_{j ≠ i} 𝒩(u_j)`. -/
def NilpotentA : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (I : Ideal S) (A : Polynomial S), NilpHyp p I A → ∀ k : ℕ,
    (vandermonde k ^ p ∣ ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A)) ∧
    ∀ (Cp : Polynomial S) (i : Fin k), vandermonde k ^ p ∣
      Polynomial.aeval (X i : MvPolynomial (Fin k) S) (A ^ (p - 1) * Cp) *
        ∏ j ∈ univ.erase i, Polynomial.aeval (X j : MvPolynomial (Fin k) S) (calN p A)

/-- **Lemma 3.4 (b).** `[∏_i u_i^(b - l_i)] ∏_i 𝒩(u_i)/Δ(u)^p = (∏_i l_i) 𝒫_l(A)` for `1 ≤ l_i ≤ b`; `𝒫_l` is
alternating in `l`; and `∏_i P_(n_i)(A) = 0` if `n_i > 0`, `p ∤ n_i` and `∑_i ⌊n_i/p⌋ < binom(k, 2)`. -/
def NilpotentB : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (I : Ideal S) (A : Polynomial S), NilpHyp p I A → ∀ k : ℕ,
    (∀ (l : Fin k → ℕ) (Q : MvPolynomial (Fin k) S), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) →
      ∏ i : Fin k, Polynomial.aeval (X i : MvPolynomial (Fin k) S) (calN p A) = vandermonde k ^ p * Q →
      Q.coeff (Finsupp.equivFunOnFinite.symm fun i => p - 1 - l i) =
        algebraMap (ZMod p) S (∏ i, (l i : ZMod p)) * Pprod p l A) ∧
    (∀ (l : Fin k → ℕ) (σ : Equiv.Perm (Fin k)), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) →
      Pprod p (l ∘ σ) A = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • Pprod p l A) ∧
    (∀ n : Fin k → ℕ, (∀ i, 0 < n i ∧ ¬ p ∣ n i) → ∑ i, n i / p < k.choose 2 → ∏ i, P p (n i) A = 0)

/-- **Lemma 3.4 (c).** `𝒫_l(A)` depends only on `A` modulo `u^p`, among polynomials with coefficients in `I`. -/
def NilpotentC : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (I : Ideal S) (A A₂ : Polynomial S), NilpHyp p I A →
    NilpHyp p I A₂ → (∀ n < p, A.coeff n = A₂.coeff n) → ∀ (k : ℕ) (l : Fin k → ℕ),
      (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) → Pprod p l A = Pprod p l A₂

/-- **Lemma 3.4 (d).** If `δ I ⊆ I` and `δ A ≡ u^j A'` modulo `u^p`, then `δ 𝒫_l(A)` is the sum over the factors of
`𝒫_l(A)` with the factor `P_n` replaced by `(n + 1 - j) P_(n+1-j)` (zero if `n + 1 - j ≤ 0` or `p ∣ n + 1 - j`). -/
def NilpotentD : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (I : Ideal S) (A : Polynomial S), NilpHyp p I A →
    ∀ (δ : Derivation (ZMod p) S S) (j : ℕ), (∀ x ∈ I, δ x ∈ I) →
      (∀ n < p, δ (A.coeff n) = (Polynomial.X ^ j * Polynomial.derivative A).coeff n) →
      ∀ (k : ℕ) (l : Fin k → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) →
        δ (Pprod p l A) = ∑ i : Fin k, (∏ i' ∈ univ.erase i, P p (((i' : ℕ) + 1) * p - l i') A) *
          ((((((i : ℕ) + 1) * p - l i) + 1 - j : ℕ) : S) * P p ((((i : ℕ) + 1) * p - l i) + 1 - j) A)

/-- **Lemma 3.4 (e).** If `δ I ⊆ I` and `δ A ≡ u^j A` modulo `u^p`, then `δ 𝒫_l(A) = 0`. -/
def NilpotentE : Prop :=
  p.Prime → ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (I : Ideal S) (A : Polynomial S), NilpHyp p I A →
    ∀ (δ : Derivation (ZMod p) S S) (j : ℕ), (∀ x ∈ I, δ x ∈ I) →
      (∀ n < p, δ (A.coeff n) = (Polynomial.X ^ j * A).coeff n) →
      ∀ (k : ℕ) (l : Fin k → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) → δ (Pprod p l A) = 0

end Nilpotent

/-! ## Section 3.5: the lowering kernel -/

/-- **Theorem 3.6.** The forms `𝒫_l(A)`, `1 ≤ l_1 < ⋯ < l_d ≤ b`, form a basis of `𝒦_d`. -/
def KernelBasisStatement (p d : ℕ) : Prop :=
  LinearIndependent (ZMod p) (fun l : basisIndex p d => basisForm p (l : Fin d → ℕ)) ∧
    Submodule.span (ZMod p) (basisForm p '' (basisIndex p d : Set (Fin d → ℕ))) = kernelSpace p d

/-- The exponent vector of `Y_0^d Y_1^b ⋯ Y_d^b`. -/
noncomputable def topExp (p d : ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) = 0 then d else if (i : ℕ) ≤ d then p - 1 else 0

/-- **Corollary 3.7.** `[Y_0^d Y_1^b ⋯ Y_d^b] 𝒫_(1,...,d)(A) = (-1)^d/d!`. -/
def TopCoeffStatement (p d : ℕ) : Prop :=
  (basisForm p (topIndex d)).coeff (topExp p d) = (-1) ^ d * ((d ! : ℕ) : ZMod p)⁻¹

/-! ## Section 3.8: the product formula and the operators `R`, `T` -/

/-- **Theorem 3.13.** `H_dp = ε_d P_b(A) P_(2b)(A) ⋯ P_(db)(A)` in the truncated ring of the seed variables. -/
def ProductFormulaStatement (p d : ℕ) : Prop :=
  H p (d * p) = trunc p (C (epsilon d : ZMod p) * Pprod p (topIndex d) (seedMomentSeries p))

/-- **Theorem 3.13**, in the moment variables: `H_dp = ε_d 𝒫_(1,...,d)(A)`. -/
def ProductFormulaMomentStatement (p d : ℕ) : Prop :=
  Hmom p (d * p) = C (epsilon d : ZMod p) * basisForm p (topIndex d)

/-- **Corollary 3.14.** `R H_dp = 0` in the truncated moment ring. -/
def RaisingStatement (p d : ℕ) : Prop := trunc p (raising p (Hmom p (d * p))) = 0

/-- **Lemma 3.15.** `R` and `T` map `𝒦_d` into itself. -/
def StableStatement (p d : ℕ) : Prop :=
  ∀ F ∈ kernelSpace p d, trunc p (raising p F) ∈ kernelSpace p d ∧ trunc p (opT p F) ∈ kernelSpace p d

/-- **Equation (3.5).** For `1 ≤ l_i ≤ b` with `∑_i l_i = q + k` and `k < p`,
`R^k 𝒫_l = (-1)^k k! det(binom(l_i - 1, j - 1)) Π` with `Π = 𝒫_(1,...,d)`. -/
def RaisingPowerStatement (p d : ℕ) : Prop :=
  ∀ (l : Fin d → ℕ) (k : ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ p - 1) → ∑ i, l i = (d + 1).choose 2 + k → k < p →
    trunc p ((⇑(raising p))^[k] (basisForm p l)) =
      C ((-1) ^ k * (k ! : ZMod p) *
        (Matrix.of fun i j : Fin d => (((l i - 1).choose (j : ℕ) : ℕ) : ZMod p)).det) *
        basisForm p (topIndex d)

/-! ## Section 3.10: support sums -/

/-- **Corollary 3.19.** For `1 ≤ s ≤ bp`, `s = db + r` with `0 ≤ d ≤ b`, `1 ≤ r ≤ b`, and `|S| = d + 1`, the sum
of `h_s(m)` over the profiles with support `S` is `0` if `r < d` and `ε_d r!/d!` if `r ≥ d`. -/
def SupportSumsStatement (p : ℕ) : Prop :=
  ∀ s d r : ℕ, 1 ≤ s → s ≤ (p - 1) * p → d ≤ p - 1 → 1 ≤ r → r ≤ p - 1 → s = d * (p - 1) + r →
    ∀ S : Finset (Fin p), S.card = d + 1 →
      ∑ m ∈ (profiles p s).filter (fun m => seedSupport m = S), hcoef p s m =
        if r < d then 0 else (epsilon d : ZMod p) * (r ! : ZMod p) * ((d ! : ℕ) : ZMod p)⁻¹

/-- **Corollary 3.20.** For `1 ≤ d ≤ b`, `|S| = d + 1` and `a ∈ 𝔽_p`, the sum of `h_dp(m)` over the profiles with
support `S` and index moment `a` is `ε_d (1_(a=0) - q)`. -/
def IndexMomentsStatement (p : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ p - 1 → ∀ (S : Finset (Fin p)), S.card = d + 1 → ∀ a : ZMod p,
    ∑ m ∈ (profiles p (d * p)).filter (fun m => seedSupport m = S ∧ indexMoment m = a), hcoef p (d * p) m =
      (epsilon d : ZMod p) * ((if a = 0 then 1 else 0) - (((d + 1).choose 2 : ℕ) : ZMod p))

end AlonTarsiFourP
