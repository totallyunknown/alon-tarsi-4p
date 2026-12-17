# Lean formalisation: Cyclic determinant coefficients, a congruence at orders 4p, and the Alon-Tarsi conjecture at order 124

A Lean 4 formalisation, with Mathlib, of the paper "Cyclic determinant coefficients, a congruence at orders 4p, and the
Alon-Tarsi conjecture at order 124". Lean and Mathlib are at version 4.34.0.

Status: complete. Every numbered statement of Sections 2 to 8, Theorems 1.1, 1.2, 1.4 and 1.5 and Corollary 1.3 are
formalised without `sorry`, and every formalised statement depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound` (`Verify.lean` prints them). The formal statements use the coefficient `D_n` of `x_11 ... x_nn` in
`det(X)^n` and, for Corollary 1.3, the difference `L^e_n - L^o_n`, linked by a formal proof of Janssen's identity.

## Main results

`AlonTarsiFourP/Main.lean`:

| Paper | Lean | Hypotheses |
|---|---|---|
| Theorem 1.1: `p^17 ∣ D_4p` and `D_4p/p^17 ≡ 864 c_p (mod p)` for every prime `p ≥ 7` | `theorem_1_1` | none |
| Theorem 1.2: `c_p` and `D_4p/p^17 mod p` for `7 ≤ p ≤ 31` | `theorem_1_2` | the computed class values `ClassValues7`, ..., `ClassValues31` |
| Corollary 1.3: `D_124 ≡ 27 · 31^17 (mod 31^18)`, `v_31(D_124) = 17`, `D_124 ≠ 0`, `L^e_124 ≠ L^o_124` | `corollary_1_3` | `ClassValues31` |
| Corollary 4.8: `p^(2k^2+5k) ∣ D_2kp` for `k ≥ 3`, `p > 2k + 1` | `corollary_4_8` | none |
| Proposition 8.1: `c_p ≡ -T_(p-1)/45`, `D_4p/p^17 ≡ -(96/5) T_(p-1)` | `proposition_8_1` | none |

The only hypotheses are computer data: `ClassValuesP` states that the four-colour sum `𝒞(B)` has the computed value at
each class representative `B` of the table for the prime `P` (Table 3 of the paper for `P = 31`). From these values the
formal proof derives the multiplicities `24/h_B`, the covering of the ordered pairs by the classes (checked by kernel
evaluation, `decide +kernel`), `c_p`, `D_4p/p^17 mod p` and Corollary 1.3. Proposition 7.4, the formula that the
programs evaluate, is formalised; the programs are not. Corollary 3.18 is formalised for the `p`-adic valuation of the
greatest common divisor of the weighted coefficients `G_s(T)`; its identification with the `p`-Schaper number of the
rectangular partition is taken from the literature, as is the consequence of Corollary 1.3 for the orders up to 206.

`Verify.lean` lists about one hundred formalised statements with the paper statement they formalise.

## Libraries

| Library | Content | Origin |
|---|---|---|
| `AlonTarsiFourP` | the formalisation of this paper (196 modules, root `AlonTarsiFourP.lean`, main results `AlonTarsiFourP/Main.lean`; layout below) | this paper |
| `Common` | Latin squares, weighted permanents, permanent and determinant formulas | copied unchanged from the formalisation of "The Alon-Tarsi conjecture at orders 2p" |
| `AlonTarsiOrders` | unipotent squares, Janssen's identity, circuit polynomials, matrix-tree, BEST, Lucas | copied unchanged, same origin |
| `AlonTarsiConstants` | coefficients of determinant powers, the transport bound (Theorem 2.4 there) | copied unchanged from the formalisation of "The Alon-Tarsi constants of orders 11 to 16" |
| `AlonTarsiTwoP` | group determinants, `p`-content, Frobenius roots | copied unchanged from the formalisation of "The Alon-Tarsi conjecture at orders 2p" |

## Layout

| Folder of `AlonTarsiFourP/` | Content |
|---|---|
| `Basic` | shared definitions (weighted coefficients, seeds, moments, `P_n(A)`, lowering kernel, residue weight, colour sum, `c_p`), statements of Sections 2 and 3, general tools |
| `WeightedCoefficients` | Section 2: transport bound, group rings, top coefficients, the constant table |
| `CyclicForms` | Section 3: covariance, lowering equations, Lemma 3.4, the lowering kernel, several blocks and long cycles, norm reduction, alternating formula, pairing, product formula, other borders, sharpness, support sums, index moments |
| `BlockReduction` | Section 4: lower block, rotations, Frobenius root, double star, phase weights, Corollary 4.8 |
| `Residue` | Section 5: the derivation, constancy, the trivial seeds |
| `FourColours` | Section 6: square zero, extraction, four colours, quotient coefficients, weight `9b`, the phase functional, classes, ranks, equidistribution |
| `Computation` | Section 7: weights, pairs of rows, the block formula, the class tables and Theorem 1.2, the order 124 |
| `UniversalSequence` | Section 8: Proposition 8.1 |
| `Assembly` | Theorem 1.1, Corollary 1.3 and Corollary 4.8 from the sections |

## Deviations from the paper proofs

The statements are those of the paper; several proofs take other routes, for example:

- Lemma 2.5 through transvections; Proposition 2.2 from the transport bound of the orders 11 to 16 paper.
- (3.1) without Fourier diagonalisation (`C(x) = x̄ + N` with `N^p = 0`).
- Lemma 3.4 (a) by splitting off one divided difference at a time; (c), (d), (e) with dual numbers instead of derivatives
  in an auxiliary variable.
- Theorem 3.6 with a triangular pairing matrix instead of the dimension count.
- Lemma 4.4 from an exact identity over `ℤ` (block identity and Sylvester's theorem on the ring of circulants) instead of
  a chart and the injectivity of Frobenius; the steps of Theorem 4.6 on binary `d × d` arrays, with the further row as
  row 1 and the `p`-th power terms removed by a sign-reversing involution.
- Lemma 5.1 with dual numbers; the phase functional `ℱ_G` is defined directly through the moment series, with the
  moments of the normalised seeds as formal variables.
- Lemma 6.2 by inclusion and exclusion over all sixteen positions; (6.1) pairwise by Taylor expansion.
- Theorem 4.6 is stated with the reduced moment representative of the cyclic form; by Lemma 4.5 this is the paper's
  statement.

## Build

    lake exe cache get       # Mathlib build files
    lake build
    lake env lean Verify.lean
