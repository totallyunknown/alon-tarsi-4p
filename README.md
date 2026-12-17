# Cyclic determinant coefficients, a congruence at orders 4p, and the Alon-Tarsi conjecture at order 124

Nils Juenemann. Preprint, December 2026.

The Alon-Tarsi conjecture says that for every even n the numbers of even and odd Latin squares of order n differ;
equivalently, the coefficient D_n of x_11 x_12 ... x_nn in det(X)^n is nonzero. The paper proves

    D_4p ≡ 864 p^17 c_p (mod p^18)

for every prime p ≥ 7, where c_p is an explicit fourfold correlation over F_p of the coefficients of the integral
polynomial (det(Y)^p - det(y_ij^p))/p for a 4 x 4 matrix Y of indeterminates. A computation gives c_31 = 1, so the
conjecture holds at order 124, the smallest even order not covered by earlier results, and with the result at orders 2p
at every even order up to 206. The values for 7 ≤ p ≤ 31 are

| p | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|
| c_p | 0 | 3 | 11 | 0 | 16 | 7 | 18 | 1 |
| D_4p/p^17 mod p | 0 | 7 | 1 | 0 | 11 | 22 | 8 | 27 |

The proof rests on an explicit product formula for the cyclic determinant coefficients at every border dp, 1 ≤ d < p.
It also shows that the common p-adic factor of the weighted determinant coefficients is sharp for every border up to
p(p-1), which determines the p-Schaper numbers of the corresponding rectangular partitions. A block reduction for all
even d gives p^(2k^2+5k) | D_2kp for k ≥ 3 and p > 2k + 1, and c_p is the residue of a single integer sequence T_n
that does not depend on p.

| File | Content |
|---|---|
| `Cyclic-determinant-coefficients-a-congruence-at-orders-4p-and-the-Alon-Tarsi-conjecture-at-order-124.pdf` | the preprint |
| `paper/` | LaTeX sources |
| `tex/` | build rules and style file of the paper |
| `code/` | the programs of Section 7 and a checker for the class tables; `code/README.md` explains how to reproduce Theorem 1.2, Table 3 and Corollary 1.3 |
| `data/` | the class values C(B) for the eight primes 7 ≤ p ≤ 31, from all programs |
| `lean/` | Lean 4 formalisation (Lean 4.34.0, Mathlib v4.34.0), library `AlonTarsiFourP`; `lean/README.md` lists the formalised statements |

## Formalisation

All numbered statements of Sections 2 to 8, Theorems 1.1, 1.2, 1.4 and 1.5 and Corollary 1.3 are formalised in Lean 4.
There is no `sorry`, and every formalised statement depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Two inputs are not formalised: the class values of `data/`, computed by the programs of `code/`, enter the
formal proofs of Theorem 1.2 and Corollary 1.3 as explicit hypotheses; and the identification of the common factor with
the p-Schaper number (Corollary 3.18) is taken from the literature. The consequence of Corollary 1.3 for the orders up to
206 rests on the cited result at orders 2p. The version cited in the preprint is tag `alon-tarsi-4p-v1` of
https://github.com/totallyunknown/alon-tarsi-4p.

## Building

```
make -C paper                                        # the PDF (needs tectonic)
make -C code check                                   # checks the class tables (seconds)
cd lean && lake exe cache get && lake build && lake env lean Verify.lean
```

`Verify.lean` prints the formalised statements and their axioms. Recomputing the class values from scratch is described
in `code/README.md` (under 80 minutes at p = 31 on a laptop with four threads).

## Licence

The Lean sources (`lean/LICENSE`) and the programs in `code/` are released under the Apache License 2.0. The modules that
are copied from earlier libraries of the author are listed in `lean/README.md`.

AI tools (Claude by Anthropic and Codex by OpenAI) were used in the course of this research, as stated in the paper.
