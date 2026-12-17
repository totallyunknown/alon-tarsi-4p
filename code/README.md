# Ancillary programs and data

These files accompany "Cyclic determinant coefficients, a congruence at orders 4p, and the Alon-Tarsi conjecture at order
124" (Nils Juenemann, 2026). They reproduce Theorem 1.2 (the values of c_p and of D_{4p}/p^17 modulo p for 7 <= p <= 31),
Table 3 and the arithmetic of Corollary 1.3. Section numbers, equation numbers and statements refer to the paper.

## Contents

| File | Content |
|---|---|
| `blocks.cpp` | Program 1: the colour sum C(B) of every affine class B by Proposition 7.4, block by block over the normalised first colour (590 blocks at p = 31). |
| `minors.cpp` | Program 2: the same reduction through the 2 x 2 minors of the paired rows, with another fixed colour, the opposite orientation of the blocks and the opposite order of the pairs. |
| `full.cpp` | Program 3, p = 7, 11, 13: sums over all six coordinates of the pair sum at once; also evaluates the classes with two equal colours (they vanish, Lemma 6.8(a)). |
| `sum_classes.cpp` | Checks a class table (representatives, multiplicities 24/h_B, coverage of the ordered pairs (x, y) of (6.4), agreement of the programs) and evaluates (6.5). |
| `Makefile` | Builds all programs for the eight primes; `make check` runs `sum_classes` on all tables. |
| `../data/classes-P.tsv` | Class values for P = 7, 11, 13, 17, 19, 23, 29, 31: class index, representative B = {a, b, c, d}, multiplicity 24/h_B, and C(B) mod P from program 1, program 2 and (for P <= 13) program 3. |

## Quick check (seconds)

```sh
make sum_classes
make check
```

Expected output, one line per prime (c_p and the digit D_{4p}/p^17 mod p of Theorem 1.2), and for p = 31 the residue
6 = D_124 / (124! 123! 31^10) mod 31 of Corollary 1.3:

```
p 7 classes 2 programs 3 pairs 20 weighted sum 0 c_p 0 digit 0
p 11 classes 4 programs 3 pairs 72 weighted sum 492 c_p 3 digit 7
p 13 classes 7 programs 3 pairs 110 weighted sum 652 c_p 11 digit 1
p 17 classes 11 programs 2 pairs 210 weighted sum 1530 c_p 0 digit 0
p 19 classes 14 programs 2 pairs 272 weighted sum 2796 c_p 16 digit 11
p 23 classes 20 programs 2 pairs 420 weighted sum 3972 c_p 7 digit 22
p 29 classes 33 programs 2 pairs 702 weighted sum 10596 c_p 18 digit 8
p 31 classes 38 programs 2 pairs 812 weighted sum 11748 c_p 1 digit 27
124! 123! / 31^7 = 20, D_124 / (124! 123! 31^10) = 6 (mod 31)
```

## Recomputing the class values

Each of `blocks.cpp` and `minors.cpp` is compiled for one prime with `-DPRIME=P`. The first argument is the number of
threads; two further arguments `FIRST LAST` restrict the run to the classes FIRST <= index < LAST, so the 38 classes at
p = 31 can be split over several runs or machines.

```sh
make blocks31 minors31 full
./blocks31 4 > blocks31.tsv          # all 38 classes; stderr ends with "p 31 c 1 digit 27"
./minors31 4 0 10 > minors31-a.tsv   # classes 0 to 9, and so on
./full 13 > full13.tsv               # program 3 at p = 13
```

Output columns of programs 1 and 2: `index a b c d mult rows N term`, with N = C(B) mod p and term = -mult N mod p, so that
c_p is the sum of the terms (6.5). The column N is the class value in `../data/classes-P.tsv`. Program 3 prints the
colouring (u0, u1, u2, u3) instead of the class index and includes the classes with two equal colours, whose N is 0.

Running times on a laptop with four threads: program 1 takes about 6 seconds at p = 17, 18 seconds at p = 19 and one to two
minutes per class at p = 31 (under 80 minutes for all 38 classes); program 2 is comparable (about 130 seconds per class at
p = 31). Program 3 takes about 45 seconds at p = 13 on one thread. Program 1 at p = 31 uses about 100 MB of memory.

## Scope

All three programs evaluate the four-colour sum (1.1) through the row-pair formula of Lemma 7.3 and Proposition 7.4; programs 1
and 2 implement the same reduction in two independent ways, and program 3 agrees with them at p = 7, 11, 13. The programs
are not formalised. The formal proofs (the Lean sources accompanying the paper) take the class values of `../data` as
hypotheses and derive from them the multiplicities, the coverage of the ordered pairs, the values of c_p and of
D_{4p}/p^17, and Corollary 1.3.

## License

Apache License 2.0. Copyright 2026 Nils Juenemann.
