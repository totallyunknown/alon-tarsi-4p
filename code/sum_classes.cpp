// Copyright 2026 Nils Juenemann. Licensed under the Apache License, Version 2.0.
//
// Ancillary program for "Cyclic determinant coefficients, a congruence at orders 4p,
// and the Alon-Tarsi conjecture at order 124", Section 7.
//
// Checks a class table data/classes-P.tsv and evaluates (6.5):
//   * every representative B = {a,b,c,d} consists of four distinct elements of F_p with sum 0,
//     is sorted, and is the lexicographically least of its scalings;
//   * mult = 24/h_B, where h_B is the number of scalings lambda with lambda B = B;
//   * the classes cover the ordered pairs (x, y) of (6.4), that is x, y not in {0, 1} and x != y,
//     each exactly once, and class B receives exactly 24/h_B of them;
//   * the values C(B) of all programs listed in the table agree;
//   * c_p = -sum mult * C(B) mod p and the digit 864 c_p = D_{4p}/p^17 mod p (Theorem 1.1).
// At p = 31 it also prints the residue of D_124 / (124! 123! 31^10) modulo 31 (Corollary 1.3).
//
// Build:  c++ -O2 -std=c++17 sum_classes.cpp -o sum_classes
// Run:    ./sum_classes P ../data/classes-P.tsv
#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Set = array<int, 4>;

static int p;
static int md(long x) { x %= p; return int(x < 0 ? x + p : x); }
static int inv(int a) { for (int i = 1; i < p; i++) if (md(long(a) * i) == 1) return i; return 0; }
static Set scaled(const Set& b, int l) {
  Set v; for (int i = 0; i < 4; i++) v[i] = md(long(b[i]) * l);
  sort(v.begin(), v.end()); return v;
}
static Set centred(Set b) {  // the unique translate with sum 0 (4 is a unit)
  int t = md(-long(b[0] + b[1] + b[2] + b[3]) * inv(4));
  for (auto& x : b) x = md(x + t);
  sort(b.begin(), b.end()); return b;
}
static Set least(const Set& b) {
  Set best = scaled(b, 1);
  for (int l = 2; l < p; l++) best = min(best, scaled(b, l));
  return best;
}
static int fail(const string& m) { cerr << "FAIL: " << m << "\n"; return 1; }

int main(int argc, char** argv) {
  if (argc != 3) { cerr << "usage: sum_classes P TABLE\n"; return 2; }
  p = atoi(argv[1]);
  if (p < 7 || p > 31) return fail("p out of range");
  for (int d = 2; d * d <= p; d++) if (p % d == 0) return fail("p not prime");
  ifstream in(argv[2]);
  if (!in) return fail("cannot read table");
  string line; getline(in, line);
  map<Set, int> mult, value;
  int programs = -1;
  while (getline(in, line)) {
    if (line.empty()) continue;
    istringstream ss(line);
    int idx, m; Set b; ss >> idx >> b[0] >> b[1] >> b[2] >> b[3] >> m;
    vector<int> vals; int v; while (ss >> v) vals.push_back(md(v));
    if (vals.empty()) return fail("no class value in line " + to_string(idx));
    if (programs < 0) programs = int(vals.size());
    if (int(vals.size()) != programs) return fail("ragged table");
    for (int v2 : vals) if (v2 != vals[0]) return fail("programs disagree at class " + to_string(idx));
    Set s = b; sort(s.begin(), s.end());
    if (s != b || adjacent_find(s.begin(), s.end()) != s.end()) return fail("bad set at class " + to_string(idx));
    if (md(b[0] + b[1] + b[2] + b[3]) != 0) return fail("set not centred at class " + to_string(idx));
    if (least(b) != b) return fail("not the least scaling at class " + to_string(idx));
    int h = 0; for (int l = 1; l < p; l++) h += (scaled(b, l) == b);
    if (m != 24 / h || 24 % h) return fail("wrong multiplicity at class " + to_string(idx));
    if (mult.count(b)) return fail("class listed twice");
    mult[b] = m; value[b] = vals[0];
  }
  // Coverage of the ordered pairs (x, y) of (6.4).
  map<Set, int> hits; long pairs = 0;
  for (int x = 2; x < p; x++)
    for (int y = 2; y < p; y++) {
      if (x == y) continue;
      Set r = least(centred({0, 1, x, y}));
      if (!mult.count(r)) return fail("pair not covered by the table");
      hits[r]++; pairs++;
    }
  for (auto& [b, m] : mult) if (hits[b] != m) return fail("class does not receive 24/h_B pairs");
  if (pairs != long(p - 2) * (p - 3)) return fail("pair count");
  long sum = 0; for (auto& [b, m] : mult) sum += long(m) * value[b];
  int c = md(-sum), digit = md(864L * c);
  printf("p %d classes %zu programs %d pairs %ld weighted sum %ld c_p %d digit %d\n",
         p, mult.size(), programs, pairs, sum, c, digit);
  if (p == 31) {
    // Unit parts of 124! and 123! (v_31 = 4 and 3), and D_124 / 31^17 = digit.
    auto unit = [](int n, int& v) { long r = 1; v = 0;
      for (int k = 1; k <= n; k++) { int t = k; while (t % p == 0) { t /= p; v++; } r = md(r * t); }
      return int(r); };
    int v1, v2; int f = md(long(unit(124, v1)) * unit(123, v2));
    printf("124! 123! / 31^%d = %d, D_124 / (124! 123! 31^%d) = %d (mod 31)\n",
           v1 + v2, f, 17 - v1 - v2, md(long(digit) * inv(f)));
  }
  return 0;
}
