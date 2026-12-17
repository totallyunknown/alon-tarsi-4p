/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.CyclicForms.TwistedFixed

/-!
# The map `Φ` for the shift of `ℤ/n`, `n` a power of `p`

The group `ℤ/n` acts on the variables `x_(i,j)` (`i ∈ ℤ/n`, `j ∈ J`) by shifting `i`. `PhiN` keeps the monomials
fixed by the shifts, `∏_(i,j) x_(i,j)^(a_j) ↦ x^a`. For `n = p^r` it is multiplicative on shift invariant
polynomials over `𝔽_p` (`PhiN_mul`), since the other pairs of monomials with a fixed product form orbits of length a
power of `p`; hence it commutes with substitutions of invariant polynomials (`PhiN_aeval`).

`PhiN_z`: the windings `z_k = [t^k] det Z_n(t)` are mapped to `x_k` (for `k ≤ w`) and to `0` (for `k > w`).
-/

namespace AlonTarsiFourP

open Finset MvPolynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} [NeZero n] {J : Type*} [Fintype J] [DecidableEq J]

/-- The shift of an exponent: `(g • m)(i,j) = m(i+g, j)`. -/
noncomputable def rotN (g : Fin n) (m : Fin n × J →₀ ℕ) : Fin n × J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => m (v.1 + g, v.2)

@[simp] lemma rotN_apply (g : Fin n) (m : Fin n × J →₀ ℕ) (v : Fin n × J) : rotN g m v = m (v.1 + g, v.2) := rfl

lemma rotN_zero (m : Fin n × J →₀ ℕ) : rotN 0 m = m := by ext v; simp

lemma rotN_add (g h : Fin n) (m : Fin n × J →₀ ℕ) : rotN (g + h) m = rotN h (rotN g m) := by
  ext v; simp [add_assoc, add_comm g h]

lemma rotN_add_exp (g : Fin n) (a b : Fin n × J →₀ ℕ) : rotN g (a + b) = rotN g a + rotN g b := by
  ext v; simp

/-- A monomial fixed by the shifts. -/
def IsFixedN (m : Fin n × J →₀ ℕ) : Prop := ∀ g : Fin n, rotN g m = m

/-- The exponent `∏_(i,j) x_(i,j)^(a_j)`. -/
noncomputable def unpsiN (a : J →₀ ℕ) : Fin n × J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => a v.2

@[simp] lemma unpsiN_apply (a : J →₀ ℕ) (v : Fin n × J) : unpsiN (n := n) a v = a v.2 := rfl

/-- The exponent `a` of a fixed monomial. -/
noncomputable def psiN (m : Fin n × J →₀ ℕ) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m (0, j)

lemma isFixedN_unpsiN (a : J →₀ ℕ) : IsFixedN (unpsiN (n := n) a) := fun g => by ext v; simp

lemma psiN_unpsiN (a : J →₀ ℕ) : psiN (unpsiN (n := n) a) = a := by ext j; simp [psiN]

lemma unpsiN_psiN {m : Fin n × J →₀ ℕ} (hm : IsFixedN m) : unpsiN (psiN m) = m := by
  ext ⟨i, j⟩
  have := congrArg (fun f => f (0, j)) (hm i)
  simp only [rotN_apply, zero_add] at this
  simp [psiN, this]

lemma psiN_add (a b : Fin n × J →₀ ℕ) : psiN (a + b) = psiN a + psiN b := by ext j; simp [psiN]

lemma unpsiN_add (a b : J →₀ ℕ) : unpsiN (n := n) (a + b) = unpsiN a + unpsiN b := by ext v; simp

open Classical in
/-- `Φ`: keep the fixed monomials, `∏ x_(i,j)^(a_j) ↦ x^a`. -/
noncomputable def PhiN (F : MvPolynomial (Fin n × J) (ZMod p)) : MvPolynomial J (ZMod p) :=
  ∑ m ∈ F.support, if IsFixedN m then monomial (psiN m) (F.coeff m) else 0

lemma coeff_PhiN (F : MvPolynomial (Fin n × J) (ZMod p)) (a : J →₀ ℕ) :
    (PhiN F).coeff a = F.coeff (unpsiN a) := by
  classical
  rw [PhiN, MvPolynomial.coeff_sum]
  have h : ∀ m ∈ F.support, (if IsFixedN m then monomial (psiN m) (F.coeff m) else 0 :
      MvPolynomial J (ZMod p)).coeff a = if m = unpsiN a then F.coeff m else 0 := by
    intro m _
    split_ifs with h1 h2 h2
    · rw [coeff_monomial, if_pos (by rw [h2, psiN_unpsiN])]
    · rw [coeff_monomial, if_neg (fun h => h2 (by rw [← h, unpsiN_psiN h1]))]
    · exact absurd (h2 ▸ isFixedN_unpsiN a) h1
    · rfl
  rw [sum_congr rfl h, sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 hm).symm

lemma PhiN_add (F G : MvPolynomial (Fin n × J) (ZMod p)) : PhiN (F + G) = PhiN F + PhiN G := by
  ext a; rw [MvPolynomial.coeff_add, coeff_PhiN, coeff_PhiN, coeff_PhiN, MvPolynomial.coeff_add]

lemma PhiN_C (c : ZMod p) : PhiN (C c : MvPolynomial (Fin n × J) (ZMod p)) = C c := by
  ext a
  rw [coeff_PhiN, coeff_C, coeff_C]
  congr 1
  apply propext
  constructor
  · intro h; ext j; have := congrArg (fun f => f (0, j)) h; simpa using this
  · intro h; rw [← h]; ext v; simp

/-- Shift invariance of a polynomial. -/
def InvN (F : MvPolynomial (Fin n × J) (ZMod p)) : Prop := ∀ (g : Fin n) (m : Fin n × J →₀ ℕ),
  F.coeff (rotN g m) = F.coeff m

/-- The shift of the variables. -/
def shN (g : Fin n) (v : Fin n × J) : Fin n × J := (v.1 + g, v.2)

lemma shN_injective (g : Fin n) : Function.Injective (shN (J := J) g) := by
  intro a b h; simp only [shN, Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2

lemma mapDomain_shN_rotN (g : Fin n) (m : Fin n × J →₀ ℕ) : Finsupp.mapDomain (shN g) (rotN g m) = m := by
  ext v
  have : v = shN g (v.1 - g, v.2) := by simp [shN]
  conv_lhs => rw [this]
  rw [Finsupp.mapDomain_apply_of_injective (shN_injective g), rotN_apply]
  simp

lemma invN_of_rename {F : MvPolynomial (Fin n × J) (ZMod p)} (hF : ∀ g, rename (shN g) F = F) : InvN F := by
  intro g m
  conv_rhs => rw [← mapDomain_shN_rotN g m, ← hF g]
  rw [coeff_rename_mapDomain _ (shN_injective g)]

/-- **Multiplicativity of `Φ`** on shift invariant polynomials, for `n = p^r`. -/
theorem PhiN_mul {r : ℕ} (hn : n = p ^ r) {F G : MvPolynomial (Fin n × J) (ZMod p)} (hF : InvN F)
    (hG : InvN G) : PhiN (F * G) = PhiN F * PhiN G := by
  classical
  ext μ
  rw [coeff_PhiN, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  simp only [coeff_PhiN]
  set M := unpsiN (n := n) μ with hM
  have hMfix : IsFixedN M := isFixedN_unpsiN μ
  let U := antidiagonal M
  have hmemU : ∀ (g : Fin n) (x : (Fin n × J →₀ ℕ) × (Fin n × J →₀ ℕ)), x ∈ U → (rotN g x.1, rotN g x.2) ∈ U := by
    intro g x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← rotN_add_exp, hx, hMfix g]
  letI act : AddAction (Fin n) U :=
    { vadd := fun g x => ⟨(rotN g x.1.1, rotN g x.1.2), hmemU g x.1 x.2⟩
      zero_vadd := fun x => Subtype.ext (Prod.ext (rotN_zero _) (rotN_zero _))
      add_vadd := fun g h x => Subtype.ext (Prod.ext (by rw [add_comm g h]; exact rotN_add h g _)
        (by rw [add_comm g h]; exact rotN_add h g _)) }
  let f : U → ZMod p := fun x => F.coeff x.1.1 * G.coeff x.1.2
  have hf : ∀ (g : Fin n) (x : U), f (g +ᵥ x) = f x := by
    intro g x
    change F.coeff (rotN g x.1.1) * G.coeff (rotN g x.1.2) = _
    rw [hF, hG]
  obtain ⟨y, hy⟩ := AlonTarsiTwoP.orbit_sums_pGroup f hf hp.out (k := r) (by simp [hn])
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hy
  have h1 : ∑ x ∈ antidiagonal M, F.coeff x.1 * G.coeff x.2 = ∑ x : U, f x :=
    (Finset.sum_coe_sort U (fun x => F.coeff x.1 * G.coeff x.2)).symm
  rw [h1, hy]
  have hfixiff : ∀ x : U, (∀ g : Fin n, g +ᵥ x = x) ↔ IsFixedN x.1.1 ∧ IsFixedN x.1.2 := by
    intro x
    constructor
    · intro h
      exact ⟨fun g => congrArg (fun z : U => z.1.1) (h g), fun g => congrArg (fun z : U => z.1.2) (h g)⟩
    · rintro ⟨h1, h2⟩ g
      exact Subtype.ext (Prod.ext (h1 g) (h2 g))
  refine Finset.sum_nbij' (fun x => (psiN x.1.1, psiN x.1.2))
    (fun y => if h : (unpsiN y.1, unpsiN y.2) ∈ U then ⟨_, h⟩ else ⟨(M, 0), by simp [U]⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    have hx' := x.2
    rw [HasAntidiagonal.mem_antidiagonal] at hx' ⊢
    rw [← psiN_add, hx', hM, psiN_unpsiN]
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (unpsiN y.1, unpsiN y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← unpsiN_add, hy']
    rw [mem_filter, dif_pos hin]
    exact ⟨mem_univ _, (hfixiff _).2 ⟨isFixedN_unpsiN _, isFixedN_unpsiN _⟩⟩
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    have hin : (unpsiN (psiN x.1.1), unpsiN (psiN x.1.2)) ∈ U := by
      rw [unpsiN_psiN h1, unpsiN_psiN h2]; exact x.2
    simp only [dif_pos hin]
    exact Subtype.ext (Prod.ext (unpsiN_psiN h1) (unpsiN_psiN h2))
  · intro y hy'
    rw [HasAntidiagonal.mem_antidiagonal] at hy'
    have hin : (unpsiN y.1, unpsiN y.2) ∈ U := by
      rw [HasAntidiagonal.mem_antidiagonal, ← unpsiN_add, hy']
    simp only [dif_pos hin, psiN_unpsiN]
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2⟩ := (hfixiff x).1 hx.2
    change F.coeff x.1.1 * G.coeff x.1.2 = _
    rw [unpsiN_psiN h1, unpsiN_psiN h2]

/-- **`Φ` commutes with substitutions** of shift invariant polynomials, for `n = p^r`. -/
theorem PhiN_aeval {r : ℕ} (hn : n = p ^ r) {ι : Type*} (ψ : ι → MvPolynomial (Fin n × J) (ZMod p))
    (hψ : ∀ i g, rename (shN g) (ψ i) = ψ i) (F : MvPolynomial ι (ZMod p)) :
    PhiN (aeval ψ F) = aeval (fun i => PhiN (ψ i)) F := by
  have hinv : ∀ F : MvPolynomial ι (ZMod p), ∀ g, rename (shN g) (aeval ψ F) = aeval ψ F := by
    intro F g
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => rename (shN g) (ψ i)) = ψ from funext fun i => hψ i g]
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, PhiN_C]
  | add F G hF hG => rw [map_add, map_add, PhiN_add, hF, hG]
  | mul_X F i hF =>
    rw [map_mul, map_mul, aeval_X, aeval_X, PhiN_mul hn (invN_of_rename (hinv F)) (invN_of_rename (hψ i)), hF]

end AlonTarsiFourP
