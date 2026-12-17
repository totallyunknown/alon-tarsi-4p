/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP.Computation.WeightDivisibility

/-!
# The lifts of a residue matrix (towards Corollary 7.2)

For `W ∈ V` let `W̄` be the matrix of the representatives in `{0, …, p-1}`. A lift `M` of `W` (entries at most `p`,
row and column sums `p`, `M ≡ W`) satisfies `M ≥ W̄` entrywise and `M - W̄` has entries `0` or `p` (`lift_entry`).
-/

namespace AlonTarsiFourP

open Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime]

/-- The representatives `W̄`. -/
def wbar {n : ℕ} (W : Matrix (Fin n) (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun a b => (W a b).val

lemma mem_boxMatrices'' {N n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : M ∈ boxMatrices N n ↔ ∀ i j, M i j ≤ N := by
  constructor
  · intro h i j
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    exact Nat.lt_succ_iff.mp (f i j).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (h i j)⟩, Finset.mem_univ _, rfl⟩

open Classical in
lemma mem_lifts {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} :
    M ∈ lifts p W ↔ (∀ a b, M a b ≤ p) ∧ ((∀ a, ∑ b, M a b = p) ∧ ∀ b, ∑ a, M a b = p) ∧
      ¬ IsPermScale p M ∧ ∀ a b, ((M a b : ℕ) : ZMod p) = W a b := by
  rw [lifts, Finset.mem_filter, mem_boxMatrices'']

lemma lift_entry {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ lifts p W)
    (a b : Fin n) : M a b = wbar W a b ∨ (wbar W a b = 0 ∧ M a b = p) := by
  obtain ⟨hle, -, -, hcong⟩ := mem_lifts.mp hM
  have h1 : M a b % p = wbar W a b := by
    simp only [wbar, Matrix.of_apply]
    rw [← hcong a b, ZMod.val_natCast]
  by_cases hlt : M a b < p
  · left; rw [← h1, Nat.mod_eq_of_lt hlt]
  · right
    have heq : M a b = p := le_antisymm (hle a b) (by omega)
    refine ⟨?_, heq⟩
    rw [← h1, heq, Nat.mod_self]

lemma wbar_le {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ lifts p W)
    (a b : Fin n) : wbar W a b ≤ M a b := by
  rcases lift_entry hM a b with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1]; exact Nat.zero_le _

lemma wbar_lt {n : ℕ} (W : Matrix (Fin n) (Fin n) (ZMod p)) (a b : Fin n) : wbar W a b < p := by
  simp only [wbar, Matrix.of_apply]; exact ZMod.val_lt _

/-- If all row sums of `W̄` are `p`, the only lift is `W̄`. -/
lemma lift_eq_wbar {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ lifts p W)
    (hrow : ∀ a, ∑ b, wbar W a b = p) : M = wbar W := by
  obtain ⟨-, ⟨hMrow, -⟩, -, -⟩ := mem_lifts.mp hM
  ext a b
  have hle := wbar_le hM
  have h1 : ∑ c, (M a c - wbar W a c) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hle a c), hMrow, hrow, Nat.sub_self]
  have := (Finset.sum_eq_zero_iff.mp h1) b (Finset.mem_univ _)
  have := hle a b
  omega

lemma wbar_cast {n : ℕ} (W : Matrix (Fin n) (Fin n) (ZMod p)) : (wbar W).map (fun x => (x : ZMod p)) = W := by
  ext a b; simp [wbar, ZMod.natCast_zmod_val]

lemma not_permScale_of_lt {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℕ} (hlt : ∀ a b, M a b < p) :
    ¬ IsPermScale p M := by
  rintro ⟨σ, hσ⟩
  have := hσ ⟨0, hn⟩ (σ ⟨0, hn⟩)
  rw [if_pos rfl] at this
  have := hlt ⟨0, hn⟩ (σ ⟨0, hn⟩)
  omega

lemma resWeight_single {W : Matrix (Fin 4) (Fin 4) (ZMod p)} {M0 : Matrix (Fin 4) (Fin 4) ℕ}
    (h : ∀ M, M ∈ lifts p W ↔ M = M0) : resWeight p W = ((aCoeff p M0 / p : ℤ) : ZMod p) := by
  have : lifts p W = {M0} := by ext M; rw [h M, Finset.mem_singleton]
  rw [resWeight, this, Finset.sum_singleton]

/-- **Corollary 7.2 (a).** -/
theorem cor72a (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (hrow : ∀ a, ∑ b, wbar W a b = p)
    (hcol : ∀ b, ∑ a, wbar W a b = p) :
    resWeight p W = cof W 3 3 * ((tableFactorial (wbar W) : ℕ) : ZMod p)⁻¹ := by
  have hmem : wbar W ∈ lifts p W := by
    refine mem_lifts.mpr ⟨fun a b => (wbar_lt W a b).le, ⟨hrow, hcol⟩,
      not_permScale_of_lt (by norm_num) (wbar_lt W), fun a b => ?_⟩
    simp [wbar, ZMod.natCast_zmod_val]
  rw [resWeight_single (M0 := wbar W) fun M => ⟨fun hM => lift_eq_wbar hM hrow, fun h => h ▸ hmem⟩,
    (lemma71a (wbar W) hrow hcol (wbar_lt W) 3 3).2, wbar_cast]
  norm_num

lemma eq_of_rowSum {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ lifts p W)
    {a : Fin n} (ha : ∑ b, wbar W a b = p) (b : Fin n) : M a b = wbar W a b := by
  obtain ⟨-, ⟨hMrow, -⟩, -, -⟩ := mem_lifts.mp hM
  have hle := wbar_le hM
  have h1 : ∑ c, (M a c - wbar W a c) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hle a c), hMrow, ha, Nat.sub_self]
  have := (Finset.sum_eq_zero_iff.mp h1) b (Finset.mem_univ _)
  have := hle a b
  omega

lemma eq_of_colSum {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod p)} {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ lifts p W)
    {b : Fin n} (hb : ∑ a, wbar W a b = p) (a : Fin n) : M a b = wbar W a b := by
  obtain ⟨-, ⟨-, hMcol⟩, -, -⟩ := mem_lifts.mp hM
  have hle := wbar_le hM
  have h1 : ∑ c, (M c b - wbar W c b) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hle c b), hMcol, hb, Nat.sub_self]
  have := (Finset.sum_eq_zero_iff.mp h1) a (Finset.mem_univ _)
  have := hle a b
  omega

/-- **Corollary 7.2 (b).** -/
theorem cor72b (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p)) (i j : Fin 4) (hri : ∀ b, wbar W i b = 0)
    (hcj : ∀ a, wbar W a j = 0) (hrow : ∀ a, a ≠ i → ∑ b, wbar W a b = p) (hcol : ∀ b, b ≠ j → ∑ a, wbar W a b = p) :
    resWeight p W = -(-1) ^ ((i : ℕ) + j) * cof (W.submatrix i.succAbove j.succAbove) 0 0 *
      ((tableFactorial ((wbar W).submatrix i.succAbove j.succAbove) : ℕ) : ZMod p)⁻¹ := by
  classical
  set M0 : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun a b => wbar W a b + if a = i ∧ b = j then p else 0
  have hM0row : ∀ a, ∑ b, M0 a b = p := by
    intro a
    simp only [M0, Matrix.of_apply, Finset.sum_add_distrib]
    by_cases ha : a = i
    · subst ha; simp [hri]
    · simp [ha, hrow a ha]
  have hM0col : ∀ b, ∑ a, M0 a b = p := by
    intro b
    simp only [M0, Matrix.of_apply, Finset.sum_add_distrib]
    by_cases hb : b = j
    · subst hb; simp [hcj]
    · simp [hb, hcol b hb]
  have hM0ij : M0 i j = p := by simp [M0, hri]
  have hmem : M0 ∈ lifts p W := by
    refine mem_lifts.mpr ⟨fun a b => ?_, ⟨hM0row, hM0col⟩, ?_, fun a b => ?_⟩
    · simp only [M0, Matrix.of_apply]
      split_ifs with h
      · rw [h.1, h.2, hri]; simp
      · simpa using (wbar_lt W a b).le
    · rintro ⟨σ, hσ⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ i := ⟨i + 1, by simp⟩
      have h1 := hσ a (σ a)
      rw [if_pos rfl] at h1
      simp only [M0, Matrix.of_apply, ha, false_and, if_false, add_zero] at h1
      have := wbar_lt W a (σ a)
      omega
    · simp only [M0, Matrix.of_apply]
      split_ifs <;> simp [wbar, ZMod.natCast_zmod_val]
  have huniq : ∀ M, M ∈ lifts p W ↔ M = M0 := by
    intro M
    refine ⟨fun hM => ?_, fun h => h ▸ hmem⟩
    obtain ⟨-, ⟨hMrow, -⟩, -, -⟩ := mem_lifts.mp hM
    have hoff : ∀ a b, ¬ (a = i ∧ b = j) → M a b = wbar W a b := by
      intro a b hab
      by_cases ha : a = i
      · have hb : b ≠ j := fun hb => hab ⟨ha, hb⟩
        exact eq_of_colSum hM (hcol b hb) a
      · exact eq_of_rowSum hM (hrow a ha) b
    have hMij : M i j = p := by
      have := Finset.add_sum_erase univ (fun b => M i b) (Finset.mem_univ j)
      rw [hMrow i] at this
      have h0 : ∑ b ∈ univ.erase j, M i b = 0 := Finset.sum_eq_zero fun b hb => by
        rw [hoff i b (fun h => (Finset.ne_of_mem_erase hb) h.2), hri]
      rw [h0, add_zero] at this
      exact this
    ext a b
    by_cases hab : a = i ∧ b = j
    · rw [hab.1, hab.2, hMij, hM0ij]
    · rw [hoff a b hab]; simp [M0, hab]
  rw [resWeight_single huniq]
  set W' := (wbar W).submatrix i.succAbove j.succAbove
  have hsub : M0.submatrix i.succAbove j.succAbove = W' := by
    ext a b; simp [M0, W', Fin.succAbove_ne]
  have hW'row : ∀ a, ∑ b, W' a b = p := by
    intro a
    have := Fin.sum_univ_succAbove (fun b => wbar W (i.succAbove a) b) j
    rw [hrow _ (Fin.succAbove_ne i a), hcj, zero_add] at this
    exact this.symm
  have hW'col : ∀ b, ∑ a, W' a b = p := by
    intro b
    have := Fin.sum_univ_succAbove (fun a => wbar W a (j.succAbove b)) i
    rw [hcol _ (Fin.succAbove_ne j b), hri, zero_add] at this
    exact this.symm
  have h71 := lemma71a W' hW'row hW'col (fun a b => wbar_lt W _ _) 0 0
  rw [lemma71b hpo M0 hM0row hM0col i j hM0ij, hsub, Int.mul_ediv_assoc _ h71.1]
  push_cast
  rw [h71.2]
  have hcast : W'.map (fun x => (x : ZMod p)) = W.submatrix i.succAbove j.succAbove := by
    ext a b; simp [W', wbar, ZMod.natCast_zmod_val]
  rw [hcast]
  ring

/-- **Corollary 7.2 (c).** In the cases not covered by (a) and (b), `A(W) = 0`. -/
theorem cor72c (hpo : Odd p) (W : Matrix (Fin 4) (Fin 4) (ZMod p))
    (hna : ¬ ((∀ a, ∑ b, wbar W a b = p) ∧ ∀ b, ∑ a, wbar W a b = p))
    (hnb : ¬ ∃ i j, (∀ b, wbar W i b = 0) ∧ (∀ a, wbar W a j = 0) ∧ (∀ a, a ≠ i → ∑ b, wbar W a b = p) ∧
      ∀ b, b ≠ j → ∑ a, wbar W a b = p) :
    resWeight p W = 0 := by
  classical
  rcases (lifts p W).eq_empty_or_nonempty with h | ⟨M0, hM0⟩
  · rw [resWeight, h, Finset.sum_empty]
  obtain ⟨-, ⟨hM0row, hM0col⟩, -, hM0cong⟩ := mem_lifts.mp hM0
  -- the line sums of `W̄` are `0` or `p`
  have hrs : ∀ a, ∑ b, wbar W a b = 0 ∨ ∑ b, wbar W a b = p := by
    intro a
    have hle : ∑ b, wbar W a b ≤ p :=
      (Finset.sum_le_sum fun b _ => wbar_le hM0 a b).trans (hM0row a).le
    have hdvd : p ∣ ∑ b, wbar W a b := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
      have : ∑ b, ((wbar W a b : ℕ) : ZMod p) = ∑ b, ((M0 a b : ℕ) : ZMod p) := by
        refine Finset.sum_congr rfl fun b _ => ?_; rw [hM0cong]; simp [wbar, ZMod.natCast_zmod_val]
      rw [this, ← Nat.cast_sum, hM0row, ZMod.natCast_self]
    rcases Nat.eq_zero_or_pos (∑ b, wbar W a b) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hle (Nat.le_of_dvd hpos hdvd))
  have hcs : ∀ b, ∑ a, wbar W a b = 0 ∨ ∑ a, wbar W a b = p := by
    intro b
    have hle : ∑ a, wbar W a b ≤ p :=
      (Finset.sum_le_sum fun a _ => wbar_le hM0 a b).trans (hM0col b).le
    have hdvd : p ∣ ∑ a, wbar W a b := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
      have : ∑ a, ((wbar W a b : ℕ) : ZMod p) = ∑ a, ((M0 a b : ℕ) : ZMod p) := by
        refine Finset.sum_congr rfl fun a _ => ?_; rw [hM0cong]; simp [wbar, ZMod.natCast_zmod_val]
      rw [this, ← Nat.cast_sum, hM0col, ZMod.natCast_self]
    rcases Nat.eq_zero_or_pos (∑ a, wbar W a b) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hle (Nat.le_of_dvd hpos hdvd))
  set Zr := univ.filter fun a : Fin 4 => ∑ b, wbar W a b = 0
  set Zc := univ.filter fun b : Fin 4 => ∑ a, wbar W a b = 0
  have hcard : Zr.card = Zc.card := by
    have htot : ∑ a, ∑ b, wbar W a b = ∑ b, ∑ a, wbar W a b := Finset.sum_comm
    have h1 : ∑ a, ∑ b, wbar W a b = p * (4 - Zr.card) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => ∑ b, wbar W a b = 0)]
      rw [Finset.sum_eq_zero (fun a ha => (Finset.mem_filter.mp ha).2), zero_add,
        Finset.sum_congr rfl fun a ha => (hrs a).resolve_left (Finset.mem_filter.mp ha).2, Finset.sum_const,
        smul_eq_mul, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin, mul_comm]
    have h2 : ∑ b, ∑ a, wbar W a b = p * (4 - Zc.card) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun b => ∑ a, wbar W a b = 0)]
      rw [Finset.sum_eq_zero (fun b hb => (Finset.mem_filter.mp hb).2), zero_add,
        Finset.sum_congr rfl fun b hb => (hcs b).resolve_left (Finset.mem_filter.mp hb).2, Finset.sum_const,
        smul_eq_mul, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin, mul_comm]
    have hZr : Zr.card ≤ 4 := by simpa using Finset.card_le_univ Zr
    have hZc : Zc.card ≤ 4 := by simpa using Finset.card_le_univ Zc
    have := Nat.eq_of_mul_eq_mul_left hp.out.pos (h1.symm.trans (htot.trans h2))
    omega
  have hzero_row : ∀ a, a ∈ Zr → ∀ b, wbar W a b = 0 := fun a ha b =>
    (Finset.sum_eq_zero_iff.mp (Finset.mem_filter.mp ha).2) b (Finset.mem_univ _)
  have hzero_col : ∀ b, b ∈ Zc → ∀ a, wbar W a b = 0 := fun b hb a =>
    (Finset.sum_eq_zero_iff.mp (Finset.mem_filter.mp hb).2) a (Finset.mem_univ _)
  have hZc2 : 1 < Zc.card := by
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_ge Zc.card 1 with h0 | h1
    · apply hna
      have hZr0 : Zr = ∅ := Finset.card_eq_zero.mp (by omega)
      have hZc0 : Zc = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun a => (hrs a).resolve_left fun h => ?_, fun b => (hcs b).resolve_left fun h => ?_⟩
      · have : a ∈ Zr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hZr0] at this; exact Finset.notMem_empty _ this
      · have : b ∈ Zc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hZc0] at this; exact Finset.notMem_empty _ this
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show Zr.card = 1 by omega)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show Zc.card = 1 by omega)
      apply hnb
      refine ⟨i, j, hzero_row i (by rw [hi]; exact Finset.mem_singleton_self _),
        hzero_col j (by rw [hj]; exact Finset.mem_singleton_self _), fun a ha => ?_, fun b hb => ?_⟩
      · refine (hrs a).resolve_left fun h => ha ?_
        have : a ∈ Zr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hi] at this; exact Finset.mem_singleton.mp this
      · refine (hcs b).resolve_left fun h => hb ?_
        have : b ∈ Zc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hj] at this; exact Finset.mem_singleton.mp this
  obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp hZc2
  -- the involution exchanging the columns `j1` and `j2`
  set τ := Equiv.swap j1 j2
  set g : Matrix (Fin 4) (Fin 4) ℕ → Matrix (Fin 4) (Fin 4) ℕ := fun M => M.submatrix id τ
  have hWcol : ∀ a b, W a (τ b) = W a b := by
    intro a b
    have hWj : ∀ a, ∀ c ∈ Zc, W a c = 0 := by
      intro a c hc
      have := hzero_col c hc a
      simp only [wbar, Matrix.of_apply] at this
      exact (ZMod.val_eq_zero _).mp this
    by_cases h1 : b = j1
    · subst h1; rw [Equiv.swap_apply_left, hWj a _ hj2, hWj a _ hj1]
    · by_cases h2 : b = j2
      · subst h2; rw [Equiv.swap_apply_right, hWj a _ hj1, hWj a _ hj2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hg_mem : ∀ M ∈ lifts p W, g M ∈ lifts p W := by
    intro M hM
    obtain ⟨hle, ⟨hr, hc⟩, hnp, hcong⟩ := mem_lifts.mp hM
    refine mem_lifts.mpr ⟨fun a b => hle a _, ⟨fun a => ?_, fun b => hc _⟩, ?_, fun a b => ?_⟩
    · rw [← hr a]; exact Equiv.sum_comp τ (fun b => M a b)
    · intro hP
      obtain ⟨a, b, h1, h2⟩ := mid_of_not_permScale hr hc hnp
      obtain ⟨σ, hσ⟩ := hP
      have := hσ a (τ b)
      simp only [g, τ, Matrix.submatrix_apply, id, Equiv.swap_apply_self] at this
      split_ifs at this <;> omega
    · simp only [g, Matrix.submatrix_apply, id]; rw [hcong, hWcol]
  have hgg : ∀ M, g (g M) = M := by
    intro M; ext a b; simp [g, τ]
  have ha_neg : ∀ M, aCoeff p (g M) = -aCoeff p M := by
    intro M
    rw [aCoeff, aCoeff, detCoeff_permCols, sgn_pow_odd _ hpo]
    simp [AlonTarsiConstants.sgn, τ, Equiv.Perm.sign_swap hj12]
  have hg_ne : ∀ M ∈ lifts p W, g M ≠ M := by
    intro M hM heq
    obtain ⟨-, ⟨hr, hc⟩, -, -⟩ := mem_lifts.mp hM
    -- column `j1` of `M` has a single entry `p`
    obtain ⟨a1, -, ha1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun a => M a j1)
      (by rw [hc j1]; exact hp.out.ne_zero)
    have hM1 : M a1 j1 = p := by
      rcases lift_entry hM a1 j1 with h | ⟨-, h⟩
      · rw [h, hzero_col j1 hj1 a1] at ha1; exact absurd rfl ha1
      · exact h
    have hM2 : M a1 j2 = p := by
      have := congrFun (congrFun heq a1) j1
      simp only [g, Matrix.submatrix_apply, id, τ, Equiv.swap_apply_left] at this
      rw [this, hM1]
    have hsum := hr a1
    have h2 : M a1 j1 + M a1 j2 ≤ ∑ b, M a1 b := by
      have := Finset.sum_le_sum_of_subset (f := fun b => M a1 b) (Finset.subset_univ {j1, j2})
      rwa [Finset.sum_pair hj12] at this
    have := hp.out.pos
    omega
  rw [resWeight]
  refine Finset.sum_involution (fun M _ => g M) (fun M hM => ?_) (fun M hM _ => hg_ne M hM)
    (fun M hM => hg_mem M hM) (fun M _ => hgg M)
  obtain ⟨-, ⟨hr, hc⟩, hnp, -⟩ := mem_lifts.mp hM
  rw [ha_neg, Int.neg_ediv_of_dvd (p_dvd_aCoeff_rc hpo M hr hc hnp)]
  push_cast; ring

end AlonTarsiFourP
