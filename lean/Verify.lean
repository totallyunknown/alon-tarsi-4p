/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlonTarsiFourP

/-!
# Axioms of the formalised statements

Run `lake env lean Verify.lean`. Every line prints the axioms of one formalised statement of the paper; each should be
`[propext, Classical.choice, Quot.sound]` (decidable facts may use none).
-/

open AlonTarsiFourP

-- Section 1: the main results
#print axioms theorem_1_1          -- Theorem 1.1
#print axioms theorem_1_2          -- Theorem 1.2 (from the computed class values)
#print axioms corollary_1_3        -- Corollary 1.3 (from the computed class values at 31)
#print axioms corollary_4_8        -- Corollary 4.8 (and Theorem 1.5)
#print axioms proposition_8_1      -- Proposition 8.1
-- Section 2
#print axioms AlonTarsiConstants.detCoeff_transport_cell   -- Lemma 2.1
#print axioms pow_B_dvd_G          -- Proposition 2.2
#print axioms pow_B_succ_dvd_G_of_row
#print axioms pow_B_succ_dvd_G_of_col
#print axioms B_dp                 -- Corollary 2.3
#print axioms pow_q_dvd_G
#print axioms pow_ten_dvd_D
#print axioms groupRing            -- Proposition 2.4
#print axioms topCoefficient       -- Lemma 2.5
#print axioms constantTable        -- Lemma 2.6
-- Section 3
#print axioms circDet              -- (3.1)
#print axioms covariance           -- Lemma 3.1
#print axioms lowering_H           -- (3.2)
#print axioms lexMin_support       -- Proposition 3.2
#print axioms restrict_injective
#print axioms support              -- Corollary 3.3
#print axioms nilpotentA           -- Lemma 3.4 (a) to (e)
#print axioms nilpotentB
#print axioms nilpotentC
#print axioms nilpotentD
#print axioms nilpotentE
#print axioms coeff_top_interp_closed   -- Lemma 3.5
#print axioms kernelBasis          -- Theorem 3.6
#print axioms topCoeff             -- Corollary 3.7
#print axioms severalBlocks        -- Lemma 3.8
#print axioms longCycles           -- Corollary 3.9
#print axioms norm_reduction       -- (3.3)
#print axioms normProp             -- Proposition 3.10
#print axioms alternating          -- Proposition 3.11
#print axioms pairingLemma         -- Lemma 3.12
#print axioms productFormula_unconditional   -- Theorem 3.13 (and Theorem 1.4)
#print axioms productFormula_all
#print axioms epsilon_Cconst       -- (3.4)
#print axioms raising_unconditional   -- Corollary 3.14
#print axioms stable               -- Lemma 3.15
#print axioms raisingPower         -- (3.5)
#print axioms H_add                -- Corollary 3.16 (a)
#print axioms borders_b            -- Corollary 3.16 (b)
#print axioms DS_iterate_H
#print axioms sharp_a              -- Theorem 3.17 (a)
#print axioms sharp_b              -- Theorem 3.17 (b)
#print axioms schaperNumber_eq     -- Corollary 3.18 (gcd form)
#print axioms schaperNumber_dp
#print axioms supportSums          -- Corollary 3.19
#print axioms indexMoments         -- Corollary 3.20
-- Section 4
#print axioms coeff_one_eq_sum_binary
#print axioms lemma41a             -- Lemma 4.1
#print axioms lemma41c
#print axioms lemma42              -- Lemma 4.2
#print axioms prop43               -- Proposition 4.3
#print axioms D_tree               -- (4.1)
#print axioms kappa_Flow           -- Lemma 4.4
#print axioms uval_mod
#print axioms phaseF_trunc         -- Lemma 4.5
#print axioms doubleStar           -- Theorem 4.6
#print axioms doubleStar_four
#print axioms phase_weights        -- Lemma 4.7
#print axioms sum_binWeight
-- Section 5
#print axioms calE_phaseF          -- Lemma 5.1
#print axioms phaseF_const         -- Proposition 5.2
#print axioms trivial_seeds        -- Lemma 5.3
-- Section 6
#print axioms square_zero          -- Lemma 6.1
#print axioms extraction           -- Lemma 6.2
#print axioms phaseFormal_basisForm   -- Lemma 6.3
#print axioms colourDiv            -- (6.1)
#print axioms colour_sum           -- Lemma 6.4
#print axioms colourQ_coeff        -- Proposition 6.5
#print axioms derivFree_Q          -- (6.2)
#print axioms derivFree_tau
#print axioms prop66               -- Proposition 6.6
#print axioms thm67                -- Theorem 6.7, first form
#print axioms thm67_second         -- Theorem 6.7, second form
#print axioms colourSum_eq_zero_of_eq   -- Lemma 6.8
#print axioms colourSum_affine
#print axioms colourSum_perm
#print axioms cp_normalised        -- (6.4)
#print axioms cp_classes_final     -- (6.5)
#print axioms cp_rank              -- rank form of c_p
#print axioms cp_rank_low_final
#print axioms cor69_final          -- Corollary 6.9
#print axioms cor69_cp_final
#print axioms cor610a_final        -- Corollary 6.10
#print axioms cor610b_final
-- Section 7
#print axioms lemma71a             -- Lemma 7.1
#print axioms lemma71b
#print axioms detCoeff_b           -- (7.1)
#print axioms cor72a               -- Corollary 7.2
#print axioms cor72b
#print axioms cor72c
#print axioms cor72a_rank
#print axioms lemma73              -- Lemma 7.3
#print axioms prop74               -- Proposition 7.4
#print axioms Table31.coverage31   -- Table 3: coverage of the 812 pairs by the 38 classes
#print axioms Table31.multiplicities31
#print axioms Table31.mass31_eq
-- Janssen's identity
#print axioms D_eq_twoP
