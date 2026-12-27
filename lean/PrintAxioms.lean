-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import MSS251

/-!
# Axiom Probe — `MSS251`

Checks types and prints axioms for all six compared convex-geometry theorems
(`thm_3_6_gaussian_slice`, `volume_second_diff_le_codim4`, `fcp_codim_le4`,
`cor_3_7_conical_fcp`, `cor_3_7_conical_cover_countable`, `rem_3_8a_low_rank_wall_span_fcp`),
their concrete kernel-checked witnesses (`MSS251.WitnessConical.*`), and all auxiliary proved
theorems across the `MSS251` library (including `thm_3_4_tree_cert` and its star-4 witness).
-/

-- Compared flagship convex-geometry theorems (comparator.json)
#check @MSS251.thm_3_6_gaussian_slice
#print axioms MSS251.thm_3_6_gaussian_slice
#check @MSS251.volume_second_diff_le_codim4
#print axioms MSS251.volume_second_diff_le_codim4
#check @MSS251.fcp_codim_le4
#print axioms MSS251.fcp_codim_le4
#check @MSS251.cor_3_7_conical_fcp
#print axioms MSS251.cor_3_7_conical_fcp
#check @MSS251.cor_3_7_conical_cover_countable
#print axioms MSS251.cor_3_7_conical_cover_countable
#check @MSS251.rem_3_8a_low_rank_wall_span_fcp
#print axioms MSS251.rem_3_8a_low_rank_wall_span_fcp

-- Concrete kernel-checked geometric witnesses for all six compared theorems
#check @MSS251.WitnessConical.witness_thm_3_6
#print axioms MSS251.WitnessConical.witness_thm_3_6
#check @MSS251.WitnessConical.witness_volume_second_diff
#print axioms MSS251.WitnessConical.witness_volume_second_diff
#check @MSS251.WitnessConical.witness_fcp_codim_le4
#print axioms MSS251.WitnessConical.witness_fcp_codim_le4
#check @MSS251.WitnessConical.witness_cor_3_7
#print axioms MSS251.WitnessConical.witness_cor_3_7
#check @MSS251.WitnessConical.witness_cor_3_7_countable
#print axioms MSS251.WitnessConical.witness_cor_3_7_countable
#check @MSS251.WitnessConical.witness_rem_3_8a
#print axioms MSS251.WitnessConical.witness_rem_3_8a

-- Additional library theorems (v1 package, retained outside comparator.json)
#check @MSS251.thm_3_4_tree_cert
#print axioms MSS251.thm_3_4_tree_cert
#check @MSS251.Witness34.star4_isDegFourTree
#print axioms MSS251.Witness34.star4_isDegFourTree
#check @MSS251.Witness34.etaStar4_isPosLeafProb
#print axioms MSS251.Witness34.etaStar4_isPosLeafProb
#check @MSS251.Witness34.xStar4_isBalanced
#print axioms MSS251.Witness34.xStar4_isBalanced
#check @MSS251.Witness34.FStar4_isBalanced
#print axioms MSS251.Witness34.FStar4_isBalanced
#check @MSS251.Witness34.witness_extNorm_eq_one
#print axioms MSS251.Witness34.witness_extNorm_eq_one

-- Pointwise spectral-Fourier core (Theorems 6.1, 6.2, Cor 6.3(b), Theorem 7.1 Parts 1-3)
#check @MSS251.EllipsoidCore.thm_6_1_ellipsoid_pointwise
#print axioms MSS251.EllipsoidCore.thm_6_1_ellipsoid_pointwise
#check @MSS251.EllipsoidCore.thm_6_2_nonumbilic_pointwise
#print axioms MSS251.EllipsoidCore.thm_6_2_nonumbilic_pointwise
#check @MSS251.EllipsoidCore.cor_6_3_part_b_pointwise
#print axioms MSS251.EllipsoidCore.cor_6_3_part_b_pointwise
#check @MSS251.Thresh74.thm_7_1_pointwise_threshold
#print axioms MSS251.Thresh74.thm_7_1_pointwise_threshold
#check @MSS251.Opt74.thm_7_1_pointwise_optimality
#print axioms MSS251.Opt74.thm_7_1_pointwise_optimality

-- Free-boundary minimal instabilities, spectral bounds, Haar constants, treewidth Gram
#check @MSS251.thm_5_6_crit_catenoid
#print axioms MSS251.thm_5_6_crit_catenoid
#check @MSS251.thm_5_7_crit_mobius
#print axioms MSS251.thm_5_7_crit_mobius
#check @MSS251.thm_5_8_opq_hypersurfaces
#print axioms MSS251.thm_5_8_opq_hypersurfaces
#check @MSS251.prop_4_4_spectrum
#print axioms MSS251.prop_4_4_spectrum
#check @MSS251.prop_5_9_bhatia_davis
#print axioms MSS251.prop_5_9_bhatia_davis
#check @MSS251.HaarConstants.thm_3_1_kappa_bounds
#print axioms MSS251.HaarConstants.thm_3_1_kappa_bounds
#check @MSS251.HaarConstants.thm_3_1_numeric_bounds
#print axioms MSS251.HaarConstants.thm_3_1_numeric_bounds
#check @MSS251.TreewidthGram.treeDecomposition_gram_realize
#print axioms MSS251.TreewidthGram.treeDecomposition_gram_realize
#check @MSS251.TreewidthGram.thm_8_7_from_thm_9_1
#print axioms MSS251.TreewidthGram.thm_8_7_from_thm_9_1
