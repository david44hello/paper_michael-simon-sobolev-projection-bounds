-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import MSS251

/-!
# Axiom Probe — `MSS251`

Checks types and prints axioms for the compared theorem (`MSS251.thm_3_4_tree_cert`),
its concrete kernel-checked witness (`MSS251.Witness34.*`), and all auxiliary proved
theorems across the `MSS251` library.
-/

-- Compared flagship theorem (Theorem 3.4) & concrete star-4 witness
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
