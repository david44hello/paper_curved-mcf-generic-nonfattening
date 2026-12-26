module

public import CurvedMCFGeneric

/-!
# Complete Axiom Audit — All Exported Theorems, Pillars & Concrete Witnesses

Prints `#print axioms` for every exported theorem, pillar, and concrete witness across all
modules of `CurvedMCFGeneric`. Every declaration must depend strictly on the three standard
Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]`.
-/

open CurvedMCFGeneric

-- 0. Unconditional Level-Set Topological Lemmas (Defs.lean)
#print axioms LevelSetFlowData.Mplus_subset_M
#print axioms LevelSetFlowData.Mminus_subset_M
#print axioms LevelSetFlowData.isClosed_Mplus
#print axioms LevelSetFlowData.isClosed_Mminus
#print axioms LevelSetFlowData.isClosed_MplusSlice
#print axioms LevelSetFlowData.isClosed_MminusSlice
#print axioms LevelSetFlowData.frontier_KplusSlice_subset_MplusSlice
#print axioms LevelSetFlowData.frontier_KminusSlice_subset_MminusSlice

-- 1. Companion [CompI] Reused Pillars (BarriersAndCutoff.lean)
#print axioms canonicalCutoff
#print axioms lem28_empty_ball
#print axioms lem28_finite_propagation
#print axioms lem28_compact_slab

-- 2. Section 3.1: Lemma 3.1 & Lemma 3.2 (Sec3CyclicAnd4DKernel.lean)
#print axioms lem31_young_pointwise
#print axioms lem31_spacetime_L2_bound
#print axioms lem31_eucl_first_var_bound
#print axioms lem31_fatou_ae_finite
#print axioms lem31_product_slicing_area
#print axioms lem32_paraboloid_div_neg
#print axioms lem32_paraboloid_shift_limit
#print axioms lem32_bv_L1_slicing_bound
#print axioms lem32_open_slab_bv_limit
#print axioms lem32_4d_gradF_norm_sq
#print axioms lem32_4d_quartic_cancel
#print axioms lem32_4d_trace_hess_lower
#print axioms lem32_4d_boxStar_exact
#print axioms lem32_4d_pointwise_supersol
#print axioms lem32_4d_gradPsi_norm_sq_le
#print axioms lem32_4d_cutoff_young_absorption
#print axioms lem32_4d_cutoff_exp_tail
#print axioms lem32_initial_measure_sandwich
#print axioms lem32_t0_L1_decay
#print axioms lem32_4d_clearing_out_contra
#print axioms lem32_enhanced_motion_empty_component
#print axioms lem32_supp_Bplus_eq_Mplus

-- 3. Section 3.2: Prop 3.3, Claim 3.4 & Theorem 1.1 (Sec3PropTgenAndSpheres.lean)
#print axioms prop33_part_a_closed_endpoint
#print axioms prop33_part_b_measure_equality
#print axioms prop33_part_b_upgrade_every_time
#print axioms prop33_step4_phase_dichotomy
#print axioms prop33_step4_scale_overlap_sign
#print axioms prop33_step4_weak_and_strict_nesting
#print axioms prop33_step5_init_disjoint_V
#print axioms prop33_step5_max_w_zero
#print axioms prop33_step5_shift_avoid_nonfattening
#print axioms prop33_part_d_nongeneric_exists
#print axioms claim34_part_a_bootstrap_ode
#print axioms claim34_part_b_deriv_lower
#print axioms claim34_part_b_common_domain_ordering
#print axioms claim34_part_b_slab_homeomorph
#print axioms prop33_step6_gb_leaf_bound_oval
#print axioms prop33_step6_gb_leaf_bound_cap
#print axioms prop33_step6_homological_torus_bound
#print axioms prop33_step6_genus_sup_eq_Tgen
#print axioms thm_1_1_spheres_Tgen_eq_top
#print axioms thm_1_1_spheres_uniqueness
#print axioms thm_1_1_spheres

-- 4. Section 4.1-4.2: Lemma 4.1 & Theorem 1.2 (Sec4DensityDropAndGeneric.lean)
#print axioms lem41_part1_uniform_density_ceiling
#print axioms lem41_step2_dyadic_annuli_tail
#print axioms lem41_step2_outer_annulus_decay
#print axioms lem41_part2_curved_density_drop
#print axioms second_countable_isolated_countable
#print axioms thm_1_2_part1_countable_bad_slices
#print axioms thm_1_2_part2_dense_Ginf
#print axioms thm_1_2_part2_open_GT
#print axioms thm_1_2_generic

-- 5. Section 4.3: Theorem 1.3 (Sec4FatDisc.lean)
#print axioms thm13_part1_Mplus_sub_Minf
#print axioms thm13_part1_Minf_sub_Mplus
#print axioms thm13_part2_regular_empty_interior_iff
#print axioms thm13_part2_nonfattening_and_Tfat_le_Tdisc
#print axioms thm13_part2_fat_ball_persistence
#print axioms thm13_part2_open_slab_bv_extinction_contra
#print axioms thm13_part2_fattening_before_extinction
#print axioms thm13_part2_frontier_opposite_sign_contra
#print axioms thm_1_3_fat_disc

-- 6. Concrete Non-Empty Witnesses (Witnesses.lean)
#print axioms flatR3Geom
#print axioms posK0Geom
#print axioms shrinkingSphereLevelSet
#print axioms shrinkingSphereFoliation
#print axioms witness_shrinkingSphere_empty_interior
#print axioms witness_shrinkingSphere_Tfat_top
#print axioms witness_shrinkingSphere_Mplus_eq_Mminus
#print axioms witness_shrinkingSphere_Tfat_eq_Tdisc
#print axioms shrinkingSphereWeakSetFlow
#print axioms witness_shrinkingSphere_empty_ball_and_prop
#print axioms saturatedCurvedFrame4D
#print axioms upperSaturatedCurvedFrame4D
#print axioms witness_4d_supersol_and_paraboloid
#print axioms witness_4d_both_saturated_boundaries
#print axioms witnessBrendleInput
#print axioms witnessCHH22Input
#print axioms witnessCCMS24bInput
#print axioms witnessHW20Input
