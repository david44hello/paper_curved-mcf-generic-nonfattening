module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import CurvedMCFGeneric.Sec3CyclicAnd4DKernel
public import CurvedMCFGeneric.Sec3PropTgenAndSpheres
public import CurvedMCFGeneric.Sec4DensityDropAndGeneric
public import CurvedMCFGeneric.Sec4FatDisc
public import CurvedMCFGeneric.Witnesses

/-!
# CurvedMCFGeneric — Top-Level Index of All 3 Main Theorems, Core Pillars & Witnesses

*Paper:* **Mean Curvature Flow Never Fattens Compactly Separating 2-Spheres or Generic
Orientable Surfaces in Bounded-Geometry 3-Manifolds** (Dave Goel, 2026).

This module re-exports all **3 Main Theorems**, all supporting lemmas/propositions (`§§3–4`),
and concrete non-empty witnesses:
* **Theorem 1.1 (`thm:spheres`):** `thm_1_1_spheres`, `thm_1_1_spheres_Tgen_eq_top`,
  `thm_1_1_spheres_uniqueness` (`Sec3PropTgenAndSpheres.lean`)
* **Theorem 1.2 (`thm:generic`):** `thm_1_2_generic`, `thm_1_2_part1_countable_bad_slices`,
  `thm_1_2_part2_dense_Ginf`, `thm_1_2_part2_open_GT`, `second_countable_isolated_countable`
  (`Sec4DensityDropAndGeneric.lean`)
* **Theorem 1.3 (`thm:fat-disc`):** `thm_1_3_fat_disc`, `thm13_part1_Mplus_sub_Minf`,
  `thm13_part1_Minf_sub_Mplus`, `thm13_part2_regular_empty_interior_iff`,
  `thm13_part2_nonfattening_and_Tfat_le_Tdisc`, `thm13_part2_fat_ball_persistence`,
  `thm13_part2_open_slab_bv_extinction_contra`, `thm13_part2_fattening_before_extinction`,
  `thm13_part2_frontier_opposite_sign_contra` (`Sec4FatDisc.lean`)
* **Section 3–4 Analytic, Geometric & Topological Pillars:**
  `lem28_empty_ball`, `lem28_finite_propagation`, `lem28_compact_slab`, `canonicalCutoff`,
  `lem31_young_pointwise`, `lem31_spacetime_L2_bound`, `lem31_eucl_first_var_bound`,
  `lem31_fatou_ae_finite`, `lem31_product_slicing_area`, `lem32_paraboloid_div_neg`,
  `lem32_paraboloid_shift_limit`, `lem32_bv_L1_slicing_bound`, `lem32_open_slab_bv_limit`,
  `lem32_4d_gradF_norm_sq`, `lem32_4d_quartic_cancel`, `lem32_4d_trace_hess_lower`,
  `lem32_4d_boxStar_exact`, `lem32_4d_pointwise_supersol`, `lem32_4d_gradPsi_norm_sq_le`,
  `lem32_4d_cutoff_young_absorption`, `lem32_4d_cutoff_exp_tail`,
  `lem32_initial_measure_sandwich`, `lem32_t0_L1_decay`, `lem32_4d_clearing_out_contra`,
  `lem32_enhanced_motion_empty_component`, `lem32_supp_Bplus_eq_Mplus`,
  `prop33_part_a_closed_endpoint`, `prop33_part_b_measure_equality`,
  `prop33_part_b_upgrade_every_time`, `prop33_step4_phase_dichotomy`,
  `prop33_step4_scale_overlap_sign`, `prop33_step4_weak_and_strict_nesting`,
  `prop33_step5_init_disjoint_V`, `prop33_step5_max_w_zero`,
  `prop33_step5_shift_avoid_nonfattening`, `prop33_part_d_nongeneric_exists`,
  `claim34_part_a_bootstrap_ode`, `claim34_part_b_deriv_lower`,
  `claim34_part_b_common_domain_ordering`, `claim34_part_b_slab_homeomorph`,
  `prop33_step6_gb_leaf_bound_oval`, `prop33_step6_gb_leaf_bound_cap`,
  `prop33_step6_homological_torus_bound`, `prop33_step6_genus_sup_eq_Tgen`,
  `lem41_part1_uniform_density_ceiling`, `lem41_step2_dyadic_annuli_tail`,
  `lem41_step2_outer_annulus_decay`, `lem41_part2_curved_density_drop`.
* **Concrete Witnesses:** `witness_shrinkingSphere_empty_interior`,
  `witness_shrinkingSphere_Tfat_top`, `witness_shrinkingSphere_Mplus_eq_Mminus`,
  `witness_shrinkingSphere_Tfat_eq_Tdisc`, `shrinkingSphereWeakSetFlow`,
  `witness_shrinkingSphere_empty_ball_and_prop`, `witness_4d_supersol_and_paraboloid`,
  `upperSaturatedCurvedFrame4D`, `witness_4d_both_saturated_boundaries`,
  `witnessBrendleInput`, `witnessCHH22Input`, `witnessCCMS24bInput`, `witnessHW20Input`.

Copyright (C) Dave Goel 2026--now.
-/
