<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 (v4.37.1) and nanoda (bundled toolchain `nanoda_bin` and standalone `nanoda 0.4.32`, full export kernel check passed across all 91 exported declarations).**
Core analytic, geometric, and topological pillars and concrete witnesses are proved unconditionally; the top-level main theorems (`thm_1_1_spheres`, `thm_1_2_generic`, `thm_1_3_fat_disc`) are proved modulo explicit parameterized Riemannian/GMT/PDE interfaces representing steps of this paper's own proof and companion-paper machinery not yet formalized in Mathlib v4.37.1, together with four cited external-literature theorem inputs passed as typed parameters (zero custom Lean `axiom` declarations).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | Every theorem, pillar, and witness builds cleanly (`0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `91/91` exported declarations depend strictly on Lean's standard foundational axioms) | passed |
| `nanoda` (bundled `nanoda_bin` + standalone `0.4.32`) | Independent kernel export check over all `91/91` exported theorems, pillars, and concrete witnesses (two builds of one independent checker implementation) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_curved-mcf-generic-nonfattening/
<!-- LIVE-LINKS-END -->

# CurvedMCFGeneric — Lean 4.37.1 Formalization (Core Pillars, Parameterized Architecture & Concrete Witnesses)

**Paper:** *Mean Curvature Flow Never Fattens Compactly Separating 2-Spheres or Generic Orientable Surfaces in Bounded-Geometry 3-Manifolds* (Dave Goel, 2026).
Theorem numbers as in version 1 of the paper.
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_curved-mcf-generic-nonfattening).
Lean 4 source: https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/main/lean
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (`autoImplicit = false`).
**Verification Status:** `8` library modules (`5,702` library lines; `5,859` total Lean lines including root import and axiom audits), `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom` declarations, `PrintAxioms_All.lean` verified (`91/91` declarations depend strictly on Lean's standard foundational axioms), and dual `nanoda` kernel verification (`nanoda_bin` bundled with Lean `4.37.1` and standalone `nanoda 0.4.32`) passed over all `91/91` exported declarations.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a module-by-module reading guide.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

---

## Scope & Honest Separation of Unconditional Pillars vs. Parameterized Interfaces

Because Mathlib `v4.37.1` does not yet contain smooth Riemannian 3-manifolds with Levi-Civita connection, Nash isometric embeddings, De Giorgi–Tamanini BV regularity, Brakke varifolds, Allard compactness, mod-2 flat chains, or viscosity level-set PDEs, this repository explicitly separates **unconditionally proved self-contained theorems and concrete witnesses** from **parameterized proof-architecture modules** (where Riemannian/GMT/PDE steps of this paper's own proof and companion-paper machinery are passed as explicit typed hypotheses):

1. **Unconditionally Proved Self-Contained Core Pillars & Concrete Witnesses (`0` `sorry`, `0` custom `axiom`, dual `nanoda` kernel check passed):**
   - **Level-Set Flow Half-Space Topology** (`CurvedMCFGeneric/Defs.lean`): Unconditional proofs from continuity of `u` alone that `M^+ ⊆ M`, `M^- ⊆ M`, `M^+`, `M^-`, `M^+_t`, `M^-_t` are closed, and spatial frontiers satisfy `∂_N(K^+_t) ⊆ M^+_t` and `∂_N(K^-_t) ⊆ M^-_t` (`Mplus_subset_M`, `Mminus_subset_M`, `isClosed_Mplus`, `isClosed_Mminus`, `isClosed_MplusSlice`, `isClosed_MminusSlice`, `frontier_KplusSlice_subset_MplusSlice`, `frontier_KminusSlice_subset_MminusSlice`).
   - **Lemma 2.8(1)–(2) & Canonical Cutoff** (`CurvedMCFGeneric/BarriersAndCutoff.lean`): Concrete quintic-Hermite `C²` `canonicalCutoff`, metric-space empty-ball barrier (`lem28_empty_ball`), finite speed of propagation (`lem28_finite_propagation`), and compact time-slabs (`lem28_compact_slab`), reused minimally from the companion paper's formalization.
   - **Lemma 3.1 Analytic & Measure-Theoretic Pillars** (`CurvedMCFGeneric/Sec3CyclicAnd4DKernel.lean`): Pointwise Young inequality (`lem31_young_pointwise`), uniform spacetime `L²`-curvature ceiling (`lem31_spacetime_L2_bound`), Euclidean first-variation Cauchy–Schwarz bound (`lem31_eucl_first_var_bound`), Fatou `lintegral` a.e.-finite first variation (`lem31_fatou_ae_finite`), and 4D-to-3D product-measure Fubini slicing (`lem31_product_slicing_area`).
   - **Lemma 3.2 Calibrated Paraboloid Barrier, BV `L¹`-Slicing & 4D Product Quartic-Kernel Supersolution** (`CurvedMCFGeneric/Sec3CyclicAnd4DKernel.lean`): Exact negative divergence of the calibrated curved paraboloid barrier `div(e^{-z/ε} ν) < 0` (`lem32_paraboloid_div_neg`) and `ε ↓ 0` shift limit (`lem32_paraboloid_shift_limit`); BV `L¹`-slicing estimate (`lem32_bv_L1_slicing_bound`), `t = 0` uniform `L¹` decay (`lem32_t0_L1_decay`), and open-slab `ε ↓ 0` extinction limit (`lem32_open_slab_bv_limit`); outer-regular Borel `t = 0` initial measure sandwich (`lem32_initial_measure_sandwich`); exact 4D quartic cancellation (`lem32_4d_quartic_cancel`), 3-hypersurface Hessian trace lower bound `≥ 6 - 26 K₀ r²` (`lem32_4d_trace_hess_lower`), exact 4D conjugate-heat identity (`lem32_4d_boxStar_exact`), **pointwise 4D supersolution `□*_{4D} W ≥ ‖H + V_{4D}‖² W ≥ 0`** (`lem32_4d_pointwise_supersol`), **4D product cutoff Young absorption with zero `H` leak** (`lem32_4d_gradPsi_norm_sq_le`, `lem32_4d_cutoff_young_absorption`), 4D exponential tail (`lem32_4d_cutoff_exp_tail`), `τ ↓ 0` clearing-out contradiction (`lem32_4d_clearing_out_contra`), compact minimum-time empty-ball enhanced-motion sandwiching (`lem32_enhanced_motion_empty_component`), and connectedness/clearing-out proof of `supp(B^+) = M^+` (`lem32_supp_Bplus_eq_Mplus`).
   - **Proposition 3.3 & Claim 3.4 Analytic, Algebraic & Topological Engines** (`CurvedMCFGeneric/Sec3PropTgenAndSpheres.lean`): Empty-ball closed-endpoint extension `prop33_part_a_closed_endpoint`, exact finite-measure area subtraction (`prop33_part_b_measure_equality`) and Brakke semi-monotonicity upgrade to every time (`prop33_part_b_upgrade_every_time`), phase dichotomy across smooth sheets (`prop33_step4_phase_dichotomy`), scale-overlap sign connectedness (`prop33_step4_scale_overlap_sign`), weak and strict mean-convex nesting (`prop33_step4_weak_and_strict_nesting`), direct derivation of `eq:init-disjoint-V` (`prop33_step5_init_disjoint_V`), shifted-avoidance non-fattening (`prop33_step5_shift_avoid_nonfattening`), Claim 3.4(a) second-derivative FTC ODE bootstrap (`claim34_part_a_bootstrap_ode`), Claim 3.4(b) implicit-function derivative floor (`claim34_part_b_deriv_lower`), common-domain strict ordering (`claim34_part_b_common_domain_ordering`), explicit `Homeomorph` onto the closed slab (`claim34_part_b_slab_homeomorph`), Gauss–Bonnet leaf bounds (`prop33_step6_gb_leaf_bound_oval`, `prop33_step6_gb_leaf_bound_cap`), homological rank bounds `ℤ^k ↪ 0 → k = 0` and `ℤ^k ↪ ℤ → k ≤ 1` (`prop33_step6_homological_torus_bound`), and supremum argument `T_* = T_gen` (`prop33_step6_genus_sup_eq_Tgen`).
   - **Lemma 4.1 & Theorem 1.2 Analytic & Second-Countable Topology Pillars** (`CurvedMCFGeneric/Sec4DensityDropAndGeneric.lean`): Uniform density ceiling `Λ₀` (`lem41_part1_uniform_density_ceiling`), infinite `tsum` dyadic-annuli Gaussian tail bound (`lem41_step2_dyadic_annuli_tail`), `λ → 0⁺` outer-annulus decay (`lem41_step2_outer_annulus_decay`), and unconditional second-countable isolated-point countability (`second_countable_isolated_countable`).
   - **Theorem 1.3 Topological & Barrier Pillars** (`CurvedMCFGeneric/Sec4FatDisc.lean`): IVT + clearing-out proof of `M^+ ⊆ M_∞` (`thm13_part1_Mplus_sub_Minf`), empty-ball barrier + continuity proof of `M_∞ ⊆ M^+` (`thm13_part1_Minf_sub_Mplus`, proving `u = 0` on `M_∞` without assuming `M_∞ ⊆ M`), common regular-time empty-interior characterization (`thm13_part2_regular_empty_interior_iff`), non-fattening interval equality & `T_fat ≤ T_disc` (`thm13_part2_nonfattening_and_Tfat_le_Tdisc`), fattened-ball persistence (`thm13_part2_fat_ball_persistence`), open-slab BV extinction contradiction (`thm13_part2_open_slab_bv_extinction_contra`, `thm13_part2_fattening_before_extinction`), and connected-component frontier contradiction (`thm13_part2_frontier_opposite_sign_contra`).
   - **Concrete Non-Empty Witnesses** (`CurvedMCFGeneric/Witnesses.lean`): `flatR3Geom`, saturated curved `posK0Geom` (`K₀ = 1/100`), concrete shrinking 2-sphere `shrinkingSphereLevelSet` and `shrinkingSphereFoliation` with unconditional proofs of empty spatial interior, `M^+ = M^- = M`, and `T_fat = T_disc = ⊤` (`witness_shrinkingSphere_Tfat_eq_Tdisc`); concrete `shrinkingSphereWeakSetFlow : WeakSetFlowData flatR3Geom` proving sphere-sweep avoidance via Euclidean triangle geometry and firing `lem28_empty_ball` and `lem28_finite_propagation` (`witness_shrinkingSphere_empty_ball_and_prop`); concrete lower- and upper-saturated `K₀ = 1/100` 4D curved frames (`saturatedCurvedFrame4D`, `upperSaturatedCurvedFrame4D`) firing `lem32_4d_pointwise_supersol`, `lem32_4d_cutoff_exp_tail`, and `lem32_paraboloid_div_neg` (`witness_4d_both_saturated_boundaries`); and non-vacuous consistency witnesses for all four external-literature interfaces.

2. **Parameterized Top-Level Main Theorems (Conditional on Typed Riemannian/GMT/PDE Interfaces & External Inputs):**
   - **Theorem 1.1 (`thm_1_1_spheres`, `thm_1_1_spheres_Tgen_eq_top`, `thm_1_1_spheres_uniqueness`):** Wires `prop33_part_a_closed_endpoint` (`lem28_empty_ball`), `prop33_step5_shift_avoid_nonfattening`, and `prop33_part_d_nongeneric_exists` (`CHH22EntropyGapInput`) directly into `BrendleGenusZeroInput` (`[Bre16, Thm. 2]`) to prove `T_gen = ⊤`, `M = M^- = M^+`, generic finite-time tangent flows, and `T_disc = ⊤` (with uniqueness among bounded almost-regular flows on `[0, T)` proved separately in `thm_1_1_spheres_uniqueness`), parameterized by the companion/Riemannian bridge hypotheses (`hTgen_pos`, `hShiftAndEntropy`, `hCompI_genus0`, and area-equality/support hypotheses for uniqueness).
   - **Theorem 1.2 (`thm_1_2_generic`, `thm_1_2_part1_countable_bad_slices`, `thm_1_2_part2_dense_Ginf`, `thm_1_2_part2_open_GT`):** Wires `lem41_part2_curved_density_drop` (`CCMS24bDensityDropInput`) and `second_countable_isolated_countable` into `thm_1_2_part1_countable_bad_slices`, and wires `thm_1_2_part1_countable_bad_slices` directly into `thm_1_2_generic` alongside `thm_1_2_part2_dense_Ginf` and `thm_1_2_part2_open_GT` (`CHH22EntropyGapInput`) to prove countability of bad slices along normal foliations, openness and density of `G_T`, and dense `G_δ` (comeager) status of `G_∞`, parameterized by the curved blow-up compactness / sandwiching limit interfaces (`hTubular`, `hOpenContra`).
   - **Theorem 1.3 (`thm_1_3_fat_disc` for Part (2); `thm13_part1_Mplus_sub_Minf` & `thm13_part1_Minf_sub_Mplus` for Part (1)):** Wires `thm13_part2_regular_empty_interior_iff`, `thm13_part2_nonfattening_and_Tfat_le_Tdisc`, `thm13_part2_fattening_before_extinction` (calling `thm13_part2_open_slab_bv_extinction_contra` → `lem32_open_slab_bv_limit`), `thm13_part2_fat_ball_persistence` (also unconditionally proving `Disjoint (B(x₀, ρ/2)) (M^+_{t₁})`), and `thm13_part2_frontier_opposite_sign_contra` to prove non-fattening coincidence on `[0, T_fat)` and `T_fat = T_disc`, parameterized by the level-set weak-set-flow, regular-time density, smooth one-sided half-ball, BV extinction slicing (`hExtBV`), and smooth two-sided opposite-sign approximation (`hOppositeSign`) interfaces.

---

## External Literature Inputs (Zero Custom `axiom` Declarations)

All four external theorems referenced are passed explicitly as typed structure arguments in `CurvedMCFGeneric/Defs.lean` (rather than proved in this Lean package):
1. **`[Bre16, Theorem 2]`** (`BrendleGenusZeroInput`): S. Brendle, *Embedded self-similar shrinkers of genus 0*, Ann. of Math. (2) **183** (2016), no. 2, 715–728.
2. **`[CHH22, Corollary 1.4]` / `[BW17, Corollary 1.2]`** (`CHH22EntropyGapInput`): K. Choi, R. Haslhofer, O. Hershkovits, *Ancient low-entropy flows, mean-convex neighborhoods, and uniqueness*, Acta Math. **228** (2022), 217–301; J. Bernstein, L. Wang, Duke Math. J. **166** (2017), 403–435.
3. **`[CCMS24b, Proposition 4.1]`** (`CCMS24bDensityDropInput`): O. Chodosh, K. Choi, C. Mantoulidis, F. Schulze, *Revisiting generic mean curvature flow in ℝ³*, arXiv:2409.01463v3 (2025).
4. **`[HW20, Theorem A2]`** (`HW20LocalizedAvoidanceInput`): O. Hershkovits, B. White, *Nonfattening of mean curvature flow at singularities of mean convex type*, Comm. Pure Appl. Math. **73** (2020), 558–580.

What is not formalized in Lean (due to Mathlib `v4.37.1` gaps in Riemannian geometry and GMT/PDE): smooth Riemannian manifolds with Levi-Civita connection and geodesic exponential maps, Nash isometric embeddings, De Giorgi–Tamanini BV regularity, Brakke varifolds and Allard compactness, mod-2 flat chains, parabolic viscosity level-set PDE existence/comparison, White's stratification and local regularity, and Federer–Fleming area-minimizing currents.

---

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which automatically fetches the pinned Lean `v4.37.1` toolchain from `lean-toolchain`), then from `lean/` run:

```bash
lake build CurvedMCFGeneric && lake env lean PrintAxioms.lean && lake env lean PrintAxioms_All.lean
```

Expected output: `Build completed successfully` with zero errors and zero warnings, followed by `#check` signatures and `#print axioms` lines confirming that all `91/91` exported declarations depend strictly on Lean's standard foundational axioms (with zero custom axioms and zero `sorry`).

---

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0.
