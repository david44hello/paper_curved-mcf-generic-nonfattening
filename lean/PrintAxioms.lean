module

public import CurvedMCFGeneric

/-!
# Axiom Audit — Main Theorems, Analytic Pillars & Concrete Witnesses

Checks the types and axioms of the headline theorems (`thm_1_1_spheres`, `thm_1_2_generic`,
`thm_1_3_fat_disc`), key unconditional pillars, and concrete witnesses.
-/

open CurvedMCFGeneric

#check @thm_1_1_spheres
#check @thm_1_1_spheres_uniqueness
#check @thm_1_2_generic
#check @thm_1_2_part1_countable_bad_slices
#check @thm_1_3_fat_disc
#check @lem32_4d_pointwise_supersol
#check @lem32_paraboloid_div_neg
#check @lem41_step2_dyadic_annuli_tail
#check @second_countable_isolated_countable
#check @witness_shrinkingSphere_Tfat_eq_Tdisc
#check @witness_4d_supersol_and_paraboloid

#print axioms thm_1_1_spheres
#print axioms thm_1_1_spheres_uniqueness
#print axioms thm_1_2_generic
#print axioms thm_1_2_part1_countable_bad_slices
#print axioms thm_1_3_fat_disc
#print axioms lem32_4d_pointwise_supersol
#print axioms lem32_paraboloid_div_neg
#print axioms lem41_step2_dyadic_annuli_tail
#print axioms second_countable_isolated_countable
#print axioms witness_shrinkingSphere_Tfat_eq_Tdisc
#print axioms witness_4d_supersol_and_paraboloid
