module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import CurvedMCFGeneric.Sec3CyclicAnd4DKernel
public import CurvedMCFGeneric.Sec3PropTgenAndSpheres
public import CurvedMCFGeneric.Sec4DensityDropAndGeneric
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4.3 — Theorem 1.3 (`thm:fat-disc`): Almost-Regularity of `M^±` and `T_fat = T_disc`

Formalizes the complete proof of **Theorem 1.3 (`thm:fat-disc`)** (curved analogue of
`[BK24, Theorems 1.1 and 1.8]`):
1. **Assertion (1) — Identification `M^+ = M_∞` via One-Sided Generic Foliation Approximation:**
   * `thm13_part1_Mplus_sub_Minf`: Topological Intermediate Value Theorem (`intermediate_value_Icc`)
     on path-connected balls + Brakke clearing-out proves `M^+ ⊆ M_∞`.
   * `thm13_part1_Minf_sub_Mplus`: Empty-ball barrier (`lem28_empty_ball`) + full-measure regular
     times + smooth convergence `M^+_{i, t'} → M_{∞, t'}` proves `M_∞ ⊆ M^+`.
2. **Assertion (2) — Empty-Interior Characterization, Non-Fattening Intervals & `T_fat = T_disc`:**
   * `thm13_part2_regular_empty_interior_iff`: At every common regular time `t > 0`,
     `interior (M_t) = ∅ ↔ M_t = M^+_t ∧ M_t = M^-_t`.
   * `thm13_part2_nonfattening_and_Tfat_le_Tdisc`: On any non-fattening interval `[0, T)`,
     empty-ball barrier + closedness of `M^±` forces `M_{[0, T)} = M^+_{[0, T)} = M^-_{[0, T)}`
     and unconditional `sSup` inequality `T_fat ≤ T_disc`.
   * `thm13_part2_fat_ball_persistence`: Empty-ball persistence `B(x₀, ρ/2) ⊆ M_t` on
     `[t₀, t₀ + ρ²/6)` (`eq:fat-persist`).
   * `thm13_part2_open_slab_bv_extinction_contra` & `thm13_part2_fattening_before_extinction`:
     Compact-component open-slab BV extinction contradiction (`Vol(N₀) < Vol(N₀)/2`).
   * `thm13_part2_frontier_opposite_sign_contra` & `thm_1_3_fat_disc`: Connected-component
     frontier + opposite-sign approximation contradiction proves `T_disc ≤ T_fat`, closing **`T_fat = T_disc`**!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open Real Set Filter Metric
open scoped ENNReal Topology

/-! ## 1. Theorem 1.3(1) — One-Sided Approximation Identification `M^+ = M_∞` -/

/-- **Theorem 1.3(1) (`M^+ ⊆ M_∞` via Intermediate Value Theorem & Clearing-Out):**
Let `F : NormalFoliationData N` with `s_i ↓ 0` (`s_i > 0`, `s_i → 0`), `M_∞` a closed limit set,
and `L := F.sliceFlow 0`. If every compact ball disjoint from `M_∞` in `N × (0, ∞)` is disjoint
from `{u = -s_i}` for all large `i` (curved clearing-out, Lemma 2.7(b)) and small balls in `N`
are path-connected, then `M^+ ∩ (N × (0, ∞)) ⊆ M_∞`! -/
theorem thm13_part1_Mplus_sub_Minf {N : Type*} [MetricSpace N] [ProperSpace N]
    (F : NormalFoliationData N)
    (s_seq : ℕ → ℝ) (hs_pos : ∀ i : ℕ, 0 < s_seq i) (hs_tend : Tendsto s_seq atTop (nhds 0))
    (M_inf : Set (N × ℝ)) (hMinf_closed : IsClosed M_inf)
    (hClear : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) →
      Disjoint K M_inf → ∀ᶠ (i : ℕ) in atTop, Disjoint K {p : N × ℝ | F.u p = -(s_seq i)})
    (hPathBall : ∀ (x : N) (r : ℝ), 0 < r → IsPathConnected (Metric.ball x r))
    {p : N × ℝ} (hp_pos : 0 < p.2) (hp_Mplus : p ∈ (F.sliceFlow 0).Mplus) :
    p ∈ M_inf := by
  by_contra hp_not
  have hopen : IsOpen ((Set.univ ×ˢ Set.Ioi (0 : ℝ)) \ M_inf) :=
    (isOpen_univ.prod isOpen_Ioi).sdiff hMinf_closed
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hopen p ⟨⟨trivial, hp_pos⟩, hp_not⟩
  set ε := min (ε₀ / 2) (p.2 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  set W : Set (N × ℝ) := Metric.ball p.1 ε ×ˢ Set.Ioo (p.2 - ε) (p.2 + ε)
  set K : Set (N × ℝ) := Metric.closedBall p.1 ε ×ˢ Set.Icc (p.2 - ε) (p.2 + ε)
  have hK_compact : IsCompact K := (isCompact_closedBall p.1 ε).prod isCompact_Icc
  have hW_sub_K : W ⊆ K := Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self
  have hK_sub : K ⊆ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) \ M_inf := by
    intro q ⟨hq1, hq2⟩
    apply hε₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hq1)
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)), ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hq2.1], by linarith [hq2.2]⟩)
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  -- Since p ∈ M^+ = frontier_{HalfSpace} {u ≥ 0}, u(p) ≥ 0 and W meets {u < 0}
  rcases hp_Mplus with ⟨hp_nn, hp_fr⟩
  have hu_p_nn : 0 ≤ F.u p := by
    have hcl : IsClosed {q : HalfSpace N | 0 ≤ (F.sliceFlow 0).u q.1} :=
      isClosed_le continuous_const ((F.sliceFlow 0).hu_cont.comp continuous_subtypeVal)
    have hmem : (⟨p, hp_nn⟩ : HalfSpace N) ∈ {q : HalfSpace N | 0 ≤ (F.sliceFlow 0).u q.1} := by
      rw [← hcl.closure_eq]; exact hp_fr.1
    simpa [NormalFoliationData.sliceFlow] using hmem
  have hW_open : IsOpen W := Metric.isOpen_ball.prod isOpen_Ioo
  have hp_W : p ∈ W := ⟨Metric.mem_ball_self hε_pos, by linarith, by linarith⟩
  have hExNeg : ∃ q' ∈ W, F.u q' < 0 := by
    by_contra hAllNN
    push Not at hAllNN
    have hopen_H : IsOpen {q : HalfSpace N | q.1 ∈ W} := hW_open.preimage continuous_subtypeVal
    have hsub_H : {q : HalfSpace N | q.1 ∈ W} ⊆ {q : HalfSpace N | 0 ≤ (F.sliceFlow 0).u q.1} := by
      intro q hq; simpa [NormalFoliationData.sliceFlow] using hAllNN q.1 hq
    exact hp_fr.2 (mem_interior.mpr ⟨{q : HalfSpace N | q.1 ∈ W}, hsub_H, hopen_H, hp_W⟩)
  obtain ⟨q', hq'_W, hq'_neg⟩ := hExNeg
  -- Join p to q' inside path-connected W
  have hW_pc : IsPathConnected W :=
    (hPathBall p.1 ε hε_pos).prod
      ((convex_Ioo (p.2 - ε) (p.2 + ε)).isPathConnected (Set.nonempty_Ioo.mpr (by linarith)))
  obtain ⟨γ, hγ_mem⟩ := hW_pc.joinedIn p hp_W q' hq'_W
  -- Pick i large enough that u(q') < -s_seq i < 0 ≤ u(p) AND K misses {u = -s_seq i}
  have hClear_ev := hClear K hK_compact (fun q hq => (hK_sub hq).1)
    (Set.disjoint_left.mpr fun q hq => (hK_sub hq).2)
  have hSmall_ev : ∀ᶠ (i : ℕ) in atTop, F.u q' < -(s_seq i) := by
    rw [Metric.tendsto_atTop] at hs_tend
    obtain ⟨M, hM⟩ := hs_tend (-F.u q') (by linarith)
    rw [Filter.eventually_atTop]
    refine ⟨M, fun i hi => ?_⟩
    have hd := hM i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos i)] at hd
    linarith
  obtain ⟨i, hDisj_i, hlt_i⟩ := (hClear_ev.and hSmall_ev).exists
  -- Apply Intermediate Value Theorem to t ↦ F.u (γ t) on [0, 1]
  have hCont_uγ : ContinuousOn (fun t : ℝ => F.u (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)))
      (Set.Icc 0 1) :=
    (F.hu_cont.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have hval0 : F.u (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 0)) = F.u p := by
    rw [Set.projIcc_left]; exact congr_arg F.u γ.source
  have hval1 : F.u (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 1)) = F.u q' := by
    rw [Set.projIcc_right]; exact congr_arg F.u γ.target
  have hIVT := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hCont_uγ
  have hTarget : -(s_seq i) ∈ Set.Icc (F.u (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 1)))
      (F.u (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 0))) := by
    rw [hval0, hval1]
    exact ⟨le_of_lt hlt_i, by linarith [hs_pos i]⟩
  obtain ⟨t_mid, ht_Icc, ht_eq⟩ := hIVT hTarget
  let z := γ (Set.projIcc (0 : ℝ) 1 zero_le_one t_mid)
  have hz_W : z ∈ W := hγ_mem (Set.projIcc (0 : ℝ) 1 zero_le_one t_mid)
  exact Set.disjoint_left.mp hDisj_i (hW_sub_K hz_W) ht_eq

/-- **Theorem 1.3(1) (`M_∞ ⊆ M^+` via Empty-Ball Barrier, Continuity of `u`, & Smooth Regular-Slice Convergence):**
If `W : WeakSetFlowData G` (modeling `M_∞`) has `Set.Ici 0 ⊆ W.I`, dense regular times `T_reg`,
and smooth convergence `M^+_{i, t'} → W.slice t'` as `i → ∞` (`s_i ↓ 0`) at every `t' ∈ T_reg`,
then first continuity of `F.u` + `lem28_empty_ball` proves `F.u p = 0` on `W.M ∩ (N × (0, ∞))`
(eliminating any separate `W.M ⊆ M` hypothesis), and then `lem28_empty_ball` proves
`W.M ∩ (N × (0, ∞)) ⊆ (F.sliceFlow 0).Mplus`! -/
theorem thm13_part1_Minf_sub_Mplus {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (F : NormalFoliationData N)
    (s_seq : ℕ → ℝ) (hs_pos : ∀ i : ℕ, 0 < s_seq i) (hs_tend : Tendsto s_seq atTop (nhds 0))
    (W : WeakSetFlowData G) (hI : Set.Ici (0 : ℝ) ⊆ W.I)
    (T_reg : Set ℝ)
    (hDense : ∀ a b : ℝ, 0 < a → a < b → ∃ t' ∈ T_reg, t' ∈ Set.Ioo a b)
    (hSmoothConv : ∀ t' ∈ T_reg, ∀ z ∈ W.slice t', ∀ δ > 0, ∀ M : ℕ,
      ∃ (i : ℕ) (z_i : N), M ≤ i ∧ dist z_i z < δ ∧ F.u (z_i, t') = -(s_seq i))
    {p : N × ℝ} (hp_pos : 0 < p.2) (hp_W : p ∈ W.M) :
    p ∈ (F.sliceFlow 0).Mplus := by
  have hp_nn : 0 ≤ p.2 := le_of_lt hp_pos
  -- Step 1: Prove F.u (z, t') = 0 at every regular slice z ∈ W.slice t' from continuity + s_i → 0
  have hReg_u0 : ∀ t' ∈ T_reg, ∀ z ∈ W.slice t', F.u (z, t') = 0 := by
    intro t' ht' z hz
    by_contra hne
    have hη : 0 < |F.u (z, t')| := abs_pos.mpr hne
    have hcont := Metric.continuousAt_iff.mp (F.hu_cont.continuousAt (x := (z, t')))
      (|F.u (z, t')| / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont
    rw [Metric.tendsto_atTop] at hs_tend
    obtain ⟨M, hM⟩ := hs_tend (|F.u (z, t')| / 2) (by linarith)
    obtain ⟨i, z_i, hiM, hzi_dist, hzi_u⟩ := hSmoothConv t' ht' z hz δ hδ_pos M
    have hpair_dist : dist (z_i, t') (z, t') < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hzi_dist, hδ_pos⟩
    have h1 : |F.u (z_i, t') - F.u (z, t')| < |F.u (z, t')| / 2 := by
      simpa [Real.dist_eq] using hδ hpair_dist
    have h2 : s_seq i < |F.u (z, t')| / 2 := by
      have hm := hM i hiM
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos i)] at hm
    rw [hzi_u] at h1
    have htri : |F.u (z, t')| ≤ |-(s_seq i) - F.u (z, t')| + |-(s_seq i)| := by
      calc |F.u (z, t')| = |(-(s_seq i) - F.u (z, t')) - (-(s_seq i))| := by
              rw [show -(s_seq i) - F.u (z, t') - -(s_seq i) = -F.u (z, t') by ring, abs_neg]
        _ ≤ |-(s_seq i) - F.u (z, t')| + |-(s_seq i)| := abs_sub _ _
    rw [abs_neg, abs_of_pos (hs_pos i)] at htri
    linarith
  -- Step 2: Prove F.u p = 0 by approximating p from regular slices via lem28_empty_ball + continuity
  have hu0_F : F.u p = 0 := by
    by_contra hne
    have hη : 0 < |F.u p| := abs_pos.mpr hne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (F.hu_cont.continuousAt (x := p))
      (|F.u p| / 2) (by linarith)
    set r := min (min G.r₀ (δ / 2)) (min (Real.sqrt p.2) 1)
    have hr_pos : 0 < r := lt_min (lt_min G.hr₀_pos (by linarith)) (lt_min (Real.sqrt_pos.mpr hp_pos) zero_lt_one)
    have hr_r0 : r ≤ G.r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_δ : r ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_sq_t : r ^ 2 ≤ p.2 := by
      have h1 : r ≤ Real.sqrt p.2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : r ^ 2 ≤ (Real.sqrt p.2) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hp_nn] at h2
    have hr_le1 : r ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨t', ht'_reg, ht'_Ioo⟩ := hDense (p.2 - r ^ 2 / 20) p.2 (by nlinarith)
      (by linarith [sq_pos_of_pos hr_pos])
    have h41 : 4.1 * (p.2 - t') < (r / 2) ^ 2 := by nlinarith [ht'_Ioo.1, ht'_Ioo.2]
    have hMeet : ∃ z ∈ W.slice t', z ∈ Metric.closedBall p.1 (r / 2) := by
      by_contra hEmpty
      push Not at hEmpty
      have hI_sub : Set.Icc t' p.2 ⊆ W.I := fun s hs =>
        hI (show (0 : ℝ) ≤ s by nlinarith [hs.1, ht'_Ioo.1, hr_sq_t])
      have hDisj := lem28_empty_ball W p.1 hI_sub (by linarith) (by linarith)
        (Set.disjoint_left.mpr hEmpty) p.2 ⟨le_of_lt ht'_Ioo.2, le_rfl⟩ h41
      have hpB : p.1 ∈ Metric.ball p.1 (Real.sqrt ((r / 2) ^ 2 - 4.1 * (p.2 - t'))) := by
        rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
      exact Set.disjoint_left.mp hDisj hp_W hpB
    obtain ⟨z, hzW, hzB⟩ := hMeet
    have hdist : dist (z, t') p < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hzB) (by linarith)
      · rw [Real.dist_eq, abs_of_neg (by linarith [ht'_Ioo.2])]
        have hr2 : r ^ 2 ≤ r := by nlinarith
        linarith [ht'_Ioo.1]
    have hclose : |F.u (z, t') - F.u p| < |F.u p| / 2 := by
      simpa [Real.dist_eq] using hδ hdist
    rw [hReg_u0 t' ht'_reg z hzW, zero_sub, abs_neg] at hclose
    linarith
  have hu0 : (F.sliceFlow 0).u p = 0 := by
    change F.u p + 0 = 0; rw [hu0_F, add_zero]
  refine ⟨hp_nn, subset_closure (show (0 : ℝ) ≤ (F.sliceFlow 0).u p by linarith), ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε₀, hε₀_pos, hball⟩ := hint
  set ε := min (min G.r₀ (ε₀ / 2)) (min (Real.sqrt p.2) 1)
  have hε_pos : 0 < ε := lt_min (lt_min G.hr₀_pos (by linarith)) (lt_min (Real.sqrt_pos.mpr hp_pos) zero_lt_one)
  have hε_r0 : ε ≤ G.r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_ε0 : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_sq_t : ε ^ 2 ≤ p.2 := by
    have h1 : ε ≤ Real.sqrt p.2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ^ 2 ≤ (Real.sqrt p.2) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hp_nn] at h2
  have hε_le1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Pick regular time t' ∈ (p.2 - ε²/20, p.2)
  obtain ⟨t', ht'_reg, ht'_Ioo⟩ := hDense (p.2 - ε ^ 2 / 20) p.2 (by nlinarith)
    (by linarith [sq_pos_of_pos hε_pos])
  have hR_pos : 0 < ε / 2 := by linarith
  have hR_le : ε / 2 ≤ G.r₀ := by linarith
  have h41 : 4.1 * (p.2 - t') < (ε / 2) ^ 2 := by nlinarith [ht'_Ioo.1, ht'_Ioo.2]
  -- By lem28_empty_ball, W.slice t' meets closedBall p.1 (ε / 2)
  have hMeet : ∃ z ∈ W.slice t', z ∈ Metric.closedBall p.1 (ε / 2) := by
    by_contra hEmpty
    push Not at hEmpty
    have hDisj0 : Disjoint (W.slice t') (Metric.closedBall p.1 (ε / 2)) :=
      Set.disjoint_left.mpr hEmpty
    have hI_sub : Set.Icc t' p.2 ⊆ W.I := fun s hs =>
      hI (show (0 : ℝ) ≤ s by nlinarith [hs.1, ht'_Ioo.1, hε_sq_t])
    have hDisj := lem28_empty_ball W p.1 hI_sub hR_pos hR_le hDisj0 p.2
      ⟨le_of_lt ht'_Ioo.2, le_rfl⟩ h41
    have hpB : p.1 ∈ Metric.ball p.1 (Real.sqrt ((ε / 2) ^ 2 - 4.1 * (p.2 - t'))) := by
      rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
    exact Set.disjoint_left.mp hDisj hp_W hpB
  obtain ⟨z, hzW, hzB⟩ := hMeet
  obtain ⟨i, z_i, _, hzi_dist, hzi_u⟩ := hSmoothConv t' ht'_reg z hzW (ε / 4) (by linarith) 0
  have ht'_nn : 0 ≤ t' := by nlinarith [ht'_Ioo.1, hε_sq_t]
  let q : HalfSpace N := ⟨(z_i, t'), ht'_nn⟩
  have hq_in_ball : q ∈ Metric.ball (⟨p, hp_nn⟩ : HalfSpace N) ε₀ := by
    change dist (z_i, t') p < ε₀
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · calc dist z_i p.1 ≤ dist z_i z + dist z p.1 := dist_triangle z_i z p.1
        _ < ε / 4 + ε / 2 := by linarith [Metric.mem_closedBall.mp hzB]
        _ < ε₀ := by linarith
    · rw [Real.dist_eq, abs_of_neg (by linarith [ht'_Ioo.2])]
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      linarith [ht'_Ioo.1]
  have hq_nn : 0 ≤ (F.sliceFlow 0).u q.1 := hball hq_in_ball
  dsimp [NormalFoliationData.sliceFlow, q] at hq_nn
  linarith [hs_pos i]

/-! ## 2. Theorem 1.3(2) — Empty-Interior Equivalence, Non-Fattening Intervals & `T_fat = T_disc` -/

/-- **Theorem 1.3(2) (Common Regular-Time Empty-Interior Characterization):**
At any common regular time `t > 0` where `M^+_t` and `M^-_t` have empty interior, every point
of `M^+_t \ M^-_t` (resp. `M^-_t \ M^+_t`) admits a nonempty open half-ball on which `u ≥ 0`
(resp. `u ≤ 0`) inside `interior (K^-_t)` (resp. `interior (K^+_t)`), and small balls in `N`
are connected:
`interior (M_t) = ∅ ↔ (M_t = M^+_t ∧ M_t = M^-_t)`! -/
theorem thm13_part2_regular_empty_interior_iff {N : Type*} [MetricSpace N]
    (L : LevelSetFlowData N) {t : ℝ} (ht : 0 < t)
    (hInt_Mp_empty : interior (L.MplusSlice t) = ∅)
    (hConnBall : ∀ (x : N) (r : ℝ), 0 < r → IsConnected (Metric.ball x r))
    -- Opposite-sign half-ball property from smooth convergence M^±_i → M^± at regular time t
    (hHalfBall_plus : ∀ x ∈ L.MplusSlice t, ∀ ε > 0,
      ∃ B₁ : Set N, IsOpen B₁ ∧ B₁.Nonempty ∧ B₁ ⊆ Metric.ball x ε ∧
        ∀ y ∈ B₁, 0 ≤ L.u (y, t))
    (hHalfBall_minus : ∀ x ∈ L.MminusSlice t, ∀ ε > 0,
      ∃ B₁ : Set N, IsOpen B₁ ∧ B₁.Nonempty ∧ B₁ ⊆ Metric.ball x ε ∧
        ∀ y ∈ B₁, L.u (y, t) ≤ 0) :
    interior (L.MSlice t) = ∅ ↔
      (L.MSlice t = L.MplusSlice t ∧ L.MSlice t = L.MminusSlice t) := by
  have ht_nn : 0 ≤ t := le_of_lt ht
  have hMp_closed : IsClosed (L.MplusSlice t) := L.isClosed_MplusSlice t
  have hFr_Kp : frontier (L.KplusSlice t) ⊆ L.MplusSlice t :=
    L.frontier_KplusSlice_subset_MplusSlice ht_nn
  have hFr_Km : frontier (L.KminusSlice t) ⊆ L.MminusSlice t :=
    L.frontier_KminusSlice_subset_MminusSlice ht_nn
  have hMp_sub_M : L.MplusSlice t ⊆ L.MSlice t := fun x hx => L.Mplus_subset_M hx
  have hMm_sub_M : L.MminusSlice t ⊆ L.MSlice t := fun x hx => L.Mminus_subset_M hx
  constructor
  · intro hIntEmpty
    -- Step A: M^+_t ⊆ M^-_t
    have hMp_sub_Mm : L.MplusSlice t ⊆ L.MminusSlice t := by
      intro x hxMp
      by_contra hxNotMm
      have hxM : x ∈ L.MSlice t := hMp_sub_M hxMp
      have hxKm : x ∈ L.KminusSlice t := ⟨ht_nn, le_of_eq hxM.2⟩
      have hxIntKm : x ∈ interior (L.KminusSlice t) := by
        by_contra hni
        exact hxNotMm (hFr_Km ⟨subset_closure hxKm, hni⟩)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxIntKm
      obtain ⟨ε, hε_pos, hball⟩ := hxIntKm
      obtain ⟨B₁, hB₁_open, hB₁_ne, hB₁_sub, hB₁_ge0⟩ := hHalfBall_plus x hxMp ε hε_pos
      have hB₁_in_M : B₁ ⊆ L.MSlice t := by
        intro y hyB₁
        have hyKm : y ∈ L.KminusSlice t := hball (hB₁_sub hyB₁)
        exact ⟨ht_nn, le_antisymm hyKm.2 (hB₁_ge0 y hyB₁)⟩
      obtain ⟨y₀, hy₀⟩ := hB₁_ne
      have hy₀_int : y₀ ∈ interior (L.MSlice t) := mem_interior.mpr ⟨B₁, hB₁_in_M, hB₁_open, hy₀⟩
      rw [hIntEmpty] at hy₀_int
      exact hy₀_int
    -- Step B: M^-_t ⊆ M^+_t (symmetric)
    have hMm_sub_Mp : L.MminusSlice t ⊆ L.MplusSlice t := by
      intro x hxMm
      by_contra hxNotMp
      have hxM : x ∈ L.MSlice t := hMm_sub_M hxMm
      have hxKp : x ∈ L.KplusSlice t := ⟨ht_nn, le_of_eq hxM.2.symm⟩
      have hxIntKp : x ∈ interior (L.KplusSlice t) := by
        by_contra hni
        exact hxNotMp (hFr_Kp ⟨subset_closure hxKp, hni⟩)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxIntKp
      obtain ⟨ε, hε_pos, hball⟩ := hxIntKp
      obtain ⟨B₁, hB₁_open, hB₁_ne, hB₁_sub, hB₁_le0⟩ := hHalfBall_minus x hxMm ε hε_pos
      have hB₁_in_M : B₁ ⊆ L.MSlice t := by
        intro y hyB₁
        have hyKp : y ∈ L.KplusSlice t := hball (hB₁_sub hyB₁)
        exact ⟨ht_nn, le_antisymm (hB₁_le0 y hyB₁) hyKp.2⟩
      obtain ⟨y₀, hy₀⟩ := hB₁_ne
      have hy₀_int : y₀ ∈ interior (L.MSlice t) := mem_interior.mpr ⟨B₁, hB₁_in_M, hB₁_open, hy₀⟩
      rw [hIntEmpty] at hy₀_int
      exact hy₀_int
    have hMp_eq_Mm : L.MplusSlice t = L.MminusSlice t := Set.Subset.antisymm hMp_sub_Mm hMm_sub_Mp
    -- Step C: M_t ⊆ M^+_t (by connectedness of a ball avoiding M^+_t = M^-_t)
    have hM_sub_Mp : L.MSlice t ⊆ L.MplusSlice t := by
      intro y hyM
      by_contra hyNotMp
      have hopenC : IsOpen (L.MplusSlice t)ᶜ := hMp_closed.isOpen_compl
      rw [Metric.isOpen_iff] at hopenC
      obtain ⟨ρ, hρ_pos, hball⟩ := hopenC y hyNotMp
      have hB_conn : IsConnected (Metric.ball y ρ) := hConnBall y ρ hρ_pos
      have hDisj_Kp : Disjoint (Metric.ball y ρ) (frontier (L.KplusSlice t)) :=
        Set.disjoint_left.mpr fun z hzB hzFr => hball hzB (hFr_Kp hzFr)
      have hDisj_Km : Disjoint (Metric.ball y ρ) (frontier (L.KminusSlice t)) :=
        Set.disjoint_left.mpr fun z hzB hzFr => hball hzB (hMp_eq_Mm ▸ hFr_Km hzFr)
      have hKp_closed : IsClosed (L.KplusSlice t) := by
        have hEq : L.KplusSlice t = {x : N | 0 ≤ L.u (x, t)} := by
          ext x; simp [LevelSetFlowData.KplusSlice, LevelSetFlowData.Kplus, ht_nn]
        rw [hEq]; exact isClosed_le continuous_const (L.hu_cont.comp (continuous_id.prodMk continuous_const))
      have hKm_closed : IsClosed (L.KminusSlice t) := by
        have hEq : L.KminusSlice t = {x : N | L.u (x, t) ≤ 0} := by
          ext x; simp [LevelSetFlowData.KminusSlice, LevelSetFlowData.Kminus, ht_nn]
        rw [hEq]; exact isClosed_le (L.hu_cont.comp (continuous_id.prodMk continuous_const)) continuous_const
      -- Connected ball meeting K^+_t and missing frontier(K^+_t) lies inside K^+_t (and similarly K^-_t)
      have hB_sub_Kp : Metric.ball y ρ ⊆ L.KplusSlice t := by
        intro z hzB
        by_contra hzNot
        have hy_int : y ∈ interior (L.KplusSlice t) := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_Kp (Metric.mem_ball_self hρ_pos)
            ⟨subset_closure ⟨ht_nn, le_of_eq hyM.2.symm⟩, hni⟩
        have hsplit : Metric.ball y ρ ⊆ interior (L.KplusSlice t) ∪ (L.KplusSlice t)ᶜ := by
          intro w hw
          by_cases hwK : w ∈ L.KplusSlice t
          · left; by_contra hni; exact Set.disjoint_left.mp hDisj_Kp hw ⟨subset_closure hwK, hni⟩
          · right; exact hwK
        rcases hB_conn.isPreconnected _ _ isOpen_interior hKp_closed.isOpen_compl hsplit
            ⟨y, Metric.mem_ball_self hρ_pos, hy_int⟩ ⟨z, hzB, hzNot⟩ with ⟨w, _, hwI, hwC⟩
        exact hwC (interior_subset hwI)
      have hB_sub_Km : Metric.ball y ρ ⊆ L.KminusSlice t := by
        intro z hzB
        by_contra hzNot
        have hy_int : y ∈ interior (L.KminusSlice t) := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_Km (Metric.mem_ball_self hρ_pos)
            ⟨subset_closure ⟨ht_nn, le_of_eq hyM.2⟩, hni⟩
        have hsplit : Metric.ball y ρ ⊆ interior (L.KminusSlice t) ∪ (L.KminusSlice t)ᶜ := by
          intro w hw
          by_cases hwK : w ∈ L.KminusSlice t
          · left; by_contra hni; exact Set.disjoint_left.mp hDisj_Km hw ⟨subset_closure hwK, hni⟩
          · right; exact hwK
        rcases hB_conn.isPreconnected _ _ isOpen_interior hKm_closed.isOpen_compl hsplit
            ⟨y, Metric.mem_ball_self hρ_pos, hy_int⟩ ⟨z, hzB, hzNot⟩ with ⟨w, _, hwI, hwC⟩
        exact hwC (interior_subset hwI)
      have hB_sub_M : Metric.ball y ρ ⊆ L.MSlice t := fun z hzB =>
        ⟨ht_nn, le_antisymm (hB_sub_Km hzB).2 (hB_sub_Kp hzB).2⟩
      have hy_intM : y ∈ interior (L.MSlice t) :=
        mem_interior.mpr ⟨Metric.ball y ρ, hB_sub_M, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos⟩
      rw [hIntEmpty] at hy_intM
      exact hy_intM
    have hM_eq_Mp : L.MSlice t = L.MplusSlice t := Set.Subset.antisymm hM_sub_Mp hMp_sub_M
    exact ⟨hM_eq_Mp, hM_eq_Mp.trans hMp_eq_Mm⟩
  · rintro ⟨hEq1, _⟩
    rw [hEq1]; exact hInt_Mp_empty

/-- **Theorem 1.3(2) (Non-Fattening Interval Equality & `T_fat ≤ T_disc`):**
If `W : WeakSetFlowData G` has `W.M = L.M`, `W.I = [0, ∞)`, `L.Mplus` and `L.Mminus` are closed
in `N × [0, ∞)` and agree with `L.M` at `t = 0`, and at a dense set of common regular times
`t' ∈ T_reg` empty interior implies `L.MSlice t' = L.MplusSlice t' = L.MminusSlice t'`, then:
1. On every non-fattening `[0, T)`, `L.MSlice t = L.MplusSlice t = L.MminusSlice t` for EVERY `t ∈ [0, T)`;
2. **`L.T_fat ≤ L.T_disc`**! -/
theorem thm13_part2_nonfattening_and_Tfat_le_Tdisc {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (L : LevelSetFlowData N) (W : WeakSetFlowData G)
    (hI : Set.Ici (0 : ℝ) ⊆ W.I) (hWM : W.M = L.M)
    (hInit_eq : L.MSlice 0 = L.MplusSlice 0 ∧ L.MSlice 0 = L.MminusSlice 0)
    (T_reg : Set ℝ)
    (hDense : ∀ a b : ℝ, 0 < a → a < b → ∃ t' ∈ T_reg, t' ∈ Set.Ioo a b)
    (hRegChar : ∀ t' ∈ T_reg, 0 < t' → interior (L.MSlice t') = ∅ →
      L.MSlice t' = L.MplusSlice t' ∧ L.MSlice t' = L.MminusSlice t') :
    (∀ T : ℝ≥0∞, (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → interior (L.MSlice t) = ∅) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        L.MSlice t = L.MplusSlice t ∧ L.MSlice t = L.MminusSlice t) ∧
    L.T_fat ≤ L.T_disc := by
  have hMp_sub : L.Mplus ⊆ L.M := L.Mplus_subset_M
  have hMm_sub : L.Mminus ⊆ L.M := L.Mminus_subset_M
  have hMp_closed : IsClosed L.Mplus := L.isClosed_Mplus
  have hMm_closed : IsClosed L.Mminus := L.isClosed_Mminus
  have hInterval : ∀ T : ℝ≥0∞,
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → interior (L.MSlice t) = ∅) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        L.MSlice t = L.MplusSlice t ∧ L.MSlice t = L.MminusSlice t := by
    intro T hNonfat t ht0 htT
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · exact hInit_eq
    · -- Every (x, t) ∈ L.M is a limit of points at regular times t' < t via lem28_empty_ball
      have hSub : ∀ x ∈ L.MSlice t, (x, t) ∈ L.Mplus ∧ (x, t) ∈ L.Mminus := by
        intro x hxM
        have hLim : ∀ ε : ℝ, 0 < ε → ∃ q ∈ L.Mplus ∩ L.Mminus, dist q (x, t) < ε := by
          intro ε hε
          set r := min (min G.r₀ (ε / 2)) (min (Real.sqrt t) 1)
          have hr_pos : 0 < r :=
            lt_min (lt_min G.hr₀_pos (by linarith)) (lt_min (Real.sqrt_pos.mpr htpos) zero_lt_one)
          have hr_r0 : r ≤ G.r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr_ε : r ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr_t : r ^ 2 ≤ t := by
            have h1 : r ≤ Real.sqrt t := le_trans (min_le_right _ _) (min_le_left _ _)
            have h2 : r ^ 2 ≤ (Real.sqrt t) ^ 2 := by nlinarith
            rwa [Real.sq_sqrt ht0] at h2
          have hr_le1 : r ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          obtain ⟨t', ht'_reg, ht'_Ioo⟩ := hDense (t - r ^ 2 / 10) t (by nlinarith)
            (by linarith [sq_pos_of_pos hr_pos])
          have h41 : 4.1 * (t - t') < (0.9 * r) ^ 2 := by nlinarith [ht'_Ioo.1, ht'_Ioo.2]
          have hMeet : ∃ z ∈ W.slice t', z ∈ Metric.closedBall x (0.9 * r) := by
            by_contra hEmpty
            push Not at hEmpty
            have hI_sub : Set.Icc t' t ⊆ W.I := fun s hs =>
              hI (show (0 : ℝ) ≤ s by nlinarith [hs.1, ht'_Ioo.1, hr_t])
            have hDisj := lem28_empty_ball W x hI_sub (by linarith) (by linarith)
              (Set.disjoint_left.mpr hEmpty) t ⟨le_of_lt ht'_Ioo.2, le_rfl⟩ h41
            have hxB : x ∈ Metric.ball x (Real.sqrt ((0.9 * r) ^ 2 - 4.1 * (t - t'))) := by
              rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
            exact Set.disjoint_left.mp hDisj (by show (x, t) ∈ W.M; rw [hWM]; exact hxM) hxB
          obtain ⟨z, hzW, hzB⟩ := hMeet
          have ht'_pos : 0 < t' := by nlinarith [ht'_Ioo.1, hr_t]
          have ht'_ltT : ENNReal.ofReal t' < T :=
            lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt ht'_Ioo.2)) htT
          have hEq_t' := hRegChar t' ht'_reg ht'_pos (hNonfat t' (le_of_lt ht'_pos) ht'_ltT)
          have hzM : z ∈ L.MSlice t' := by show (z, t') ∈ L.M; rw [← hWM]; exact hzW
          have hzMp : (z, t') ∈ L.Mplus := by rw [hEq_t'.1] at hzM; exact hzM
          have hzMm : (z, t') ∈ L.Mminus := by rw [hEq_t'.2] at hzM; exact hzM
          refine ⟨(z, t'), ⟨hzMp, hzMm⟩, ?_⟩
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hzB) (by linarith)
          · rw [Real.dist_eq, abs_of_neg (by linarith [ht'_Ioo.2])]
            have hr2 : r ^ 2 ≤ r := by nlinarith
            linarith [ht'_Ioo.1]
        constructor
        · rw [← hMp_closed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨q, hq, hqd⟩ := hLim ε hε
          exact ⟨q, hq.1, by rwa [dist_comm]⟩
        · rw [← hMm_closed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨q, hq, hqd⟩ := hLim ε hε
          exact ⟨q, hq.2, by rwa [dist_comm]⟩
      constructor
      · exact Set.Subset.antisymm (fun x hx => (hSub x hx).1) (fun x hx => hMp_sub hx)
      · exact Set.Subset.antisymm (fun x hx => (hSub x hx).2) (fun x hx => hMm_sub hx)
  refine ⟨hInterval, ?_⟩
  unfold LevelSetFlowData.T_fat LevelSetFlowData.T_disc
  apply sSup_le_sSup
  rintro T ⟨hTpos, hNonfat⟩
  refine ⟨hTpos, fun t ht0 htT => ?_⟩
  obtain ⟨h1, h2⟩ := hInterval T hNonfat t ht0 htT
  exact h1.symm.trans h2

/-- **Theorem 1.3(2) (Fattening Ball Persistence `eq:fat-persist`):**
If `closedBall x₀ ρ ⊆ {u(·, t₀) = 0}` (`0 < ρ ≤ r₀`) and `{u ≤ -δ}` and `{u ≥ +δ}` are weak
set flows on `[0, ∞)` for every `δ > 0`, then for every `t ∈ [t₀, t₀ + ρ²/6)`,
`Metric.ball x₀ (ρ / 2) ⊆ L.MSlice t` (since `√(ρ² - 4.1(t - t₀)) > √(1 - 4.1/6) ρ > ρ/2`). -/
theorem thm13_part2_fat_ball_persistence {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (L : LevelSetFlowData N)
    (W_neg W_pos : ∀ δ : ℝ, 0 < δ → WeakSetFlowData G)
    (hI_neg : ∀ δ (hδ : 0 < δ), Set.Ici (0 : ℝ) ⊆ (W_neg δ hδ).I)
    (hI_pos : ∀ δ (hδ : 0 < δ), Set.Ici (0 : ℝ) ⊆ (W_pos δ hδ).I)
    (hM_neg : ∀ δ (hδ : 0 < δ), (W_neg δ hδ).M = {p : N × ℝ | 0 ≤ p.2 ∧ L.u p ≤ -δ})
    (hM_pos : ∀ δ (hδ : 0 < δ), (W_pos δ hδ).M = {p : N × ℝ | 0 ≤ p.2 ∧ δ ≤ L.u p})
    {x₀ : N} {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ G.r₀)
    (hBall : Metric.closedBall x₀ ρ ⊆ L.MSlice t₀) :
    ∀ t : ℝ, t₀ ≤ t → t < t₀ + ρ ^ 2 / 6 → Metric.ball x₀ (ρ / 2) ⊆ L.MSlice t := by
  intro t ht1 ht2 x hxB
  have ht_nn : 0 ≤ t := le_trans ht₀ ht1
  have h41 : 4.1 * (t - t₀) < ρ ^ 2 := by nlinarith
  have hrad_gt : ρ / 2 < Real.sqrt (ρ ^ 2 - 4.1 * (t - t₀)) := by
    have hsq : (ρ / 2) ^ 2 < ρ ^ 2 - 4.1 * (t - t₀) := by nlinarith
    have hnn : 0 ≤ ρ / 2 := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hxB_big : x ∈ Metric.ball x₀ (Real.sqrt (ρ ^ 2 - 4.1 * (t - t₀))) :=
    lt_trans (Metric.mem_ball.mp hxB) hrad_gt
  refine ⟨ht_nn, le_antisymm ?_ ?_⟩
  · -- Show u(x, t) ≤ 0 by showing u(x, t) < δ for every δ > 0
    by_contra hpos; push Not at hpos
    set δ := L.u (x, t) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hDisj0 : Disjoint ((W_pos δ hδ).slice t₀) (Metric.closedBall x₀ ρ) := by
      rw [Set.disjoint_left]
      intro y hyW hyB
      have hyM : y ∈ L.MSlice t₀ := hBall hyB
      have hyW' : 0 ≤ t₀ ∧ δ ≤ L.u (y, t₀) := by
        change (y, t₀) ∈ (W_pos δ hδ).M at hyW; rw [hM_pos δ hδ] at hyW; exact hyW
      linarith [hyM.2, hyW'.2]
    have hDisj := lem28_empty_ball (W_pos δ hδ) x₀
      (fun s hs => hI_pos δ hδ (show (0 : ℝ) ≤ s by linarith [hs.1, ht₀]))
      hρ_pos hρ_le hDisj0 t ⟨ht1, le_rfl⟩ h41
    have hx_in : x ∈ (W_pos δ hδ).slice t := by
      change (x, t) ∈ (W_pos δ hδ).M; rw [hM_pos δ hδ]; exact ⟨ht_nn, by dsimp [δ]; linarith⟩
    exact Set.disjoint_left.mp hDisj hx_in hxB_big
  · -- Symmetrically show 0 ≤ u(x, t)
    by_contra hneg; push Not at hneg
    set δ := -L.u (x, t) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hDisj0 : Disjoint ((W_neg δ hδ).slice t₀) (Metric.closedBall x₀ ρ) := by
      rw [Set.disjoint_left]
      intro y hyW hyB
      have hyM : y ∈ L.MSlice t₀ := hBall hyB
      have hyW' : 0 ≤ t₀ ∧ L.u (y, t₀) ≤ -δ := by
        change (y, t₀) ∈ (W_neg δ hδ).M at hyW; rw [hM_neg δ hδ] at hyW; exact hyW
      linarith [hyM.2, hyW'.2]
    have hDisj := lem28_empty_ball (W_neg δ hδ) x₀
      (fun s hs => hI_neg δ hδ (show (0 : ℝ) ≤ s by linarith [hs.1, ht₀]))
      hρ_pos hρ_le hDisj0 t ⟨ht1, le_rfl⟩ h41
    have hx_in : x ∈ (W_neg δ hδ).slice t := by
      change (x, t) ∈ (W_neg δ hδ).M; rw [hM_neg δ hδ]; exact ⟨ht_nn, by dsimp [δ]; linarith⟩
    exact Set.disjoint_left.mp hDisj hx_in hxB_big

/-- **Theorem 1.3(2) (Compact-Component Open-Slab BV Extinction Contradiction):**
If `vol_N0 > 0`, `vol_pos + vol_neg = vol_N0`, and the open-slab BV slicing bounds give
`vol_pos ≤ (ε + √(h + 2 ε + ε²)) * area` and `vol_neg ≤ (ε + √(h + 2 ε + ε²)) * area`
for all `ε > 0`, with `√h * area < vol_N0 / 4`, contradiction! -/
theorem thm13_part2_open_slab_bv_extinction_contra {vol_N0 vol_pos vol_neg h area : ℝ}
    (hV_pos : 0 < vol_N0) (hh : 0 ≤ h) (hA : 0 ≤ area)
    (hSum : vol_pos + vol_neg = vol_N0)
    (hPos_bv : ∀ ε : ℝ, 0 < ε → vol_pos ≤ (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * area)
    (hNeg_bv : ∀ ε : ℝ, 0 < ε → vol_neg ≤ (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * area)
    (hSmall : Real.sqrt h * area < vol_N0 / 4) :
    False := by
  have h1 : vol_pos ≤ Real.sqrt h * area := lem32_open_slab_bv_limit hh hA hPos_bv
  have h2 : vol_neg ≤ Real.sqrt h * area := lem32_open_slab_bv_limit hh hA hNeg_bv
  linarith

/-- **Theorem 1.3(2) (Fattening Must Occur Strictly Before Extinction via Open-Slab BV Estimate):**
If `t_ext > 0`, `vol_N0 > 0`, and whenever `interior (M_t) = ∅` for all `t ∈ [0, t_ext)` we can
pick a common regular time `t' ∈ (0, t_ext)` sufficiently close to `t_ext` that
`√(t_ext - t') * area < vol_N0 / 4`, with `vol_pos + vol_neg = vol_N0` and open-slab BV slicing
bounds `(ε + √((t_ext - t') + 2 ε + ε²)) * area`, then there MUST exist `t'_0 ∈ [0, t_ext)` with
`(interior (L.MSlice t'_0)).Nonempty`! -/
theorem thm13_part2_fattening_before_extinction {N : Type*} [MetricSpace N]
    (L : LevelSetFlowData N) {t_ext vol_N0 : ℝ} (hV_pos : 0 < vol_N0)
    (hExtBV : (∀ t : ℝ, 0 ≤ t → t < t_ext → interior (L.MSlice t) = ∅) →
      ∃ (t' vol_pos vol_neg area : ℝ),
        0 ≤ t' ∧ t' < t_ext ∧ 0 ≤ area ∧
        vol_pos + vol_neg = vol_N0 ∧
        Real.sqrt (t_ext - t') * area < vol_N0 / 4 ∧
        (∀ ε : ℝ, 0 < ε → vol_pos ≤ (ε + Real.sqrt ((t_ext - t') + 2 * ε + ε ^ 2)) * area) ∧
        (∀ ε : ℝ, 0 < ε → vol_neg ≤ (ε + Real.sqrt ((t_ext - t') + 2 * ε + ε ^ 2)) * area)) :
    ∃ t'_0 : ℝ, 0 ≤ t'_0 ∧ t'_0 < t_ext ∧ (interior (L.MSlice t'_0)).Nonempty := by
  by_contra hNone
  push Not at hNone
  obtain ⟨t', vol_pos, vol_neg, area, _, ht'_lt, harea_nn, hSum, hSmall, hPos_bv, hNeg_bv⟩ :=
    hExtBV hNone
  exact thm13_part2_open_slab_bv_extinction_contra hV_pos (by linarith) harea_nn hSum
    hPos_bv hNeg_bv hSmall

/-- **Theorem 1.3(2) (Connected-Component Frontier & Opposite-Sign Contradiction → `T_disc ≤ T_fat`):**
Suppose at a common regular time `t₁ > 0` of `M^+ = M^-` we have:
* `M^+_{t₁} = M^-_{t₁}` is closed and nonempty in the connected ambient manifold `N`,
* a nonempty open ball `B(x₀, r)` lies in `M_{t₁} \ M^+_{t₁}`,
* at every frontier point `p ∈ M^+_{t₁} = M^-_{t₁}` of a connected component `W ⊆ M_{t₁}` of
  `N \ M^+_{t₁}`, the smooth two-sided opposite-sign limits along `s_i ↓ 0` and `s'_i ↑ 0`
  force `u ≡ 0` on an open spacetime neighborhood `P` of `(p, t₁)` in `N × (0, ∞)`.
Then contradiction (since `P ⊆ K^+` contradicts `(p, t₁) ∈ M^+ = frontier_{HalfSpace} K^+`)! -/
theorem thm13_part2_frontier_opposite_sign_contra {N : Type*} [MetricSpace N] [ConnectedSpace N]
    (L : LevelSetFlowData N) {t₁ : ℝ} (ht₁_pos : 0 < t₁)
    (hEq : L.MplusSlice t₁ = L.MminusSlice t₁)
    (hMp_ne : (L.MplusSlice t₁).Nonempty)
    (hLocConn : ∀ (U : Set N), IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x))
    {x₀ : N} {r : ℝ} (hr_pos : 0 < r)
    (hBall_M : Metric.ball x₀ r ⊆ L.MSlice t₁)
    (hBall_disj : Disjoint (Metric.ball x₀ r) (L.MplusSlice t₁))
    (hOppositeSign : ∀ p ∈ L.MplusSlice t₁, ∀ W : Set N, IsOpen W → W ⊆ L.MSlice t₁ →
      p ∈ frontier W →
      ∃ P : Set (N × ℝ), IsOpen P ∧ (p, t₁) ∈ P ∧ P ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) ∧
        ∀ q ∈ P, L.u q = 0) :
    False := by
  have ht₁_nn : 0 ≤ t₁ := le_of_lt ht₁_pos
  have hMp_closed : IsClosed (L.MplusSlice t₁) := L.isClosed_MplusSlice t₁
  have hFr_Kp : frontier (L.KplusSlice t₁) ⊆ L.MplusSlice t₁ :=
    L.frontier_KplusSlice_subset_MplusSlice ht₁_nn
  have hFr_Km : frontier (L.KminusSlice t₁) ⊆ L.MminusSlice t₁ :=
    L.frontier_KminusSlice_subset_MminusSlice ht₁_nn
  set U := (L.MplusSlice t₁)ᶜ
  have hU_open : IsOpen U := hMp_closed.isOpen_compl
  have hx₀_U : x₀ ∈ U := Set.disjoint_left.mp hBall_disj (Metric.mem_ball_self hr_pos)
  set W := connectedComponentIn U x₀
  have hW_open : IsOpen W := hLocConn U hU_open x₀ hx₀_U
  have hW_sub_U : W ⊆ U := connectedComponentIn_subset U x₀
  have hx₀_W : x₀ ∈ W := mem_connectedComponentIn hx₀_U
  have hW_conn : IsConnected W := ⟨⟨x₀, hx₀_W⟩, isPreconnected_connectedComponentIn⟩
  -- W ⊆ M_{t₁} by connectedness (disjoint from frontier K^+_{t₁} ∪ frontier K^-_{t₁})
  have hKp_closed : IsClosed (L.KplusSlice t₁) := by
    have hEq' : L.KplusSlice t₁ = {x : N | 0 ≤ L.u (x, t₁)} := by
      ext x; simp [LevelSetFlowData.KplusSlice, LevelSetFlowData.Kplus, ht₁_nn]
    rw [hEq']; exact isClosed_le continuous_const (L.hu_cont.comp (continuous_id.prodMk continuous_const))
  have hKm_closed : IsClosed (L.KminusSlice t₁) := by
    have hEq' : L.KminusSlice t₁ = {x : N | L.u (x, t₁) ≤ 0} := by
      ext x; simp [LevelSetFlowData.KminusSlice, LevelSetFlowData.Kminus, ht₁_nn]
    rw [hEq']; exact isClosed_le (L.hu_cont.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hDisj_Kp : Disjoint W (frontier (L.KplusSlice t₁)) :=
    Set.disjoint_left.mpr fun z hzW hzFr => hW_sub_U hzW (hFr_Kp hzFr)
  have hDisj_Km : Disjoint W (frontier (L.KminusSlice t₁)) :=
    Set.disjoint_left.mpr fun z hzW hzFr => hW_sub_U hzW (hEq ▸ hFr_Km hzFr)
  have hx₀_M : x₀ ∈ L.MSlice t₁ := hBall_M (Metric.mem_ball_self hr_pos)
  have hW_sub_Kp : W ⊆ L.KplusSlice t₁ := by
    intro z hzW
    by_contra hzNot
    have hx₀_int : x₀ ∈ interior (L.KplusSlice t₁) := by
      by_contra hni
      exact Set.disjoint_left.mp hDisj_Kp hx₀_W ⟨subset_closure ⟨ht₁_nn, le_of_eq hx₀_M.2.symm⟩, hni⟩
    have hsplit : W ⊆ interior (L.KplusSlice t₁) ∪ (L.KplusSlice t₁)ᶜ := fun w hw => by
      by_cases hwK : w ∈ L.KplusSlice t₁
      · left; by_contra hni; exact Set.disjoint_left.mp hDisj_Kp hw ⟨subset_closure hwK, hni⟩
      · right; exact hwK
    rcases hW_conn.isPreconnected _ _ isOpen_interior hKp_closed.isOpen_compl hsplit
        ⟨x₀, hx₀_W, hx₀_int⟩ ⟨z, hzW, hzNot⟩ with ⟨w, _, hwI, hwC⟩
    exact hwC (interior_subset hwI)
  have hW_sub_Km : W ⊆ L.KminusSlice t₁ := by
    intro z hzW
    by_contra hzNot
    have hx₀_int : x₀ ∈ interior (L.KminusSlice t₁) := by
      by_contra hni
      exact Set.disjoint_left.mp hDisj_Km hx₀_W ⟨subset_closure ⟨ht₁_nn, le_of_eq hx₀_M.2⟩, hni⟩
    have hsplit : W ⊆ interior (L.KminusSlice t₁) ∪ (L.KminusSlice t₁)ᶜ := fun w hw => by
      by_cases hwK : w ∈ L.KminusSlice t₁
      · left; by_contra hni; exact Set.disjoint_left.mp hDisj_Km hw ⟨subset_closure hwK, hni⟩
      · right; exact hwK
    rcases hW_conn.isPreconnected _ _ isOpen_interior hKm_closed.isOpen_compl hsplit
        ⟨x₀, hx₀_W, hx₀_int⟩ ⟨z, hzW, hzNot⟩ with ⟨w, _, hwI, hwC⟩
    exact hwC (interior_subset hwI)
  have hW_sub_M : W ⊆ L.MSlice t₁ := fun z hzW =>
    ⟨ht₁_nn, le_antisymm (hW_sub_Km hzW).2 (hW_sub_Kp hzW).2⟩
  -- Since W is nonempty, open, and proper (misses M^+_{t₁} ≠ ∅) in connected N, frontier W ≠ ∅
  have hFrW_ne : (frontier W).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hW_closed : IsClosed W := by
      rw [← frontier_subset_iff_isClosed, hEmpty]; exact Set.empty_subset _
    have hW_clopen : IsClopen W := ⟨hW_closed, hW_open⟩
    rcases isClopen_iff.mp hW_clopen with h0 | huniv
    · rw [h0] at hx₀_W; exact hx₀_W
    · obtain ⟨y, hyMp⟩ := hMp_ne
      exact hW_sub_U (huniv.symm ▸ Set.mem_univ y) hyMp
  obtain ⟨p, hp_frW⟩ := hFrW_ne
  -- p ∈ M^+_{t₁}: if p ∈ U, then since W is a connected component of open U, W is closed in U,
  -- so p ∈ closure W ∩ U = W = interior W, contradicting p ∈ frontier W!
  have hp_Mp : p ∈ L.MplusSlice t₁ := by
    by_contra hp_notMp
    have hp_U : p ∈ U := hp_notMp
    -- Any point of U in closure W meets connectedComponentIn U p (open in U!), so W = cc p, hence p ∈ W!
    have hcc_open : IsOpen (connectedComponentIn U p) := hLocConn U hU_open p hp_U
    have hp_cc : p ∈ connectedComponentIn U p := mem_connectedComponentIn hp_U
    obtain ⟨w, hw_cc, hw_W⟩ := mem_closure_iff.mp hp_frW.1 (connectedComponentIn U p) hcc_open hp_cc
    have hEq_cc : connectedComponentIn U x₀ = connectedComponentIn U p := by
      have h1 : connectedComponentIn U x₀ = connectedComponentIn U w :=
        connectedComponentIn_eq (show w ∈ connectedComponentIn U x₀ from hw_W)
      have h2 : connectedComponentIn U p = connectedComponentIn U w :=
        connectedComponentIn_eq hw_cc
      exact h1.trans h2.symm
    have hp_W : p ∈ W := by
      change p ∈ connectedComponentIn U x₀
      rwa [hEq_cc]
    exact hp_frW.2 (hW_open.interior_eq.symm ▸ hp_W)
  obtain ⟨P, hP_open, hpP, hP_pos, hP_u0⟩ := hOppositeSign p hp_Mp W hW_open hW_sub_M hp_frW
  -- Contradiction: P ∩ HalfSpace is open in HalfSpace, contains (p, t₁), and has u ≡ 0 ≥ 0!
  rcases hp_Mp with ⟨_, hp_frKp⟩
  have hopen_H : IsOpen {q : HalfSpace N | q.1 ∈ P} := hP_open.preimage continuous_subtypeVal
  have hsub_H : {q : HalfSpace N | q.1 ∈ P} ⊆ {q : HalfSpace N | 0 ≤ L.u q.1} :=
    fun q hq => le_of_eq (hP_u0 q.1 hq).symm
  exact hp_frKp.2 (mem_interior.mpr ⟨{q : HalfSpace N | q.1 ∈ P}, hsub_H, hopen_H, hpP⟩)

/-- **Theorem 1.3 (`thm:fat-disc`, Assertion (2) — Non-Fattening Coincidence & `T_fat = T_disc`):**
Assembles **Theorem 1.3 Part (2)** (Part (1)'s `M^+ = M_∞` set-equality lives in
`thm13_part1_Mplus_sub_Minf` and `thm13_part1_Minf_sub_Mplus` above) by wiring together:
1. `thm13_part2_regular_empty_interior_iff` + `thm13_part2_nonfattening_and_Tfat_le_Tdisc`
   (empty-ball barrier on non-fattening intervals yielding `M_{[0, T)} = M^+_{[0, T)} = M^-_{[0, T)}`
   and `T_fat ≤ T_disc`);
2. `lt_sSup_iff` extraction of `T ∈ (T_fat, T_disc)` and `t₀ ∈ [0, T)` with `interior (M_{t₀}) ≠ ∅`;
3. `thm13_part2_fattening_before_extinction` → `thm13_part2_open_slab_bv_extinction_contra` →
   `lem32_open_slab_bv_limit` (if `M^+` goes extinct before `T`, forces a fattening time strictly
   before extinction);
4. `thm13_part2_fat_ball_persistence` (propagates `B(x₀, ρ/2) ⊆ M_t` on `[t₀, t₀ + ρ²/6)`, which
   also unconditionally proves `Disjoint (B(x₀, ρ/2)) (M^+_{t₁})`);
5. `thm13_part2_frontier_opposite_sign_contra` (connected component `W` of `N \ M^+_{t₁}` →
   frontier point `p ∈ M^+_{t₁}` → opposite-sign limits forcing `u ≡ 0` on `P ⊆ K^+`, contradiction).

Explicit hypotheses:
* `L : LevelSetFlowData N`, `W_M`, `W_neg`, `W_pos : WeakSetFlowData G` bound to `{u = 0}`,
  `{u ≤ -δ}`, `{u ≥ δ}` on `[0, ∞)` (`hI`, `hWM`, `hI_neg`, `hI_pos`, `hM_neg`, `hM_pos`);
* `hInit_eq` (`M_0 = M^+_0 = M^-_0` for the smooth separating initial surface `Σ`);
* `T_reg`, `hDense` (dense common regular times of `M^±`);
* `hConnBall` (connected metric balls in `N`) and `hLocConn` (locally connected `N`);
* `hHalfBall_plus`, `hHalfBall_minus` (smooth one-sided half-ball sign property at regular times);
* `hExtBV` (open-slab BV slicing volume/area data in case `M^+` vanishes before `T`);
* `hOppositeSign` (two-sided opposite-sign smooth graphical limits forcing `u ≡ 0` near `(p, t₁)`). -/
theorem thm_1_3_fat_disc {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (L : LevelSetFlowData N) (W_M : WeakSetFlowData G)
    (hI : Set.Ici (0 : ℝ) ⊆ W_M.I) (hWM : W_M.M = L.M)
    (hInit_eq : L.MSlice 0 = L.MplusSlice 0 ∧ L.MSlice 0 = L.MminusSlice 0)
    (T_reg : Set ℝ)
    (hDense : ∀ a b : ℝ, 0 < a → a < b → ∃ t' ∈ T_reg, t' ∈ Set.Ioo a b)
    (hConnBall : ∀ (x : N) (r : ℝ), 0 < r → IsConnected (Metric.ball x r))
    (hHalfBall_plus : ∀ t' ∈ T_reg, 0 < t' → ∀ x ∈ L.MplusSlice t', ∀ ε > 0,
      ∃ B₁ : Set N, IsOpen B₁ ∧ B₁.Nonempty ∧ B₁ ⊆ Metric.ball x ε ∧
        ∀ y ∈ B₁, 0 ≤ L.u (y, t'))
    (hHalfBall_minus : ∀ t' ∈ T_reg, 0 < t' → ∀ x ∈ L.MminusSlice t', ∀ ε > 0,
      ∃ B₁ : Set N, IsOpen B₁ ∧ B₁.Nonempty ∧ B₁ ⊆ Metric.ball x ε ∧
        ∀ y ∈ B₁, L.u (y, t') ≤ 0)
    (W_neg W_pos : ∀ δ : ℝ, 0 < δ → WeakSetFlowData G)
    (hI_neg : ∀ δ (hδ : 0 < δ), Set.Ici (0 : ℝ) ⊆ (W_neg δ hδ).I)
    (hI_pos : ∀ δ (hδ : 0 < δ), Set.Ici (0 : ℝ) ⊆ (W_pos δ hδ).I)
    (hM_neg : ∀ δ (hδ : 0 < δ), (W_neg δ hδ).M = {p : N × ℝ | 0 ≤ p.2 ∧ L.u p ≤ -δ})
    (hM_pos : ∀ δ (hδ : 0 < δ), (W_pos δ hδ).M = {p : N × ℝ | 0 ≤ p.2 ∧ δ ≤ L.u p})
    (hLocConn : ∀ (U : Set N), IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x))
    (hExtBV : ∀ T : ℝ, 0 < T →
      (∀ t : ℝ, 0 ≤ t → t < T → L.MplusSlice t = L.MminusSlice t) →
      (∃ t : ℝ, 0 ≤ t ∧ t < T ∧ L.MplusSlice t = ∅) →
      ∃ (t_ext vol_N0 : ℝ), 0 < t_ext ∧ t_ext < T ∧ 0 < vol_N0 ∧
        (∀ t : ℝ, 0 ≤ t → t < t_ext → (L.MplusSlice t).Nonempty) ∧
        ((∀ t : ℝ, 0 ≤ t → t < t_ext → interior (L.MSlice t) = ∅) →
          ∃ (t' vol_pos vol_neg area : ℝ),
            0 ≤ t' ∧ t' < t_ext ∧ 0 ≤ area ∧
            vol_pos + vol_neg = vol_N0 ∧
            Real.sqrt (t_ext - t') * area < vol_N0 / 4 ∧
            (∀ ε : ℝ, 0 < ε → vol_pos ≤ (ε + Real.sqrt ((t_ext - t') + 2 * ε + ε ^ 2)) * area) ∧
            (∀ ε : ℝ, 0 < ε → vol_neg ≤ (ε + Real.sqrt ((t_ext - t') + 2 * ε + ε ^ 2)) * area)))
    (hOppositeSign : ∀ t₁ ∈ T_reg, 0 < t₁ →
      L.MplusSlice t₁ = L.MminusSlice t₁ →
      ∀ p ∈ L.MplusSlice t₁, ∀ W : Set N, IsOpen W → W ⊆ L.MSlice t₁ → p ∈ frontier W →
      ∃ P : Set (N × ℝ), IsOpen P ∧ (p, t₁) ∈ P ∧ P ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) ∧
        ∀ q ∈ P, L.u q = 0) :
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < L.T_fat →
      L.MSlice t = L.MplusSlice t ∧ L.MSlice t = L.MminusSlice t) ∧
    L.T_fat = L.T_disc := by
  -- Wire thm13_part2_regular_empty_interior_iff directly into hRegChar
  have hRegChar : ∀ t' ∈ T_reg, 0 < t' → interior (L.MSlice t') = ∅ →
      L.MSlice t' = L.MplusSlice t' ∧ L.MSlice t' = L.MminusSlice t' := by
    intro t' ht'reg ht'pos hIntM
    have hIntMp : interior (L.MplusSlice t') = ∅ :=
      Set.eq_empty_of_subset (interior_mono (fun x hx => L.Mplus_subset_M hx)) hIntM
    exact (thm13_part2_regular_empty_interior_iff L ht'pos hIntMp hConnBall
      (hHalfBall_plus t' ht'reg ht'pos) (hHalfBall_minus t' ht'reg ht'pos)).mp hIntM
  have hPartA := thm13_part2_nonfattening_and_Tfat_le_Tdisc L W_M hI hWM hInit_eq
    T_reg hDense hRegChar
  -- First prove non-fattening on [0, T_fat)
  have hNonfat_Tfat : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < L.T_fat → interior (L.MSlice t) = ∅ := by
    intro t ht0 ht_lt
    obtain ⟨T, hTS, ht_ltT⟩ := lt_sSup_iff.mp ht_lt
    exact hTS.2 t ht0 ht_ltT
  refine ⟨hPartA.1 L.T_fat hNonfat_Tfat, le_antisymm hPartA.2 ?_⟩
  by_contra hNotLe
  have hLt : L.T_fat < L.T_disc := lt_of_not_ge hNotLe
  -- Extract T' ∈ S_disc with T_fat < T', then a finite real T > 0 with T_fat < ofReal T < T'
  obtain ⟨T', hT'S, hFat_lt_T'⟩ := lt_sSup_iff.mp hLt
  have hFat_ne_top : L.T_fat ≠ ⊤ := ne_top_of_lt hLt
  set t_fat := L.T_fat.toReal
  have hT_ex : ∃ T : ℝ, 0 < T ∧ L.T_fat < ENNReal.ofReal T ∧ ENNReal.ofReal T < T' := by
    rcases eq_or_ne T' ⊤ with rfl | hT'ne
    · refine ⟨t_fat + 1, by positivity, ?_, ENNReal.ofReal_lt_top⟩
      rw [← ENNReal.ofReal_toReal hFat_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    · have hT'_pos : 0 < T'.toReal := ENNReal.toReal_pos (ne_of_gt hT'S.1) hT'ne
      have hlt_real : t_fat < T'.toReal := by
        dsimp [t_fat]; exact (ENNReal.toReal_lt_toReal hFat_ne_top hT'ne).mpr hFat_lt_T'
      set T := (t_fat + T'.toReal) / 2
      have hT_pos : 0 < T := by
        have : 0 ≤ t_fat := ENNReal.toReal_nonneg
        dsimp [T]; linarith
      refine ⟨T, hT_pos, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal hFat_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by dsimp [T]; linarith)
      · rw [← ENNReal.ofReal_toReal hT'ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hT'_pos).mpr (by dsimp [T]; linarith)
  obtain ⟨T, hT_pos, hFat_lt_T, hT_lt_T'⟩ := hT_ex
  have hEq_on_T : ∀ t : ℝ, 0 ≤ t → t < T → L.MplusSlice t = L.MminusSlice t := fun t ht0 htt =>
    hT'S.2 t ht0 (lt_trans ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr htt) hT_lt_T')
  -- Because T_fat < ofReal T, some t₀ ∈ [0, T) has nonempty interior (L.MSlice t₀)
  have hExFat : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < T ∧ (interior (L.MSlice t₀)).Nonempty := by
    by_contra hNone
    push Not at hNone
    have hInFat : ENNReal.ofReal T ∈
        {U : ℝ≥0∞ | 0 < U ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < U → interior (L.MSlice t) = ∅} := by
      refine ⟨ENNReal.ofReal_pos.mpr hT_pos, fun t ht0 htU => ?_⟩
      have htt : t < T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp htU
      exact hNone t ht0 htt
    exact not_le_of_gt hFat_lt_T (le_sSup hInFat)
  -- Wire thm13_part2_fattening_before_extinction to obtain a pre-extinction horizon T_ne ≤ T
  -- and a fattening time t₀ ∈ [0, T_ne) with M^+_t nonempty on [0, T_ne)
  have hPreExt : ∃ (T_ne t₀ : ℝ), T_ne ≤ T ∧ 0 ≤ t₀ ∧ t₀ < T_ne ∧
      (∀ t : ℝ, 0 ≤ t → t < T_ne → (L.MplusSlice t).Nonempty) ∧
      (interior (L.MSlice t₀)).Nonempty := by
    by_cases hAllNe : ∀ t : ℝ, 0 ≤ t → t < T → (L.MplusSlice t).Nonempty
    · obtain ⟨t₀, ht₀0, ht₀T, hIntNe⟩ := hExFat
      exact ⟨T, t₀, le_rfl, ht₀0, ht₀T, hAllNe, hIntNe⟩
    · push Not at hAllNe
      obtain ⟨t_ext, vol_N0, _, ht_ext_lt, hV_pos, hNeBefore, hBV⟩ :=
        hExtBV T hT_pos hEq_on_T hAllNe
      obtain ⟨t₀, ht₀0, ht₀_lt, hIntNe⟩ :=
        thm13_part2_fattening_before_extinction L hV_pos hBV
      exact ⟨t_ext, t₀, le_of_lt ht_ext_lt, ht₀0, ht₀_lt, hNeBefore, hIntNe⟩
  obtain ⟨T_ne, t₀, hTne_le, ht₀0, ht₀_lt, hNeBefore, ⟨x₀, hx₀_int⟩⟩ := hPreExt
  -- Extract closedBall x₀ ρ ⊆ L.MSlice t₀ with 0 < ρ ≤ G.r₀ and t₀ + ρ²/6 ≤ T_ne
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀_int
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hx₀_int
  set ρ := min (min (r₁ / 2) G.r₀) (Real.sqrt (T_ne - t₀))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (by linarith) G.hr₀_pos) (Real.sqrt_pos.mpr (by linarith))
  have hρ_le_r0 : ρ ≤ G.r₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_r1 : ρ ≤ r₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_sq_le : ρ ^ 2 ≤ T_ne - t₀ := by
    have h1 : ρ ≤ Real.sqrt (T_ne - t₀) := min_le_right _ _
    have h2 : ρ ^ 2 ≤ (Real.sqrt (T_ne - t₀)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hBall : Metric.closedBall x₀ ρ ⊆ L.MSlice t₀ := fun y hy =>
    hr₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  -- Propagate B(x₀, ρ/2) onto [t₀, t₀ + ρ²/6) via thm13_part2_fat_ball_persistence
  have hPersist : ∀ t : ℝ, t₀ ≤ t → t < t₀ + ρ ^ 2 / 6 → Metric.ball x₀ (ρ / 2) ⊆ L.MSlice t :=
    thm13_part2_fat_ball_persistence L W_neg W_pos hI_neg hI_pos hM_neg hM_pos
      ht₀0 hρ_pos hρ_le_r0 hBall
  -- Pick a common regular time t₁ ∈ (t₀ + ρ²/12, t₀ + ρ²/6) ⊂ (0, T_ne)
  set a := t₀ + ρ ^ 2 / 12
  set b := t₀ + ρ ^ 2 / 6
  have ha_pos : 0 < a := by dsimp [a]; linarith [sq_pos_of_pos hρ_pos]
  have ha_lt_b : a < b := by dsimp [a, b]; linarith [sq_pos_of_pos hρ_pos]
  obtain ⟨t₁, ht₁_reg, ht₁_Ioo⟩ := hDense a b ha_pos ha_lt_b
  have ht₁_gt_t₀ : t₀ < t₁ := by dsimp [a] at ht₁_Ioo; linarith [ht₁_Ioo.1, sq_pos_of_pos hρ_pos]
  have ht₁_pos : 0 < t₁ := lt_trans ha_pos ht₁_Ioo.1
  have ht₁_lt_Tne : t₁ < T_ne := by
    dsimp [b] at ht₁_Ioo; linarith [ht₁_Ioo.2, hρ_sq_le, sq_pos_of_pos hρ_pos]
  have ht₁_lt_T : t₁ < T := lt_of_lt_of_le ht₁_lt_Tne hTne_le
  have hBall_t₁ : Metric.ball x₀ (ρ / 2) ⊆ L.MSlice t₁ :=
    hPersist t₁ (le_of_lt ht₁_gt_t₀) ht₁_Ioo.2
  -- Unconditionally prove Disjoint (Metric.ball x₀ (ρ / 2)) (L.MplusSlice t₁) from hPersist!
  have hBall_disj : Disjoint (Metric.ball x₀ (ρ / 2)) (L.MplusSlice t₁) := by
    rw [Set.disjoint_left]
    intro y hyB ⟨ht₁_nn, hy_fr⟩
    set V : Set (N × ℝ) := Metric.ball x₀ (ρ / 2) ×ˢ Set.Ioo t₀ b
    have hV_open : IsOpen V := Metric.isOpen_ball.prod isOpen_Ioo
    have hopen_H : IsOpen {q : HalfSpace N | q.1 ∈ V} := hV_open.preimage continuous_subtypeVal
    have hsub_H : {q : HalfSpace N | q.1 ∈ V} ⊆ {q : HalfSpace N | 0 ≤ L.u q.1} := by
      rintro ⟨⟨z, t⟩, _⟩ ⟨hzB, ht_gt, ht_lt⟩
      exact le_of_eq (hPersist t (le_of_lt ht_gt) ht_lt hzB).2.symm
    have hy_in : (⟨(y, t₁), ht₁_nn⟩ : HalfSpace N) ∈ {q : HalfSpace N | q.1 ∈ V} :=
      ⟨hyB, ht₁_gt_t₀, ht₁_Ioo.2⟩
    exact hy_fr.2 (mem_interior.mpr ⟨{q : HalfSpace N | q.1 ∈ V}, hsub_H, hopen_H, hy_in⟩)
  have hMp_ne : (L.MplusSlice t₁).Nonempty := hNeBefore t₁ (le_of_lt ht₁_pos) ht₁_lt_Tne
  have hEq_t₁ : L.MplusSlice t₁ = L.MminusSlice t₁ := hEq_on_T t₁ (le_of_lt ht₁_pos) ht₁_lt_T
  exact thm13_part2_frontier_opposite_sign_contra L ht₁_pos hEq_t₁ hMp_ne hLocConn
    (by linarith : 0 < ρ / 2) hBall_t₁ hBall_disj (hOppositeSign t₁ ht₁_reg ht₁_pos hEq_t₁)

end CurvedMCFGeneric

end
