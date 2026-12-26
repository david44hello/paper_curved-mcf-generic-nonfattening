module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import CurvedMCFGeneric.Sec3CyclicAnd4DKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Concrete Non-Empty Witnesses & Consistency Checks

Verifies non-vacuity and joint consistency of all core definitions, curved 4D supersolution
and paraboloid barriers, separating level-set flows, normal foliations, and typed external
interfaces:
1. `flatR3Geom` and saturated curved `posK0Geom` (`K₀ = 1/100, r₀ = 1`).
2. Concrete shrinking round 2-sphere `shrinkingSphereLevelSet` (`u(x, t) = 1 - 4 t - ‖x‖²`)
   and nested normal foliation `shrinkingSphereFoliation`:
   * Proves unconditionally `interior (MSlice t) = ∅` for every `t ≥ 0`, hence `T_fat = ⊤`.
   * Proves unconditionally `MplusSlice t = MminusSlice t = MSlice t` for every `t ≥ 0`,
     hence `T_disc = ⊤` and `T_fat = T_disc`.
3. Concrete `K₀ = 1/100 > 0` saturated curved `SurfaceFrame4D` witness firing
   `lem32_4d_pointwise_supersol` and `lem32_paraboloid_div_neg`.
4. Concrete non-vacuous consistency witnesses for `BrendleGenusZeroInput`,
   `CHH22EntropyGapInput`, `CCMS24bDensityDropInput`, and `HW20LocalizedAvoidanceInput`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open Real Set Metric
open scoped RealInnerProductSpace ENNReal

/-! ## 1. Concrete Bounded-Geometry Witnesses (`K₀ = 0` and Saturated `K₀ = 1/100`) -/

/-- Flat Euclidean `ℝ³` (`E3`) with `K ≡ 0`, `r_inj = ⊤`, `r₀ = 1`. -/
def flatR3Geom : BoundedGeomData E3 where
  r_inj := ⊤
  hr_inj_pos := WithTop.coe_lt_top (0 : ℝ)
  K := fun _ => 0
  hK_nonneg := fun _ => le_rfl
  r₀ := 1
  hr₀_pos := zero_lt_one
  hr₀_inj := le_top
  hr₀_curv := by norm_num

/-- Saturated positive-curvature parameters `K₀ = 1/100`, `r₀ = 1`, `r_inj = 4` on `E3`. -/
def posK0Geom : BoundedGeomData E3 where
  r_inj := (4 : ℝ)
  hr_inj_pos := by exact_mod_cast (by norm_num : (0 : ℝ) < 4)
  K := fun _ => 1 / 100
  hK_nonneg := fun _ => by norm_num
  r₀ := 1
  hr₀_pos := zero_lt_one
  hr₀_inj := by exact_mod_cast (by norm_num : (4 * 1 : ℝ) ≤ 4)
  hr₀_curv := by norm_num

/-! ## 2. Concrete Shrinking Round 2-Sphere Level-Set Flow & Normal Foliation -/

/-- Exact level-set MCF of the unit 2-sphere in `ℝ³`: `u(x, t) = 1 - 4 t - ‖x‖²`. -/
def shrinkingSphereLevelSet : LevelSetFlowData E3 where
  u := fun p => 1 - 4 * p.2 - ‖p.1‖ ^ 2
  hu_cont := by fun_prop

/-- Exact smooth nested normal foliation of concentric 2-spheres: `u(x, t) = 1 - 4 t - ‖x‖²`,
`ε₀ = 1/2` (so `Σ_s = {‖x‖² = 1 + s}` for `s ∈ [-1/2, 1/2]`). -/
def shrinkingSphereFoliation : NormalFoliationData E3 where
  u := fun p => 1 - 4 * p.2 - ‖p.1‖ ^ 2
  hu_cont := by fun_prop
  ε₀ := 1 / 2
  hε₀_pos := by norm_num

/-- Every time-slice of the shrinking sphere level-set flow has empty spatial interior in `ℝ³`. -/
theorem witness_shrinkingSphere_empty_interior (t : ℝ) (_ht : 0 ≤ t) :
    interior (shrinkingSphereLevelSet.MSlice t) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε_pos, hball⟩ := hx
  -- Perturb x radially by δ • e₀ with δ = ε / 2 > 0
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hxM : x ∈ shrinkingSphereLevelSet.MSlice t := hball (Metric.mem_ball_self hε_pos)
  have hx_eq : 1 - 4 * t - ‖x‖ ^ 2 = 0 := hxM.2
  -- Either ‖x + (ε/2) e0‖ ≠ ‖x‖ or ‖x - (ε/2) e0‖ ≠ ‖x‖ (by parallelogram law!)
  set v : E3 := (ε / 2) • e0
  have hv_norm : ‖v‖ = ε / 2 := by
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hp_mem : x + v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
  have hm_mem : x - v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith
  have hp_eq : 1 - 4 * t - ‖x + v‖ ^ 2 = 0 := (hball hp_mem).2
  have hm_eq : 1 - 4 * t - ‖x - v‖ ^ 2 = 0 := (hball hm_mem).2
  have hpara : ‖x + v‖ ^ 2 + ‖x - v‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hv_pos : 0 < ‖v‖ ^ 2 := by rw [hv_norm]; positivity
  linarith

/-- Concrete non-fattening witness: `shrinkingSphereLevelSet.T_fat = ⊤`. -/
theorem witness_shrinkingSphere_Tfat_top :
    shrinkingSphereLevelSet.T_fat = ⊤ := by
  unfold LevelSetFlowData.T_fat
  rw [eq_top_iff]
  apply le_sSup
  exact ⟨ENNReal.zero_lt_top, fun t ht _ => witness_shrinkingSphere_empty_interior t ht⟩

/-- Concrete outermost/innermost equality witness: at every `t ≥ 0`,
`MplusSlice t = MSlice t` and `MminusSlice t = MSlice t` for the shrinking 2-sphere! -/
theorem witness_shrinkingSphere_Mplus_eq_Mminus (t : ℝ) (ht : 0 ≤ t) :
    shrinkingSphereLevelSet.MplusSlice t = shrinkingSphereLevelSet.MminusSlice t := by
  -- Show both equal MSlice t
  have hplus : shrinkingSphereLevelSet.MplusSlice t = shrinkingSphereLevelSet.MSlice t := by
    ext x
    constructor
    · rintro ⟨hnn, hfr⟩
      have hcl : IsClosed {q : HalfSpace E3 | 0 ≤ shrinkingSphereLevelSet.u q.1} :=
        isClosed_le continuous_const (shrinkingSphereLevelSet.hu_cont.comp continuous_subtypeVal)
      have hge : 0 ≤ shrinkingSphereLevelSet.u (x, t) := by
        have hmem : (⟨(x, t), hnn⟩ : HalfSpace E3) ∈ {q : HalfSpace E3 | 0 ≤ shrinkingSphereLevelSet.u q.1} := by
          rw [← hcl.closure_eq]; exact hfr.1
        exact hmem
      refine ⟨hnn, le_antisymm ?_ hge⟩
      by_contra hpos
      push Not at hpos
      have hopen : IsOpen {q : HalfSpace E3 | 0 < shrinkingSphereLevelSet.u q.1} :=
        isOpen_lt continuous_const (shrinkingSphereLevelSet.hu_cont.comp continuous_subtypeVal)
      have hint : (⟨(x, t), hnn⟩ : HalfSpace E3) ∈
          interior {q : HalfSpace E3 | 0 ≤ shrinkingSphereLevelSet.u q.1} :=
        mem_interior.mpr ⟨{q : HalfSpace E3 | 0 < shrinkingSphereLevelSet.u q.1},
          fun q hq => show (0 : ℝ) ≤ shrinkingSphereLevelSet.u q.1 from le_of_lt hq,
          hopen, hpos⟩
      exact hfr.2 hint
    · intro ⟨hnn, hu0⟩
      refine ⟨hnn, subset_closure (show (0 : ℝ) ≤ shrinkingSphereLevelSet.u (x, t) by linarith), ?_⟩
      intro hint
      -- In any open neighborhood of (x, t) in HalfSpace E3, increase t by δ > 0 to get u < 0!
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨ε, hε_pos, hball⟩ := hint
      let q : HalfSpace E3 := ⟨(x, t + ε / 2), by linarith⟩
      have hq_mem : q ∈ Metric.ball (⟨(x, t), hnn⟩ : HalfSpace E3) ε := by
        change dist (x, t + ε / 2) (x, t) < ε
        rw [Prod.dist_eq, dist_self, max_lt_iff]
        refine ⟨hε_pos, ?_⟩
        rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hq_ge : 0 ≤ shrinkingSphereLevelSet.u q.1 := hball hq_mem
      dsimp [shrinkingSphereLevelSet, q] at hq_ge hu0
      linarith
  have hminus : shrinkingSphereLevelSet.MminusSlice t = shrinkingSphereLevelSet.MSlice t := by
    ext x
    constructor
    · rintro ⟨hnn, hfr⟩
      have hcl : IsClosed {q : HalfSpace E3 | shrinkingSphereLevelSet.u q.1 ≤ 0} :=
        isClosed_le (shrinkingSphereLevelSet.hu_cont.comp continuous_subtypeVal) continuous_const
      have hle : shrinkingSphereLevelSet.u (x, t) ≤ 0 := by
        have hmem : (⟨(x, t), hnn⟩ : HalfSpace E3) ∈ {q : HalfSpace E3 | shrinkingSphereLevelSet.u q.1 ≤ 0} := by
          rw [← hcl.closure_eq]; exact hfr.1
        exact hmem
      refine ⟨hnn, le_antisymm hle ?_⟩
      by_contra hneg
      push Not at hneg
      have hopen : IsOpen {q : HalfSpace E3 | shrinkingSphereLevelSet.u q.1 < 0} :=
        isOpen_lt (shrinkingSphereLevelSet.hu_cont.comp continuous_subtypeVal) continuous_const
      have hint : (⟨(x, t), hnn⟩ : HalfSpace E3) ∈
          interior {q : HalfSpace E3 | shrinkingSphereLevelSet.u q.1 ≤ 0} :=
        mem_interior.mpr ⟨{q : HalfSpace E3 | shrinkingSphereLevelSet.u q.1 < 0},
          fun q hq => show shrinkingSphereLevelSet.u q.1 ≤ 0 from le_of_lt hq,
          hopen, hneg⟩
      exact hfr.2 hint
    · intro ⟨hnn, hu0⟩
      refine ⟨hnn, subset_closure (show shrinkingSphereLevelSet.u (x, t) ≤ 0 by linarith), ?_⟩
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨ε, hε_pos, hball⟩ := hint
      -- Case t > 0: decrease t by min(t, ε/2) to get u > 0;
      -- Case t = 0: ‖x‖² = 1 > 0, shrink x radially by (1 - δ) to get u > 0!
      by_cases ht0 : 0 < t
      · set δ := min t (ε / 2)
        have hδ_pos : 0 < δ := lt_min ht0 (by linarith)
        let q : HalfSpace E3 := ⟨(x, t - δ), by linarith [min_le_left t (ε / 2)]⟩
        have hq_mem : q ∈ Metric.ball (⟨(x, t), hnn⟩ : HalfSpace E3) ε := by
          change dist (x, t - δ) (x, t) < ε
          rw [Prod.dist_eq, dist_self, max_lt_iff]
          refine ⟨hε_pos, ?_⟩
          rw [Real.dist_eq, show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos]
          linarith [min_le_right t (ε / 2)]
        have hq_le : shrinkingSphereLevelSet.u q.1 ≤ 0 := hball hq_mem
        dsimp [shrinkingSphereLevelSet, q] at hq_le hu0
        linarith
      · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) ht
        subst hteq
        have hx_norm1 : ‖x‖ ^ 2 = 1 := by dsimp [shrinkingSphereLevelSet] at hu0; linarith
        have hx_norm : ‖x‖ = 1 := by
          nlinarith [norm_nonneg x]
        set δ := min (1 / 2 : ℝ) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
        let q : HalfSpace E3 := ⟨((1 - δ) • x, 0), le_rfl⟩
        have hq_mem : q ∈ Metric.ball (⟨(x, 0), hnn⟩ : HalfSpace E3) ε := by
          change dist ((1 - δ) • x, (0 : ℝ)) (x, 0) < ε
          rw [Prod.dist_eq, dist_self, max_lt_iff]
          refine ⟨?_, hε_pos⟩
          rw [dist_eq_norm, show (1 - δ) • x - x = (-δ) • x by module, norm_smul, hx_norm,
            mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
          linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
        have hq_le : shrinkingSphereLevelSet.u q.1 ≤ 0 := hball hq_mem
        dsimp [shrinkingSphereLevelSet, q] at hq_le
        rw [norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hq_le
        nlinarith
  rw [hplus, hminus]

/-- Concrete witness of `T_fat = T_disc = ⊤` on the shrinking round 2-sphere. -/
theorem witness_shrinkingSphere_Tfat_eq_Tdisc :
    shrinkingSphereLevelSet.T_fat = shrinkingSphereLevelSet.T_disc ∧
    shrinkingSphereLevelSet.T_disc = ⊤ := by
  have hdisc : shrinkingSphereLevelSet.T_disc = ⊤ := by
    unfold LevelSetFlowData.T_disc
    rw [eq_top_iff]
    apply le_sSup
    exact ⟨ENNReal.zero_lt_top, fun t ht _ => witness_shrinkingSphere_Mplus_eq_Mminus t ht⟩
  exact ⟨witness_shrinkingSphere_Tfat_top.trans hdisc.symm, hdisc⟩

/-! ## 3. Concrete Saturated `K₀ = 1/100` 4D Frame & Paraboloid Barrier Witness -/

/-- Concrete `SurfaceFrame4D` at saturated curvature `K₀ = 1/100`, `r₀ = 1`, `r = 1/2`, `u = 1`,
with lower-saturated Hessian `(2 - K₀ r²) ‖v_h‖²`. -/
def saturatedCurvedFrame4D : SurfaceFrame4D (1 / 100) 1 (1 / 2) 1 where
  e₁ := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  e₂ := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  e₃ := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  n := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  he₁ := by simp
  he₂ := by simp
  he₃ := by simp
  hn := by simp
  he₁₂ := by simp [EuclideanSpace.inner_single_left]
  he₁₃ := by simp [EuclideanSpace.inner_single_left]
  he₂₃ := by simp [EuclideanSpace.inner_single_left]
  he₁n := by simp [EuclideanSpace.inner_single_left]
  he₂n := by simp [EuclideanSpace.inner_single_left]
  he₃n := by simp [EuclideanSpace.inner_single_left]
  radDir := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hradDir := by simp
  hradDir_horiz := by simp [eVertical4D, EuclideanSpace.inner_single_left]
  H := (-2 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hH₁ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hH₂ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hH₃ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hess_r2_horiz := fun v =>
    (2 - (1 / 100 : ℝ) * (1 / 2) ^ 2) * ‖v - (inner ℝ v eVertical4D) • eVertical4D‖ ^ 2
  hess_r2_comp := fun v => by
    constructor
    · exact le_rfl
    · nlinarith [sq_nonneg ‖v - (inner ℝ v eVertical4D) • eVertical4D‖]
  hess_r2_trace_eq := by
    have h0 : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h1 : ‖(EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h2 : ‖(EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h3 : ‖(EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 0 := by
      simp [eVertical4D]
    rw [h0, h1, h2, h3]
    norm_num

/-- Concrete firing of both `lem32_4d_pointwise_supersol` and `lem32_paraboloid_div_neg`
at saturated positive curvature `K₀ = 1/100`. -/
theorem witness_4d_supersol_and_paraboloid :
    0 ≤ boxStar4D saturatedCurvedFrame4D (1 / 4) ∧
    paraboloidDiv 6.02 (1 / 2) 1 (1 / 10) < 0 := by
  exact ⟨(lem32_4d_pointwise_supersol saturatedCurvedFrame4D (by norm_num) (by norm_num)
      (by norm_num)).2,
    (lem32_paraboloid_div_neg (by norm_num) (by norm_num)).2⟩

/-- Concrete `SurfaceFrame4D` at saturated positive curvature `K₀ = 1/100`, `r₀ = 1`, `r = 1/2`,
`u = 1/2`, with **upper-saturated** Hessian `(2 + K₀ r²) ‖v_h‖²` (testing both endpoints of
Hessian comparison `2 - K₀ r² ≤ Hess(r²) ≤ 2 + K₀ r²`). -/
def upperSaturatedCurvedFrame4D : SurfaceFrame4D (1 / 100) 1 (1 / 2) (1 / 2) where
  e₁ := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  e₂ := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  e₃ := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  n := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  he₁ := by simp
  he₂ := by simp
  he₃ := by simp
  hn := by simp
  he₁₂ := by simp [EuclideanSpace.inner_single_left]
  he₁₃ := by simp [EuclideanSpace.inner_single_left]
  he₂₃ := by simp [EuclideanSpace.inner_single_left]
  he₁n := by simp [EuclideanSpace.inner_single_left]
  he₂n := by simp [EuclideanSpace.inner_single_left]
  he₃n := by simp [EuclideanSpace.inner_single_left]
  radDir := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hradDir := by simp
  hradDir_horiz := by simp [eVertical4D, EuclideanSpace.inner_single_left]
  H := (-2 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hH₁ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hH₂ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hH₃ := by simp [inner_smul_left, EuclideanSpace.inner_single_left]
  hess_r2_horiz := fun v =>
    (2 + (1 / 100 : ℝ) * (1 / 2) ^ 2) * ‖v - (inner ℝ v eVertical4D) • eVertical4D‖ ^ 2
  hess_r2_comp := fun v => by
    constructor
    · nlinarith [sq_nonneg ‖v - (inner ℝ v eVertical4D) • eVertical4D‖]
    · exact le_rfl
  hess_r2_trace_eq := by
    have h0 : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h1 : ‖(EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h2 : ‖(EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 1 := by
      simp [eVertical4D, EuclideanSpace.inner_single_left]
    have h3 : ‖(EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) -
        (inner ℝ (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) eVertical4D) • eVertical4D‖ = 0 := by
      simp [eVertical4D]
    rw [h0, h1, h2, h3]
    norm_num

/-- Concrete firing of `lem32_4d_pointwise_supersol` on BOTH lower- and upper-saturated
`K₀ = 1/100` curved 4D frames, plus `lem32_4d_cutoff_exp_tail` at `r = 1/2, ρ = 1, τ = 1/4`. -/
theorem witness_4d_both_saturated_boundaries :
    0 ≤ boxStar4D saturatedCurvedFrame4D (1 / 4) ∧
    0 ≤ boxStar4D upperSaturatedCurvedFrame4D (1 / 4) ∧
    (15200 / (1 : ℝ) ^ 2 + 60 / (1 / 4 : ℝ)) * wKernel4D (1 / 100) (1 / 2) (1 / 2) (1 / 4) ≤
      (455000 * Real.exp 1) * (1 : ℝ)⁻¹ ^ 3 * ((1 : ℝ) ^ 2 / (25 * (1 / 4 : ℝ) ^ 2)) *
        Real.exp (-((1 : ℝ) ^ 2) / (25 * (1 / 4 : ℝ))) := by
  exact ⟨(lem32_4d_pointwise_supersol saturatedCurvedFrame4D (by norm_num) (by norm_num)
      (by norm_num)).2,
    (lem32_4d_pointwise_supersol upperSaturatedCurvedFrame4D (by norm_num) (by norm_num)
      (by norm_num)).2,
    lem32_4d_cutoff_exp_tail (r₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))⟩

/-! ## 3b. Concrete Shrinking Round 2-Sphere `WeakSetFlowData` Witness -/

/-- Helper lemma: sphere-sweep avoidance for the shrinking round 2-sphere `‖x‖² = 1 - 4 t` in `ℝ³`. -/
lemma shrinkingSphere_sphere_sweep_avoidance (pCenter : E3) (r_lo r_hi : ℝ)
    (hr_lo : 0 < r_lo) (_hlt : r_lo < r_hi) (_hr_hi : r_hi ≤ flatR3Geom.r₀) :
    ∃ δ₀ > 0, ∀ (q : E3) (s₀ δ ρ_min ρ_max : ℝ),
      r_lo ≤ ρ_min → ρ_min < ρ_max → ρ_max ≤ r_hi →
      0 < δ → δ ≤ δ₀ → 4.02 * δ < ρ_min ^ 2 →
      Set.Icc s₀ (s₀ + δ) ⊆ Set.Ico (0 : ℝ) (1 / 4) →
      (∀ x : E3, ρ_min ≤ dist pCenter x → dist pCenter x ≤ ρ_max →
        (x, s₀) ∉ {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 4) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2}) →
      ρ_min ^ 2 - 3.98 * δ < (dist pCenter q) ^ 2 →
      (dist pCenter q) ^ 2 < ρ_max ^ 2 - 4.02 * δ →
      (q, s₀ + δ) ∉ {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 4) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2} := by
  refine ⟨1, zero_lt_one, fun q s₀ δ ρ_min ρ_max hρ_lo hρ_lt _ hδ_pos _ _ hI_sub hAnn hq_lo hq_hi hqM => by
    have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (1 / 4) := hI_sub ⟨le_rfl, by linarith⟩
    have hR0_sq_pos : 0 < 1 - 4 * s₀ := by linarith [hs₀_mem.2]
    set R₀ := Real.sqrt (1 - 4 * s₀)
    have hR0_pos : 0 < R₀ := Real.sqrt_pos.mpr hR0_sq_pos
    have hR0_sq : R₀ ^ 2 = 1 - 4 * s₀ := Real.sq_sqrt (le_of_lt hR0_sq_pos)
    set R₁ := ‖q‖
    have hR1_nn : 0 ≤ R₁ := norm_nonneg q
    have hR1_sq : R₁ ^ 2 = R₀ ^ 2 - 4 * δ := by
      have hqeq : ‖q‖ ^ 2 = 1 - 4 * (s₀ + δ) := hqM.2
      dsimp [R₁]; linarith
    have hR1_le_R0 : R₁ ≤ R₀ := by nlinarith
    set c := ‖pCenter‖
    have hc_nn : 0 ≤ c := norm_nonneg pCenter
    -- Helper: the set of distances {dist pCenter x | ‖x‖ = R₀} covers the entire interval [|c - R₀|, c + R₀]!
    -- Because it is disjoint from [ρ_min, ρ_max], EITHER c + R₀ < ρ_min OR ρ_max < |c - R₀|!
    have hDichot : c + R₀ < ρ_min ∨ ρ_max < |c - R₀| := by
      by_contra hNeither
      push Not at hNeither
      rcases hNeither with ⟨h1, h2⟩
      -- Pick a target distance d ∈ [|c - R₀|, c + R₀] ∩ [ρ_min, ρ_max]
      set d := max |c - R₀| ρ_min
      have hd_lo : ρ_min ≤ d := le_max_right _ _
      have hd_hi : d ≤ ρ_max := max_le h2 (le_of_lt hρ_lt)
      have hd_abs : |c - R₀| ≤ d := le_max_left _ _
      have hd_sum : d ≤ c + R₀ := max_le (by rw [abs_le]; constructor <;> linarith) h1
      -- Construct x ∈ E3 with ‖x‖ = R₀ and dist pCenter x = d!
      have hEx_x : ∃ x : E3, ‖x‖ = R₀ ∧ dist pCenter x = d := by
        by_cases hc0 : c = 0
        · have hp0 : pCenter = 0 := norm_eq_zero.mp hc0
          have hd_eq : d = R₀ := by
            rw [hc0, zero_sub, abs_neg, abs_of_pos hR0_pos] at hd_abs
            linarith
          let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
          refine ⟨R₀ • e0, ?_, ?_⟩
          · rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs, abs_of_pos hR0_pos]
          · rw [hp0, dist_zero_left, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one,
              Real.norm_eq_abs, abs_of_pos hR0_pos, hd_eq]
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          let u : E3 := c⁻¹ • pCenter
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
              inv_mul_cancel₀ (ne_of_gt hc_pos)]
          -- Find a unit vector v ⊥ u in E3 (since dim E3 = 3 ≥ 2!)
          have hEx_v : ∃ v : E3, ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
            -- Project e0, e1 onto u^⊥; they cannot both be parallel to u since they are orthogonal!
            let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
            let e1 : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
            let w0 : E3 := e0 - (inner ℝ e0 u) • u
            let w1 : E3 := e1 - (inner ℝ e1 u) • u
            by_cases hw0 : w0 = 0
            · -- Then e0 = ⟨e0, u⟩ • u, so u = ±e0, hence e1 ⊥ u!
              have he0_eq : e0 = (inner ℝ e0 u) • u := sub_eq_zero.mp hw0
              have he0_sq : (inner ℝ e0 u) ^ 2 = 1 := by
                have := congr_arg (fun z : E3 => ‖z‖ ^ 2) he0_eq
                rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs,
                  show ‖e0‖ = 1 by simp [e0], one_pow] at this
                exact this.symm
              have he01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
              rw [he0_eq, inner_smul_left] at he01
              have hu1 : inner ℝ u e1 = 0 := by
                rcases mul_eq_zero.mp he01 with hzero | hzero
                · nlinarith [show (inner ℝ e0 u) = 0 from by simpa using hzero]
                · exact hzero
              exact ⟨e1, by simp [e1], hu1⟩
            · have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
              refine ⟨‖w0‖⁻¹ • w0, ?_, ?_⟩
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0_pos),
                  inv_mul_cancel₀ (ne_of_gt hw0_pos)]
              · rw [inner_smul_right]
                have horth : inner ℝ u w0 = 0 := by
                  dsimp [w0]
                  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
                    one_pow, mul_one, real_inner_comm]
                  ring
                rw [horth, mul_zero]
          obtain ⟨v, hv_norm, huv⟩ := hEx_v
          -- Solve for cos θ = (c² + R₀² - d²) / (2 c R₀) ∈ [-1, 1]
          set cosT := (c ^ 2 + R₀ ^ 2 - d ^ 2) / (2 * c * R₀)
          have hcos_abs : |cosT| ≤ 1 := by
            rw [abs_le]
            have hden : 0 < 2 * c * R₀ := by positivity
            have hd_nn : 0 ≤ d := le_trans (abs_nonneg _) hd_abs
            have h1 : (c - R₀) ^ 2 ≤ d ^ 2 := by
              have := sq_abs (c - R₀); nlinarith [abs_nonneg (c - R₀)]
            have h2 : d ^ 2 ≤ (c + R₀) ^ 2 := by nlinarith
            constructor
            · rw [le_div_iff₀ hden]; nlinarith
            · rw [div_le_iff₀ hden]; nlinarith
          set sinT := Real.sqrt (1 - cosT ^ 2)
          have hsin_sq : sinT ^ 2 = 1 - cosT ^ 2 :=
            Real.sq_sqrt (by nlinarith [sq_abs cosT, abs_nonneg cosT])
          let x : E3 := (R₀ * cosT) • u + (R₀ * sinT) • v
          have hx_norm_sq : ‖x‖ ^ 2 = R₀ ^ 2 := by
            dsimp [x]
            rw [norm_add_sq_real, norm_smul (R₀ * cosT) u, norm_smul (R₀ * sinT) v,
              hu_norm, hv_norm, mul_one, mul_one,
              inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero, mul_zero,
              Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
            have hlin : (R₀ * cosT) ^ 2 + 0 + (R₀ * sinT) ^ 2 =
                R₀ ^ 2 * (cosT ^ 2 + sinT ^ 2) := by ring
            rw [hlin, hsin_sq]; ring
          have hx_norm : ‖x‖ = R₀ := by
            rw [← Real.sqrt_sq (norm_nonneg x), hx_norm_sq, Real.sqrt_sq (le_of_lt hR0_pos)]
          have hp_eq : pCenter = c • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
          have hdist_sq : (dist pCenter x) ^ 2 = d ^ 2 := by
            rw [dist_eq_norm, hp_eq]
            dsimp [x]
            rw [show c • u - ((R₀ * cosT) • u + (R₀ * sinT) • v) =
                (c - R₀ * cosT) • u + (-(R₀ * sinT)) • v by module]
            rw [norm_add_sq_real, norm_smul (c - R₀ * cosT) u, norm_smul (-(R₀ * sinT)) v,
              hu_norm, hv_norm, mul_one, mul_one,
              inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero, mul_zero,
              Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
            have hcos_mul : 2 * c * R₀ * cosT = c ^ 2 + R₀ ^ 2 - d ^ 2 := by
              dsimp [cosT]; field_simp [ne_of_gt hc_pos, ne_of_gt hR0_pos]
            have hlin : (c - R₀ * cosT) ^ 2 + 0 + (-(R₀ * sinT)) ^ 2 =
                c ^ 2 + R₀ ^ 2 * (cosT ^ 2 + sinT ^ 2) - 2 * c * R₀ * cosT := by ring
            rw [hlin, hsin_sq, hcos_mul]; ring
          have hdist_eq : dist pCenter x = d := by
            have hd_nn : 0 ≤ d := le_trans (abs_nonneg _) hd_abs
            rw [← Real.sqrt_sq (dist_nonneg (x := pCenter) (y := x)), hdist_sq, Real.sqrt_sq hd_nn]
          exact ⟨x, hx_norm, hdist_eq⟩
      obtain ⟨x, hx_norm, hx_dist⟩ := hEx_x
      have hxM : (x, s₀) ∈ {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 4) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2} :=
        ⟨hs₀_mem, by rw [hx_norm, hR0_sq]⟩
      exact hAnn x (hx_dist ▸ hd_lo) (hx_dist ▸ hd_hi) hxM
    rcases hDichot with hIn | hOut
    · have hd_le : dist pCenter q ≤ c + R₁ := by
        rw [dist_eq_norm]
        calc ‖pCenter - q‖ ≤ ‖pCenter‖ + ‖q‖ := norm_sub_le pCenter q
          _ = c + R₁ := rfl
      have hsq_le : (dist pCenter q) ^ 2 ≤ (c + R₁) ^ 2 :=
        pow_le_pow_left₀ (dist_nonneg) hd_le 2
      have hdiff : (c + R₁) ^ 2 ≤ (c + R₀) ^ 2 - 4 * δ := by
        have h1 : (c + R₀) ^ 2 - 4 * δ - (c + R₁) ^ 2 = 2 * c * (R₀ - R₁) := by
          have : (c + R₀) ^ 2 - (c + R₁) ^ 2 = 2 * c * (R₀ - R₁) + (R₀ ^ 2 - R₁ ^ 2) := by ring
          linarith [hR1_sq]
        have h2 : 0 ≤ 2 * c * (R₀ - R₁) := mul_nonneg (by linarith) (sub_nonneg.mpr hR1_le_R0)
        linarith
      have hlt_min : (c + R₀) ^ 2 < ρ_min ^ 2 :=
        pow_lt_pow_left₀ hIn (by linarith) (by norm_num)
      linarith
    · have hd_ge : |c - R₁| ≤ dist pCenter q := by
        rw [dist_eq_norm]; exact abs_norm_sub_norm_le pCenter q
      have hsq_ge : (c - R₁) ^ 2 ≤ (dist pCenter q) ^ 2 := by
        rw [← sq_abs (c - R₁)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd_ge 2
      have hρ_max_pos : 0 < ρ_max := lt_trans (lt_of_lt_of_le hr_lo hρ_lo) hρ_lt
      rcases le_or_gt 0 (c - R₀) with hc_ge | hc_lt
      · rw [abs_of_nonneg hc_ge] at hOut
        have h1 : ρ_max < c - R₁ := by linarith
        have h2 : ρ_max ^ 2 < (c - R₁) ^ 2 :=
          pow_lt_pow_left₀ h1 (le_of_lt hρ_max_pos) (by norm_num)
        linarith
      · rw [abs_of_neg hc_lt] at hOut
        have h1 : ρ_max ^ 2 < (R₀ - c) ^ 2 :=
          pow_lt_pow_left₀ (by linarith : ρ_max < R₀ - c) (le_of_lt hρ_max_pos) (by norm_num)
        have h2 : (R₀ - c) ^ 2 - 4 * δ ≤ (c - R₁) ^ 2 := by
          have hdiff : (c - R₁) ^ 2 - ((R₀ - c) ^ 2 - 4 * δ) = 2 * c * (R₀ - R₁) := by
            have : (c - R₁) ^ 2 - (R₀ - c) ^ 2 = 2 * c * (R₀ - R₁) - (R₀ ^ 2 - R₁ ^ 2) := by ring
            linarith [hR1_sq]
          have hnn : 0 ≤ 2 * c * (R₀ - R₁) := mul_nonneg (by linarith) (sub_nonneg.mpr hR1_le_R0)
          linarith
        linarith⟩

/-- Concrete `WeakSetFlowData flatR3Geom` for the shrinking round 2-sphere
`{(x, t) ∈ ℝ³ × [0, 1/4) | ‖x‖² = 1 - 4 t}`, proving `sphere_sweep_avoidance` unconditionally
via Euclidean norm/triangle geometry. -/
def shrinkingSphereWeakSetFlow : WeakSetFlowData flatR3Geom where
  I := Set.Ico (0 : ℝ) (1 / 4)
  M := {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 4) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2}
  hM_sub := fun _ hp => hp.1
  hM_closed := fun p t ht hlim => by
    refine ⟨ht, ?_⟩
    by_contra hne
    set gap := |‖p‖ ^ 2 - (1 - 4 * t)|
    have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hc : Continuous (fun q : E3 × ℝ => ‖q.1‖ ^ 2 - (1 - 4 * q.2)) := by fun_prop
    have hcAt := hc.continuousAt (x := (p, t))
    rw [Metric.continuousAt_iff] at hcAt
    obtain ⟨ε, hε_pos, hε⟩ := hcAt (gap / 2) (by linarith)
    obtain ⟨q, ⟨_, hq_eq⟩, hq1, hq2⟩ := hlim ε hε_pos
    have hdist : dist q (p, t) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hq1, by simpa [Real.dist_eq] using hq2⟩
    have hval := hε hdist
    rw [Real.dist_eq, show ‖q.1‖ ^ 2 - (1 - 4 * q.2) = 0 by linarith, zero_sub, abs_neg] at hval
    dsimp [gap] at hval
    linarith
  exists_two_points_at_dist := fun p d hd _ => by
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    refine ⟨p + d • e0, p - d • e0, ?_, ?_, ?_⟩
    · intro heq
      have h2 : (2 * d) • e0 = 0 := by
        have : (p + d • e0) - (p - d • e0) = (2 * d) • e0 := by module
        rw [← this, heq, sub_self]
      have hn := congr_arg norm h2
      rw [norm_smul, he0, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
      linarith
    · rw [dist_eq_norm, show p - (p + d • e0) = (-d) • e0 by module, norm_smul, he0, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos hd]
    · rw [dist_eq_norm, show p - (p - d • e0) = d • e0 by module, norm_smul, he0, mul_one,
        Real.norm_eq_abs, abs_of_pos hd]
  sphere_sweep_avoidance := shrinkingSphere_sphere_sweep_avoidance

/-- Concrete firing of `lem28_empty_ball` and `lem28_finite_propagation` on
`shrinkingSphereWeakSetFlow` (`‖x‖² = 1 - 4 t`). -/
theorem witness_shrinkingSphere_empty_ball_and_prop :
    Disjoint (shrinkingSphereWeakSetFlow.slice (1 / 8))
      (Metric.ball (0 : E3) (Real.sqrt ((3 / 4 : ℝ) ^ 2 - 4.1 * (1 / 8)))) ∧
    (∀ x ∈ shrinkingSphereWeakSetFlow.slice (1 / 8),
      ∃ y ∈ shrinkingSphereWeakSetFlow.slice 0,
        dist x y ≤ (1 + (Nat.ceil (6 * (1 / 8 : ℝ) / flatR3Geom.r₀ ^ 2) : ℝ)) * flatR3Geom.r₀) := by
  constructor
  · have h := lem28_empty_ball shrinkingSphereWeakSetFlow (0 : E3) (t₁ := 0) (t₂ := 1 / 8)
      (R₀ := 3 / 4)
      (fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
      (by norm_num) (by change (3 / 4 : ℝ) ≤ 1; norm_num)
      (by
        rw [Set.disjoint_left]
        intro x hxM hxB
        have hx1 : ‖x‖ ^ 2 = 1 := by
          have := hxM.2; linarith
        have hx_le : ‖x‖ ≤ 3 / 4 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hxB
        nlinarith [norm_nonneg x])
      (1 / 8) ⟨by norm_num, le_rfl⟩ (by norm_num)
    simpa only [sub_zero] using h
  · exact lem28_finite_propagation shrinkingSphereWeakSetFlow rfl (1 / 8)
      ⟨by norm_num, by norm_num⟩

/-! ## 4. Non-Vacuous Consistency Witnesses for All 4 External Input Interfaces -/

/-- Consistency witness showing `BrendleGenusZeroInput` is inhabited. -/
def witnessBrendleInput : BrendleGenusZeroInput ℕ where
  isSmoothEmbedded := fun _ => True
  isConnected := fun _ => True
  genus := id
  isGenericShrinker := fun g => g = 0
  brendle_thm2 := fun _ _ _ hg => hg

/-- Consistency witness showing `CHH22EntropyGapInput` is inhabited. -/
def witnessCHH22Input : CHH22EntropyGapInput ℝ where
  Upsilon := lambda1Cylinder + 1
  hUpsilon_gt := by linarith
  isSmoothMultOneShrinker := fun e => e ≤ lambda1Cylinder ∨ lambda1Cylinder + 1 ≤ e
  isGenericShrinker := fun e => e ≤ lambda1Cylinder
  entropy := id
  generic_of_entropy_lt := fun e h hlt => by
    rcases h with h1 | h2
    · exact h1
    · change e < lambda1Cylinder + 1 at hlt; linarith
  generic_entropy_le := fun _ _ h => h

/-- Consistency witness showing `CCMS24bDensityDropInput` is inhabited. -/
def witnessCCMS24bInput : CCMS24bDensityDropInput Unit Unit where
  genus := fun _ => 1
  F_val := fun _ => 2
  isNonGeneric := fun _ => True
  entropy := fun _ => 1
  densityAt := fun _ _ => 1
  isOneSidedOf := fun _ _ => True
  eta0 := fun _ _ => 1 / 2
  heta0_pos := fun _ _ => by norm_num
  prop41_density_drop := fun _ _ _ _ _ _ _ _ _ _ _ => by norm_num

/-- Consistency witness showing `HW20LocalizedAvoidanceInput` is inhabited (constant-in-time
weak set flows). -/
def witnessHW20Input : HW20LocalizedAvoidanceInput E3 where
  IsWeakSetFlow := fun K => ∀ (x : E3) (t₁ t₂ : ℝ), (x, t₁) ∈ K ↔ (x, t₂) ∈ K
  hw20_thmA2 := fun _K₁ _K₂ _ T₀ _ hK₁ hK₂ _ _ hInit _ t _ x hx ⟨h1, h2⟩ =>
    hInit x hx ⟨(hK₁ x T₀ t).mpr h1, (hK₂ x T₀ t).mpr h2⟩

end CurvedMCFGeneric

end
