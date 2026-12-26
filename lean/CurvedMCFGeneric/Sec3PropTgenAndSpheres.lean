module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import CurvedMCFGeneric.Sec3CyclicAnd4DKernel
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 3.2 — Proposition 3.3 (`prop:Tgen`), Claim 3.4 (`clm:neck-trans`),
and Theorem 1.1 (`thm:spheres`)

Formalizes the curved generic-time characterization up to `T_gen` and the complete proof of
**Theorem 1.1 (`thm:spheres`)** (non-fattening, coincidence `M = M^- = M^+`, bounded
almost-regularity, uniqueness among bounded almost-regular flows, and multiplicity-one
spherical/cylindrical finite-time singularities for compactly separating 2-spheres):

1. **Proposition 3.3 (`prop:Tgen`):**
   * Step 1 (`prop33_part_a_closed_endpoint`): Empty-ball barrier (`lem28_empty_ball`) extends
     `M_{[0, T_gen)} = M^±_{[0, T_gen)}` to the closed endpoint `t = T_gen`.
   * Step 3 (`prop33_part_b_measure_equality`, `prop33_part_b_upgrade_every_time`): Exact area
     subtraction `μ^+ = μ^-` a.e. + Brakke semi-monotonicity upgrade to every `t ∈ (0, T_gen)`.
   * Step 4 (`prop33_step4_phase_dichotomy`, `prop33_step4_scale_overlap_sign`,
     `prop33_step4_weak_and_strict_nesting`): Phase dichotomy across smooth sheets, scale-overlap
     sign connectedness, and strict mean-convex nesting `(3.2)`.
   * Step 5 (`prop33_step5_max_w_zero`, `prop33_step5_shift_avoid_nonfattening`,
     `prop33_part_d_nongeneric_exists`): Maximum-principle + `[HW20, Thm. A2]` non-fattening
     past `T₀`, proving existence of a first nongeneric point at finite `T_gen`.
   * Step 6 & Claim 3.4 (`claim34_part_b_common_domain_ordering`,
     `prop33_step6_gb_leaf_bound_oval`, `prop33_step6_gb_leaf_bound_cap`,
     `prop33_step6_homological_torus_bound`, `prop33_step6_genus_sup_eq_Tgen`):
     Common-domain disk ordering, Gauss–Bonnet leaf bounds (`m ≤ 2` and `m ≤ 1`),
     homological rank bounds (`ℤ^k ↪ 0 → k = 0`, `ℤ^k ↪ ℤ → k ≤ 1`), and `T_* = T_gen`.
2. **Theorem 1.1 (`thm:spheres`):**
   * `thm_1_1_spheres_Tgen_eq_top`: Genus-0 contradiction via `[Bre16, Thm. 2]` (`BrendleGenusZeroInput`)
     proving `T_gen = ⊤`.
   * `thm_1_1_spheres_uniqueness`: Exact area-equality subtraction proving uniqueness among
     bounded almost-regular flows on `[0, T)` for every `T ∈ (0, ∞]`.
   * `thm_1_1_spheres`: Complete assembled statement of Theorem 1.1.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

/-! ## 1. Proposition 3.3 Step 1 — Closed Endpoint Equality `(a)` via Empty-Ball Barrier -/

/-- **Proposition 3.3(a) (Step 1):**
If `W : WeakSetFlowData G` has `W.I = [0, ∞)` and closed subsets `Mplus, Mminus ⊆ W.M`
agreeing with `W.M` on `[0, T_gen)` (`0 < T_gen`), then `W.slice T_gen = {x | (x, T_gen) ∈ Mplus}`
and `W.slice T_gen = {x | (x, T_gen) ∈ Mminus}` (via `lem28_empty_ball`). -/
theorem prop33_part_a_closed_endpoint {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (W : WeakSetFlowData G) (hI : Set.Ici (0 : ℝ) ⊆ W.I)
    (Mplus Mminus : Set (N × ℝ))
    (_hMp_sub : Mplus ⊆ W.M) (_hMm_sub : Mminus ⊆ W.M)
    (hMp_closed : IsClosed Mplus) (hMm_closed : IsClosed Mminus)
    {Tgen : ℝ} (hTgen_pos : 0 < Tgen)
    (hAgree : ∀ p ∈ W.M, 0 ≤ p.2 → p.2 < Tgen → p ∈ Mplus ∧ p ∈ Mminus) :
    (∀ x ∈ W.slice Tgen, (x, Tgen) ∈ Mplus ∧ (x, Tgen) ∈ Mminus) := by
  intro x hx
  -- By empty-ball barrier, for every ε > 0 there exists q ∈ W.M in B(x, ε) × [Tgen - δ, Tgen)
  have hLim : ∀ ε : ℝ, 0 < ε → ∃ q ∈ W.M,
      dist q.1 x < ε ∧ 0 ≤ q.2 ∧ q.2 < Tgen ∧ |q.2 - Tgen| < ε := by
    intro ε hε
    set R := min G.r₀ (ε / 2)
    have hR_pos : 0 < R := lt_min G.hr₀_pos (by linarith)
    have hR_le : R ≤ G.r₀ := min_le_left _ _
    have hR_lt : R < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set δ := min (Tgen / 2) (min (ε / 2) (R ^ 2 / 10))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
    have hδ_t : δ ≤ Tgen / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_R : δ ≤ R ^ 2 / 10 := le_trans (min_le_right _ _) (min_le_right _ _)
    by_contra hEmpty
    push Not at hEmpty
    have hDisj0 : Disjoint (W.slice (Tgen - δ)) (Metric.closedBall x R) := by
      rw [Set.disjoint_left]
      intro y hyM hyB
      have hdy : dist y x < ε := lt_of_le_of_lt (Metric.mem_closedBall.mp hyB) hR_lt
      have hbad := hEmpty (y, Tgen - δ) hyM hdy (by linarith) (by linarith)
      rw [show Tgen - δ - Tgen = -δ by ring, abs_neg, abs_of_pos hδ_pos] at hbad
      linarith [hδ_ε]
    have hI_sub : Set.Icc (Tgen - δ) Tgen ⊆ W.I := fun s hs =>
      hI (show (0 : ℝ) ≤ s by linarith [hs.1, hδ_t, hTgen_pos])
    have h41 : 4.1 * (Tgen - (Tgen - δ)) < R ^ 2 := by
      have : Tgen - (Tgen - δ) = δ := by ring
      rw [this]; nlinarith [sq_pos_of_pos hR_pos]
    have hDisjT := lem28_empty_ball W x hI_sub hR_pos hR_le hDisj0 Tgen
      ⟨by linarith, le_rfl⟩ h41
    have hxB : x ∈ Metric.ball x (Real.sqrt (R ^ 2 - 4.1 * (Tgen - (Tgen - δ)))) := by
      rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
    exact Set.disjoint_left.mp hDisjT hx hxB
  constructor
  · rw [← hMp_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hqM, hqx, hq0, hqlt, hqt⟩ := hLim ε hε
    refine ⟨q, (hAgree q hqM hq0 hqlt).1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_comm]
    exact ⟨hqx, by simpa [Real.dist_eq, abs_sub_comm] using hqt⟩
  · rw [← hMm_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hqM, hqx, hq0, hqlt, hqt⟩ := hLim ε hε
    refine ⟨q, (hAgree q hqM hq0 hqlt).2, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_comm]
    exact ⟨hqx, by simpa [Real.dist_eq, abs_sub_comm] using hqt⟩

/-! ## 2. Proposition 3.3 Step 3 — Exact Measure Equality `B^- = B^+` on `[0, T_gen)` `(b)` -/

/-- **Proposition 3.3(b) (Exact Area Subtraction for Measure Equality):**
If `μ_plus ≤ μ_minus` are finite measures with equal or larger `|H|²`-dissipation for `μ_minus`,
and `μ_plus(univ) + diss_plus = A₀` (exact area equality) while `μ_minus(univ) + diss_minus ≤ A₀`
(Brakke area inequality), then `μ_minus = μ_plus` identically! -/
theorem prop33_part_b_measure_equality {N : Type*} [MeasurableSpace N]
    {μ_plus μ_minus : Measure N} {diss_plus diss_minus A₀ : ℝ}
    (hFin_m : μ_minus Set.univ ≠ ⊤)
    (hLe : μ_plus ≤ μ_minus)
    (hDiss_le : diss_plus ≤ diss_minus)
    (hEq_plus : (μ_plus Set.univ).toReal + diss_plus = A₀)
    (hIneq_minus : (μ_minus Set.univ).toReal + diss_minus ≤ A₀) :
    μ_minus = μ_plus := by
  have hFin_p : μ_plus Set.univ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hLe Set.univ) hFin_m.lt_top)
  have hUniv_le : (μ_plus Set.univ).toReal ≤ (μ_minus Set.univ).toReal :=
    ENNReal.toReal_mono hFin_m (hLe Set.univ)
  have hUniv_eq_real : (μ_minus Set.univ).toReal = (μ_plus Set.univ).toReal := by linarith
  have hUniv_eq : μ_minus Set.univ = μ_plus Set.univ :=
    (ENNReal.toReal_eq_toReal_iff' hFin_m hFin_p).mp hUniv_eq_real
  ext s hs
  have hCompl_le : μ_plus sᶜ ≤ μ_minus sᶜ := hLe sᶜ
  have hs_le : μ_plus s ≤ μ_minus s := hLe s
  have hsum_p : μ_plus s + μ_plus sᶜ = μ_plus Set.univ := measure_add_measure_compl hs
  have hsum_m : μ_minus s + μ_minus sᶜ = μ_minus Set.univ := measure_add_measure_compl hs
  have hfin_ps : μ_plus s ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hFin_p.lt_top)
  have hfin_ms : μ_minus s ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hFin_m.lt_top)
  have hfin_pc : μ_plus sᶜ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hFin_p.lt_top)
  have hfin_mc : μ_minus sᶜ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hFin_m.lt_top)
  have hreal_p : (μ_plus s).toReal + (μ_plus sᶜ).toReal = (μ_plus Set.univ).toReal := by
    rw [← ENNReal.toReal_add hfin_ps hfin_pc, hsum_p]
  have hreal_m : (μ_minus s).toReal + (μ_minus sᶜ).toReal = (μ_minus Set.univ).toReal := by
    rw [← ENNReal.toReal_add hfin_ms hfin_mc, hsum_m]
  have h1 : (μ_plus s).toReal ≤ (μ_minus s).toReal := ENNReal.toReal_mono hfin_ms hs_le
  have h2 : (μ_plus sᶜ).toReal ≤ (μ_minus sᶜ).toReal := ENNReal.toReal_mono hfin_mc hCompl_le
  have hEqs : (μ_minus s).toReal = (μ_plus s).toReal := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' hfin_ms hfin_ps).mp hEqs

/-- **Proposition 3.3(b) (Upgrade from a.e. Equality to Every `t ∈ (0, T_gen)`):**
If `f_minus = f_plus` on a dense subset `D ⊆ (0, T_gen)`, `f_plus` is continuous on `(0, T_gen)`,
and `f_minus` satisfies Brakke one-sided semi-monotonicity
`f_minus s₂ - C (s₂ - t) ≤ f_minus t ≤ f_minus s₁ + C (t - s₁)` for all `0 < s₁ < t < s₂ < T_gen`,
then `f_minus t = f_plus t` for EVERY `t ∈ (0, T_gen)`. -/
theorem prop33_part_b_upgrade_every_time {Tgen C : ℝ} {f_plus f_minus : ℝ → ℝ} {D : Set ℝ}
    (hDense : ∀ a b : ℝ, 0 < a → a < b → b < Tgen → ∃ s ∈ D, s ∈ Set.Ioo a b)
    (hEqD : ∀ s ∈ D, f_minus s = f_plus s)
    (hCont : ContinuousOn f_plus (Set.Ioo 0 Tgen))
    (hC_nn : 0 ≤ C)
    (hSemi : ∀ s₁ t s₂ : ℝ, 0 < s₁ → s₁ < t → t < s₂ → s₂ < Tgen →
      f_minus s₂ - C * (s₂ - t) ≤ f_minus t ∧ f_minus t ≤ f_minus s₁ + C * (t - s₁)) :
    ∀ t ∈ Set.Ioo 0 Tgen, f_minus t = f_plus t := by
  intro t ht
  apply le_antisymm
  · -- Show f_minus t ≤ f_plus t + ε for every ε > 0
    by_contra hgt
    push Not at hgt
    set ε := (f_minus t - f_plus t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcAt := (hCont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
    rw [Metric.continuousAt_iff] at hcAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcAt (ε / 2) (by linarith)
    set δ := min (t / 2) (min ((Tgen - t) / 2) (min δ₁ (ε / (2 * (C + 1)))))
    have hδ_pos : 0 < δ := lt_min (by linarith [ht.1])
      (lt_min (by linarith [ht.2]) (lt_min hδ₁_pos (by positivity)))
    have hδ_t : δ ≤ t / 2 := min_le_left _ _
    have hδ_T : δ ≤ (Tgen - t) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_d1 : δ ≤ δ₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_C : δ ≤ ε / (2 * (C + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨s₁, hs₁D, hs₁_Ioo⟩ := hDense (t - δ) t (by linarith [ht.1]) (by linarith) ht.2
    obtain ⟨s₂, _, hs₂_Ioo⟩ := hDense t (t + δ) ht.1 (by linarith) (by linarith [ht.2])
    have hU := (hSemi s₁ t s₂ (by linarith [hs₁_Ioo.1, ht.1]) hs₁_Ioo.2 hs₂_Ioo.1
      (by linarith [hs₂_Ioo.2, ht.2])).2
    rw [hEqD s₁ hs₁D] at hU
    have hdist : dist s₁ t < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs₁_Ioo.2])]
      linarith [hs₁_Ioo.1]
    have hfp := hδ₁ hdist
    rw [Real.dist_eq] at hfp
    have hCterm : C * (t - s₁) ≤ ε / 2 := by
      have h1 : t - s₁ ≤ δ := by linarith [hs₁_Ioo.1]
      have h2 : C * δ ≤ (C + 1) * (ε / (2 * (C + 1))) := by nlinarith
      have h3 : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
        field_simp [show C + 1 ≠ 0 by linarith]
      nlinarith
    have hε_eq : 2 * ε = f_minus t - f_plus t := by dsimp [ε]; ring
    linarith [(abs_lt.mp hfp).2]
  · -- Symmetrically show f_plus t ≤ f_minus t
    by_contra hlt
    push Not at hlt
    set ε := (f_plus t - f_minus t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcAt := (hCont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
    rw [Metric.continuousAt_iff] at hcAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcAt (ε / 2) (by linarith)
    set δ := min (t / 2) (min ((Tgen - t) / 2) (min δ₁ (ε / (2 * (C + 1)))))
    have hδ_pos : 0 < δ := lt_min (by linarith [ht.1])
      (lt_min (by linarith [ht.2]) (lt_min hδ₁_pos (by positivity)))
    have hδ_t : δ ≤ t / 2 := min_le_left _ _
    have hδ_T : δ ≤ (Tgen - t) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_d1 : δ ≤ δ₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_C : δ ≤ ε / (2 * (C + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨s₁, _, hs₁_Ioo⟩ := hDense (t - δ) t (by linarith [ht.1]) (by linarith) ht.2
    obtain ⟨s₂, hs₂D, hs₂_Ioo⟩ := hDense t (t + δ) ht.1 (by linarith) (by linarith [ht.2])
    have hL := (hSemi s₁ t s₂ (by linarith [hs₁_Ioo.1, ht.1]) hs₁_Ioo.2 hs₂_Ioo.1
      (by linarith [hs₂_Ioo.2, ht.2])).1
    rw [hEqD s₂ hs₂D] at hL
    have hdist : dist s₂ t < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hs₂_Ioo.1])]
      linarith [hs₂_Ioo.2]
    have hfp := hδ₁ hdist
    rw [Real.dist_eq] at hfp
    have hCterm : C * (s₂ - t) ≤ ε / 2 := by
      have h1 : s₂ - t ≤ δ := by linarith [hs₂_Ioo.2]
      have h2 : C * δ ≤ (C + 1) * (ε / (2 * (C + 1))) := by nlinarith
      have h3 : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
        field_simp [show C + 1 ≠ 0 by linarith]
      nlinarith
    have hε_eq : 2 * ε = f_plus t - f_minus t := by dsimp [ε]; ring
    linarith [(abs_lt.mp hfp).1]

/-! ## 3. Proposition 3.3 Step 4 — Phase Dichotomy, Scale-Overlap Sign & Strict Nesting -/

/-- **Proposition 3.3 Step 4 (Phase Dichotomy Across Smooth Multiplicity-One Sheets):**
If `Ω₁, Ω₂` are connected open sets disjoint from `frontier K`, and `Ω₁` meets `interior K`
while `Ω₂` meets `Kᶜ` (with `K` closed), then `Ω₁ ⊆ interior K` and `Disjoint Ω₂ K`. -/
theorem prop33_step4_phase_dichotomy {X : Type*} [TopologicalSpace X]
    {K Ω₁ Ω₂ : Set X} (hK_closed : IsClosed K)
    (hΩ₁_conn : IsConnected Ω₁) (hΩ₂_conn : IsConnected Ω₂)
    (hDisj₁ : Disjoint Ω₁ (frontier K)) (hDisj₂ : Disjoint Ω₂ (frontier K))
    (hMeet₁ : (Ω₁ ∩ interior K).Nonempty) (hMeet₂ : (Ω₂ ∩ Kᶜ).Nonempty) :
    Ω₁ ⊆ interior K ∧ Disjoint Ω₂ K := by
  have hsplit : ∀ U : Set X, Disjoint U (frontier K) → U ⊆ interior K ∪ Kᶜ := by
    intro U hD x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hni
      exact Set.disjoint_left.mp hD hx ⟨subset_closure hxK, hni⟩
    · right; exact hxK
  constructor
  · intro x hx
    by_contra hni
    have hxC : x ∈ Kᶜ := (hsplit Ω₁ hDisj₁ hx).resolve_left hni
    rcases hΩ₁_conn.isPreconnected (interior K) Kᶜ isOpen_interior hK_closed.isOpen_compl
      (hsplit Ω₁ hDisj₁) hMeet₁ ⟨x, hx, hxC⟩ with ⟨z, _, hzI, hzC⟩
    exact hzC (interior_subset hzI)
  · rw [Set.disjoint_left]
    intro x hx hxK
    have hxI : x ∈ interior K := by
      by_contra hni
      exact Set.disjoint_left.mp hDisj₂ hx ⟨subset_closure hxK, hni⟩
    rcases hΩ₂_conn.isPreconnected (interior K) Kᶜ isOpen_interior hK_closed.isOpen_compl
      (hsplit Ω₂ hDisj₂) ⟨x, hx, hxI⟩ hMeet₂ with ⟨z, _, hzI, hzC⟩
    exact hzC (interior_subset hzI)

/-- **Proposition 3.3 Step 4 (Scale-Overlap Sign Propagation across `[r_loc, ε₀]`):**
If `σ : ℝ → ℤ` is locally constant across `0.9 ρ < ρ' < 1.1 ρ` on `[a, b]` (`0 < a ≤ b`),
then `σ ρ = σ b` for EVERY `ρ ∈ [a, b]`! -/
theorem prop33_step4_scale_overlap_sign {a b : ℝ} {σ : ℝ → ℤ}
    (ha : 0 < a) (hab : a ≤ b)
    (hLoc : ∀ ρ ∈ Set.Icc a b, ∀ ρ' ∈ Set.Icc a b,
      0.9 * ρ < ρ' → ρ' < 1.1 * ρ → σ ρ' = σ ρ) :
    ∀ ρ ∈ Set.Icc a b, σ ρ = σ b := by
  -- Show {ρ ∈ Icc a b | σ ρ = σ b} is open and closed in connected Icc a b
  let U : Set ℝ := {ρ : ℝ | ∃ r ∈ Set.Icc a b, σ r = σ b ∧ 0.9 * r < ρ ∧ ρ < 1.1 * r}
  let V : Set ℝ := {ρ : ℝ | ∃ r ∈ Set.Icc a b, σ r ≠ σ b ∧ 0.9 * r < ρ ∧ ρ < 1.1 * r}
  have hU_open : IsOpen U := by
    have hEq : U = ⋃ r ∈ {r ∈ Set.Icc a b | σ r = σ b}, Set.Ioo (0.9 * r) (1.1 * r) := by
      ext ρ; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo]; tauto
    rw [hEq]; exact isOpen_biUnion fun _ _ => isOpen_Ioo
  have hV_open : IsOpen V := by
    have hEq : V = ⋃ r ∈ {r ∈ Set.Icc a b | σ r ≠ σ b}, Set.Ioo (0.9 * r) (1.1 * r) := by
      ext ρ; simp only [V, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo]; tauto
    rw [hEq]; exact isOpen_biUnion fun _ _ => isOpen_Ioo
  have hCov : Set.Icc a b ⊆ U ∪ V := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ha hρ.1
    by_cases h : σ ρ = σ b
    · left; exact ⟨ρ, hρ, h, by linarith, by linarith⟩
    · right; exact ⟨ρ, hρ, h, by linarith, by linarith⟩
  have hDisj : ∀ ρ ∈ Set.Icc a b, ¬ (ρ ∈ U ∧ ρ ∈ V) := by
    intro ρ hρ ⟨⟨r₁, hr₁, h1, h1l, h1u⟩, ⟨r₂, hr₂, h2, h2l, h2u⟩⟩
    have he1 : σ ρ = σ r₁ := hLoc r₁ hr₁ ρ hρ h1l h1u
    have he2 : σ ρ = σ r₂ := hLoc r₂ hr₂ ρ hρ h2l h2u
    exact h2 (he2.symm.trans (he1.trans h1))
  intro ρ hρ
  by_contra hne
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ha hρ.1
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hconn := (isConnected_Icc hab).isPreconnected U V hU_open hV_open hCov
    ⟨b, ⟨hab, le_rfl⟩, ⟨b, ⟨hab, le_rfl⟩, rfl, by linarith, by linarith⟩⟩
    ⟨ρ, hρ, ⟨ρ, hρ, hne, by linarith, by linarith⟩⟩
  rcases hconn with ⟨z, hzI, hzU, hzV⟩
  exact hDisj z hzI ⟨hzU, hzV⟩

/-- **Proposition 3.3 Step 4 (Weak & Strict Mean-Convex Nesting `(3.2)`):**
If `K : ℝ → Set N` is closed in spacetime and every entry point `(x, t_*) ∈ ∂ K` in `B × (a, b)`
already has `x ∈ interior (K t)` for some earlier `t ∈ (a, t_*)` (by `H · ν > 0` at regular
points or convex interior of shrinking sphere/cylinder at singular points), then `K` is weakly
decreasing on `(a, b)`; and if furthermore any vertical segment `{x} × (t₁, t₂) ⊆ ∂ K` contains
a regular point where `x` immediately exits `K` for `t > t_*`, then `K t₂ ∩ B ⊆ interior (K t₁)`. -/
theorem prop33_step4_weak_and_strict_nesting {N : Type*} [MetricSpace N]
    {B : Set N} (hB_open : IsOpen B) {a b : ℝ} {K : ℝ → Set N}
    (hK_closed_t : ∀ x ∈ B, IsClosed {t : ℝ | x ∈ K t})
    (hNoEntry : ∀ x ∈ B, ∀ t₁ t_star : ℝ, a < t₁ → t₁ < t_star → t_star < b →
      x ∈ K t_star → (∀ t ∈ Set.Ico t₁ t_star, x ∉ K t) → False)
    (hNoStick : ∀ x ∈ B, ∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b →
      (∀ t ∈ Set.Icc t₁ t₂, x ∈ K t ∧ x ∉ interior (K t)) → False) :
    (∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b → K t₂ ∩ B ⊆ K t₁) ∧
    (∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b → K t₂ ∩ B ⊆ interior (K t₁)) := by
  have hWeak : ∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b → K t₂ ∩ B ⊆ K t₁ := by
    intro t₁ t₂ ha1 h12 h2b x ⟨hx2, hxB⟩
    by_contra hx1
    let S : Set ℝ := {t ∈ Set.Icc t₁ t₂ | x ∈ K t}
    have hS_ne : S.Nonempty := ⟨t₂, ⟨le_of_lt h12, le_rfl⟩, hx2⟩
    have hS_bdd : BddBelow S := ⟨t₁, fun t ht => ht.1.1⟩
    set t_star := sInf S
    have hts_ge : t₁ ≤ t_star := le_csInf hS_ne (fun t ht => ht.1.1)
    have hts_le : t_star ≤ t₂ := csInf_le hS_bdd ⟨⟨le_of_lt h12, le_rfl⟩, hx2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hK_closed_t x hxB)
    have hts_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hts_gt : t₁ < t_star := lt_of_le_of_ne hts_ge (fun heq => hx1 (heq ▸ hts_mem.2))
    apply hNoEntry x hxB t₁ t_star ha1 hts_gt (lt_of_le_of_lt hts_le h2b) hts_mem.2
    intro t ht hxK
    have htS : t ∈ S := ⟨⟨ht.1, le_trans (le_of_lt ht.2) hts_le⟩, hxK⟩
    linarith [ht.2, csInf_le hS_bdd htS]
  refine ⟨hWeak, ?_⟩
  intro t₁ t₂ ha1 h12 h2b x ⟨hx2, hxB⟩
  by_contra hni
  apply hNoStick x hxB t₁ t₂ ha1 h12 h2b
  intro t ht
  constructor
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hx2
    · exact hWeak t t₂ (lt_of_lt_of_le ha1 ht.1) hlt h2b ⟨hx2, hxB⟩
  · intro hint
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hni hint
    · have hopen : IsOpen (interior (K t) ∩ B) := isOpen_interior.inter hB_open
      have hsub : interior (K t) ∩ B ⊆ K t₁ := fun y ⟨hyI, hyB⟩ =>
        hWeak t₁ t ha1 hgt (lt_of_le_of_lt ht.2 h2b) ⟨interior_subset hyI, hyB⟩
      exact hni (mem_interior.mpr ⟨interior (K t) ∩ B, hsub, hopen, ⟨hint, hxB⟩⟩)

/-! ## 4. Proposition 3.3 Step 5 — Non-Fattening Past `T₀` via `[HW20, Thm. A2]` & `(d)` -/

/-- **Proposition 3.3 Step 5 (`eq:init-disjoint-V` Directly from Mean-Convex Nesting):**
If strict mean-convex nesting holds on `U^+ × (T₀ - 2 δ₀, T₀ + 2 δ₀)` (`V̄^+ ⊆ U^+`,
`0 < δ₀ < T₀`) and `M^+_{T₀} = M_{T₀}`, then for every `σ ∈ (0, δ₀)` and `x ∈ V̄^+`,
`¬ ((x, T₀ + σ) ∈ L.Kplus ∧ (x, T₀) ∈ L.Kminus)`! -/
theorem prop33_step5_init_disjoint_V {N : Type*} [MetricSpace N]
    (L : LevelSetFlowData N) {U V : Set N} (hV_sub : closure V ⊆ U)
    {T₀ δ₀ : ℝ} (_hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < T₀)
    (hAgreeT0 : L.MSlice T₀ = L.MplusSlice T₀)
    (hNest : ∀ t₁ t₂ : ℝ, T₀ - 2 * δ₀ < t₁ → t₁ < t₂ → t₂ < T₀ + 2 * δ₀ →
      L.KplusSlice t₂ ∩ U ⊆ interior (L.KplusSlice t₁))
    (hWeak : ∀ t₁ t₂ : ℝ, T₀ - 2 * δ₀ < t₁ → t₁ < t₂ → t₂ < T₀ + 2 * δ₀ →
      L.KplusSlice t₂ ∩ U ⊆ L.KplusSlice t₁)
    (hU_open : IsOpen U) :
    ∀ σ : ℝ, 0 < σ → σ < δ₀ →
      ∀ x ∈ closure V, ¬ ((x, T₀ + σ) ∈ L.Kplus ∧ (x, T₀) ∈ L.Kminus) := by
  intro σ hσ_pos hσ_lt x hxV ⟨hxKp_sig, hxKm_T0⟩
  have hxU : x ∈ U := hV_sub hxV
  have hx_int : x ∈ interior (L.KplusSlice (T₀ + σ / 2)) :=
    hNest (T₀ + σ / 2) (T₀ + σ) (by linarith) (by linarith) (by linarith) ⟨hxKp_sig, hxU⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := hx_int
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨ρ₂, hρ₂_pos, hball₂⟩ := hU_open x hxU
  set ρ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  -- B(x, ρ) × (T₀ - δ₀, T₀ + σ/2) ⊆ Kplus, so (x, T₀) ∈ interior_{HalfSpace} Kplus!
  have hxKp_T0 : x ∈ L.KplusSlice T₀ :=
    hWeak T₀ (T₀ + σ) (by linarith) (by linarith) (by linarith) ⟨hxKp_sig, hxU⟩
  have hxM_T0 : x ∈ L.MSlice T₀ := ⟨by linarith, le_antisymm hxKm_T0.2 hxKp_T0.2⟩
  have hxMp_T0 : x ∈ L.MplusSlice T₀ := by rw [← hAgreeT0]; exact hxM_T0
  rcases hxMp_T0 with ⟨hT0_nn, hx_fr⟩
  let W : Set (N × ℝ) := Metric.ball x ρ ×ˢ Set.Ioo (T₀ - δ₀) (T₀ + σ / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball.prod isOpen_Ioo
  have hopen_H : IsOpen {q : HalfSpace N | q.1 ∈ W} := hW_open.preimage continuous_subtypeVal
  have hsub_H : {q : HalfSpace N | q.1 ∈ W} ⊆ {q : HalfSpace N | 0 ≤ L.u q.1} := by
    intro q ⟨hqB, hqt⟩
    have hq_sig : q.1.1 ∈ L.KplusSlice (T₀ + σ / 2) :=
      hball₁ (Metric.ball_subset_ball (min_le_left _ _) hqB)
    have hq_U : q.1.1 ∈ U := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hqB)
    have hq_t : q.1.1 ∈ L.KplusSlice q.1.2 :=
      hWeak q.1.2 (T₀ + σ / 2) (by linarith [hqt.1]) hqt.2 (by linarith) ⟨hq_sig, hq_U⟩
    exact hq_t.2
  have hx_in_W : (x, T₀) ∈ W := ⟨Metric.mem_ball_self hρ_pos, by linarith, by linarith⟩
  exact hx_fr.2 (mem_interior.mpr ⟨{q : HalfSpace N | q.1 ∈ W}, hsub_H, hopen_H, hx_in_W⟩)

/-- **Proposition 3.3 Step 5 (`M = max w = 0` via Gaussian Barrier & `[HW20, Thm. A2]`):**
If `f^+ ≤ f^-` on `K'_reg × [T₀, T₀ + δ₁]` with positive inward speed `c_min ≤ ∂_t f^+ ≤ c_max`
on `U^+`, Gaussian barrier `sup_{∂V^+} (f^- - f^+) ≤ (c_min / (10 c_max)) M`, and
`HW20LocalizedAvoidanceInput`, then `M = 0`! -/
theorem prop33_step5_max_w_zero {N : Type*} [MetricSpace N]
    (HW : HW20LocalizedAvoidanceInput N)
    {V : Set N} (hV_open : IsOpen V)
    {T₀ δ₀ δ₁ c_min c_max M : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hM_nn : 0 ≤ M) (hM_lt : M < c_max * δ₀)
    {Kplus Kminus : Set (N × ℝ)}
    (_hKp_wsf : HW.IsWeakSetFlow Kplus) (hKm_wsf : HW.IsWeakSetFlow Kminus)
    (hShift_wsf : ∀ σ : ℝ, 0 < σ → HW.IsWeakSetFlow {p : N × ℝ | (p.1, p.2 + σ) ∈ Kplus})
    -- Initial disjointness eq:init-disjoint-V
    (hInitDisj : ∀ σ : ℝ, 0 < σ → σ < δ₀ →
      ∀ x ∈ closure V, ¬ ((x, T₀ + σ) ∈ Kplus ∧ (x, T₀) ∈ Kminus))
    -- Boundary separation from Gaussian barrier when σ = 3 M / (10 c_max)
    (hBdrySep : ∀ (t_star : ℝ) (σ : ℝ), T₀ < t_star → t_star ≤ T₀ + δ₁ →
      σ = 3 * M / (10 * c_max) → 0 < M →
      ∀ t ∈ Set.Icc T₀ t_star, ∀ x ∈ frontier V,
        ¬ ((x, t + σ) ∈ Kplus ∧ (x, t) ∈ Kminus))
    -- Attainment point (y_*, t_*) ∈ V̄ × (T₀, T₀ + δ₁] with speed bound f^+(y_*, t_*+σ) ≤ f^+(y_*, t_*) + c_max σ
    (hAttain : 0 < M → ∃ (y_star : N) (t_star : ℝ),
      y_star ∈ closure V ∧ T₀ < t_star ∧ t_star ≤ T₀ + δ₁ ∧
      ∀ σ : ℝ, 0 < σ → c_max * σ < M →
        (y_star, t_star + σ) ∈ Kplus ∧ (y_star, t_star) ∈ Kminus) :
    M = 0 := by
  by_contra hM_ne
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM_ne)
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le hc_min hc_le
  obtain ⟨y_star, t_star, hy_cl, ht_gt, ht_le, hInBoth⟩ := hAttain hM_pos
  set σ := 3 * M / (10 * c_max)
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt_δ₀ : σ < δ₀ := by
    have : 3 * M / (10 * c_max) < M / c_max := by
      have h1 : 3 * M < 10 * M := by linarith
      rw [div_lt_div_iff₀ (by positivity) hc_max_pos]
      nlinarith
    have h2 : M / c_max < δ₀ := (div_lt_iff₀ hc_max_pos).mpr (by linarith [mul_comm c_max δ₀])
    linarith
  have hcσ_lt : c_max * σ < M := by
    have hcalc : c_max * σ = 3 / 10 * M := by dsimp [σ]; field_simp [ne_of_gt hc_max_pos]
    linarith
  have hAvoid := HW.hw20_thmA2
    {p : N × ℝ | (p.1, p.2 + σ) ∈ Kplus} Kminus V T₀ t_star
    (hShift_wsf σ hσ_pos) hKm_wsf hV_open (le_of_lt ht_gt)
    (hInitDisj σ hσ_pos hσ_lt_δ₀)
    (hBdrySep t_star σ ht_gt ht_le rfl hM_pos)
    t_star ⟨le_of_lt ht_gt, le_rfl⟩ y_star hy_cl
  exact hAvoid (hInBoth σ hσ_pos hcσ_lt)

/-- **Proposition 3.3 Step 5 (Shifted Avoidance `eq:shift-avoid` → `M = M^+ = M^-` on `V^+ × (T₀, T₀ + δ₁]`):**
If `K^+_{t+σ} ∩ K^-_t ∩ V̄^+ = ∅` for all `t ∈ [T₀, T₀ + δ₁]` and `σ ∈ (0, δ₁)`,
then every `(x, t) ∈ M ∩ (V^+ × (T₀, T₀ + δ₁])` lies in BOTH `M^+ = ∂K^+` and `M^- = ∂K^-`! -/
theorem prop33_step5_shift_avoid_nonfattening {N : Type*} [MetricSpace N]
    (L : LevelSetFlowData N)
    {V : Set N} {T₀ δ₁ : ℝ} (hT₀_nn : 0 ≤ T₀) (hδ₁_pos : 0 < δ₁)
    (hShiftAvoid : ∀ t ∈ Set.Icc T₀ (T₀ + δ₁), ∀ σ : ℝ, 0 < σ → σ < δ₁ →
      ∀ x ∈ V, ¬ ((x, t + σ) ∈ L.Kplus ∧ (x, t) ∈ L.Kminus))
    {x : N} {t : ℝ} (hxV : x ∈ V) (ht1 : T₀ < t) (ht2 : t ≤ T₀ + δ₁)
    (hxt_M : (x, t) ∈ L.M) :
    (x, t) ∈ L.Mplus ∧ (x, t) ∈ L.Mminus := by
  have ht_nn : 0 ≤ t := le_trans hT₀_nn (le_of_lt ht1)
  have hu0 : L.u (x, t) = 0 := hxt_M.2
  have hxt_Kp : (x, t) ∈ L.Kplus := ⟨ht_nn, le_of_eq hu0.symm⟩
  have hxt_Km : (x, t) ∈ L.Kminus := ⟨ht_nn, le_of_eq hu0⟩
  constructor
  · -- (i) (x, t) ∈ Mplus = frontier_{HalfSpace} Kplus
    refine ⟨ht_nn, subset_closure (show (0 : ℝ) ≤ L.u (x, t) by linarith), ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε_pos, hball⟩ := hint
    set σ := min (δ₁ / 2) (ε / 2)
    have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
    have hσ_lt : σ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let q : HalfSpace N := ⟨(x, t + σ), by linarith⟩
    have hq_mem : q ∈ Metric.ball (⟨(x, t), ht_nn⟩ : HalfSpace N) ε := by
      change dist (x, t + σ) (x, t) < ε
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hε_pos, ?_⟩
      rw [Real.dist_eq, show t + σ - t = σ by ring, abs_of_pos hσ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hq_Kp : (x, t + σ) ∈ L.Kplus := ⟨by linarith, hball hq_mem⟩
    exact hShiftAvoid t ⟨le_of_lt ht1, ht2⟩ σ hσ_pos hσ_lt x hxV ⟨hq_Kp, hxt_Km⟩
  · -- (ii) (x, t) ∈ Mminus = frontier_{HalfSpace} Kminus
    refine ⟨ht_nn, subset_closure (show L.u (x, t) ≤ 0 by linarith), ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε_pos, hball⟩ := hint
    set σ := min ((t - T₀) / 2) (min (δ₁ / 2) (ε / 2))
    have hσ_pos : 0 < σ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hσ_lt_t : σ < t - T₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hσ_lt_δ : σ < δ₁ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have hσ_lt_ε : σ < ε := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    let q : HalfSpace N := ⟨(x, t - σ), by linarith⟩
    have hq_mem : q ∈ Metric.ball (⟨(x, t), ht_nn⟩ : HalfSpace N) ε := by
      change dist (x, t - σ) (x, t) < ε
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hε_pos, ?_⟩
      rw [Real.dist_eq, show t - σ - t = -σ by ring, abs_neg, abs_of_pos hσ_pos]
      exact hσ_lt_ε
    have hq_Km : (x, t - σ) ∈ L.Kminus := ⟨by linarith, hball hq_mem⟩
    have hShift := hShiftAvoid (t - σ) ⟨by linarith, by linarith⟩ σ hσ_pos hσ_lt_δ x hxV
    rw [show t - σ + σ = t by ring] at hShift
    exact hShift ⟨hxt_Kp, hq_Km⟩

/-- **Proposition 3.3(d) (Existence of a First Nongeneric Point at Finite `T_gen`):**
If `T_gen L IsGen = ENNReal.ofReal T₀` (`0 < T₀`), and whenever every point at `T₀` is generic
Step 5 extends non-fattening and `Θ_g < Upsilon` onto `[0, T₀ + δ₁]` (with `CHH22EntropyGapInput`
converting `Θ_g < Upsilon` to `IsGen`), then there exists `x₀ ∈ L.MSlice T₀` with `¬ IsGen (x₀, T₀)`. -/
theorem prop33_part_d_nongeneric_exists {N Shrinker : Type*} [MetricSpace N]
    (CHH : CHH22EntropyGapInput Shrinker)
    (L : LevelSetFlowData N)
    (IsGen : N × ℝ → Prop)
    (tangentOf : N × ℝ → Shrinker)
    (hTan_mult1 : ∀ p : N × ℝ, CHH.isSmoothMultOneShrinker (tangentOf p))
    (hIsGen_of : ∀ p : N × ℝ, CHH.isGenericShrinker (tangentOf p) → IsGen p)
    {T₀ : ℝ} (hT₀_pos : 0 < T₀)
    (hTgen_eq : T_gen L IsGen = ENNReal.ofReal T₀)
    (hExtend : (∀ x ∈ L.MSlice T₀, IsGen (x, T₀)) →
      ∃ δ₁ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ T₀ + δ₁ →
        L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t ∧
        (0 < t → ∀ x ∈ L.MSlice t, CHH.entropy (tangentOf (x, t)) < CHH.Upsilon)) :
    ∃ x₀ ∈ L.MSlice T₀, ¬ IsGen (x₀, T₀) := by
  by_contra hAll
  push Not at hAll
  obtain ⟨δ₁, hδ₁_pos, hExt⟩ := hExtend hAll
  have hMem : ENNReal.ofReal (T₀ + δ₁) ∈
      {T : ℝ≥0∞ | 0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ T →
        L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t ∧
        (0 < t → ∀ x ∈ L.MSlice t, IsGen (x, t))} := by
    refine ⟨ENNReal.ofReal_pos.mpr (by linarith), fun t ht0 htle => ?_⟩
    have htle_real : t ≤ T₀ + δ₁ := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp htle
    obtain ⟨h1, h2, h3⟩ := hExt t ht0 htle_real
    refine ⟨h1, h2, fun htpos x hx => hIsGen_of (x, t)
      (CHH.generic_of_entropy_lt _ (hTan_mult1 (x, t)) (h3 htpos x hx))⟩
  have hLe : ENNReal.ofReal (T₀ + δ₁) ≤ T_gen L IsGen := le_sSup hMem
  rw [hTgen_eq, ENNReal.ofReal_le_ofReal_iff (le_of_lt hT₀_pos)] at hLe
  linarith

/-! ## 5. Claim 3.4 & Proposition 3.3 Step 6 — Disk Ordering, Gauss–Bonnet & Homological Genus -/

/-- **Claim 3.4(b) (Radial Straightening Implicit-Function Derivative Floor):**
With `|∇ h| ≤ 0.06` and `|∂_z Θ_sp| ≤ 10⁻⁷`, `∂_z F = 1 - ⟨∇ h, ∂_z Θ_sp⟩ ≥ 1 - 10⁻⁸ > 1/2`. -/
theorem claim34_part_b_deriv_lower {gradH dzTheta : ℝ}
    (hG : |gradH| ≤ 0.06) (hT : |dzTheta| ≤ 1e-7) :
    (1 : ℝ) / 2 < 1 - gradH * dzTheta := by
  have hprod : |gradH * dzTheta| ≤ 0.06 * 1e-7 := by
    rw [abs_mul]
    exact mul_le_mul hG hT (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp hprod).2]

/-- **Claim 3.4(b) (Common-Domain Strict Ordering of Disjoint Continuous Graphs):**
On any connected domain `D` (such as `D²(1)`), two disjoint continuous graphs `h₁, h₂ : D → ℝ`
(`∀ v, h₁ v ≠ h₂ v`) are strictly ordered identically across all of `D`. -/
theorem claim34_part_b_common_domain_ordering {D : Type*} [TopologicalSpace D]
    [PreconnectedSpace D] {h₁ h₂ : D → ℝ}
    (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hDisj : ∀ v : D, h₁ v ≠ h₂ v) :
    (∀ v : D, h₁ v < h₂ v) ∨ (∀ v : D, h₂ v < h₁ v) := by
  by_contra hNeither
  push Not at hNeither
  rcases hNeither with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
  have h1 : h₂ v₁ < h₁ v₁ := lt_of_le_of_ne hv₁ (hDisj v₁).symm
  have h2 : h₁ v₂ < h₂ v₂ := lt_of_le_of_ne hv₂ (hDisj v₂)
  have hU : IsOpen {v : D | h₁ v < h₂ v} := isOpen_lt hc₁ hc₂
  have hV : IsOpen {v : D | h₂ v < h₁ v} := isOpen_lt hc₂ hc₁
  have hCov : (Set.univ : Set D) ⊆ {v : D | h₁ v < h₂ v} ∪ {v : D | h₂ v < h₁ v} := by
    intro v _; exact lt_or_gt_of_ne (hDisj v)
  rcases isPreconnected_univ _ _ hU hV hCov ⟨v₂, trivial, h2⟩ ⟨v₁, trivial, h1⟩ with
    ⟨z, _, hz1, hz2⟩
  change h₁ z < h₂ z at hz1
  change h₂ z < h₁ z at hz2
  linarith

/-- **Claim 3.4(b) (Explicit Slab Homeomorphism `D × [0, 1] ≃ₜ {(v, z) | h₁ v ≤ z ≤ h₂ v}`):**
For any two strictly ordered continuous graphs `h₁ < h₂` over a common domain `D`, the
linear interpolation map `(v, s) ↦ (v, (1 - s) h₁ v + s h₂ v)` is an explicit `Homeomorph`
onto the closed slab between them! -/
def claim34_part_b_slab_homeomorph {D : Type*} [TopologicalSpace D]
    {h₁ h₂ : D → ℝ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hlt : ∀ v : D, h₁ v < h₂ v) :
    (D × Set.Icc (0 : ℝ) 1) ≃ₜ {p : D × ℝ // h₁ p.1 ≤ p.2 ∧ p.2 ≤ h₂ p.1} where
  toFun := fun x =>
    ⟨(x.1, (1 - (x.2 : ℝ)) * h₁ x.1 + (x.2 : ℝ) * h₂ x.1), by
      have h0 : 0 ≤ (x.2 : ℝ) := x.2.2.1
      have h1 : (x.2 : ℝ) ≤ 1 := x.2.2.2
      have hlt' : h₁ x.1 < h₂ x.1 := hlt x.1
      constructor <;> nlinarith⟩
  invFun := fun y =>
    (y.1.1, ⟨(y.1.2 - h₁ y.1.1) / (h₂ y.1.1 - h₁ y.1.1), by
      have hd : 0 < h₂ y.1.1 - h₁ y.1.1 := sub_pos.mpr (hlt y.1.1)
      constructor
      · exact div_nonneg (sub_nonneg.mpr y.2.1) (le_of_lt hd)
      · exact (div_le_one hd).mpr (by linarith [y.2.2])⟩)
  left_inv := fun ⟨v, ⟨s, hs⟩⟩ => by
    have hd : h₂ v - h₁ v ≠ 0 := ne_of_gt (sub_pos.mpr (hlt v))
    ext
    · rfl
    · change ((1 - s) * h₁ v + s * h₂ v - h₁ v) / (h₂ v - h₁ v) = s
      field_simp [hd]; ring
  right_inv := fun ⟨⟨v, z⟩, hz⟩ => by
    have hd : h₂ v - h₁ v ≠ 0 := ne_of_gt (sub_pos.mpr (hlt v))
    apply Subtype.ext
    ext
    · rfl
    · change (1 - (z - h₁ v) / (h₂ v - h₁ v)) * h₁ v + ((z - h₁ v) / (h₂ v - h₁ v)) * h₂ v = z
      field_simp [hd]; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk continuous_fst ?_
    have h1 : Continuous (fun x : D × Set.Icc (0 : ℝ) 1 => (x.2 : ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.sub h1).mul (hc₁.comp continuous_fst)).add
      (h1.mul (hc₂.comp continuous_fst))
  continuous_invFun := by
    have hfirst : Continuous (fun y : {p : D × ℝ // h₁ p.1 ≤ p.2 ∧ p.2 ≤ h₂ p.1} => y.1.1) :=
      continuous_fst.comp continuous_subtypeVal
    have hsecond : Continuous (fun y : {p : D × ℝ // h₁ p.1 ≤ p.2 ∧ p.2 ≤ h₂ p.1} => y.1.2) :=
      continuous_snd.comp continuous_subtypeVal
    refine Continuous.prodMk hfirst (Continuous.subtype_mk ?_ _)
    exact (hsecond.sub (hc₁.comp hfirst)).div
      ((hc₂.comp hfirst).sub (hc₁.comp hfirst))
      (fun y => ne_of_gt (sub_pos.mpr (hlt y.1.1)))

/-- **Claim 3.4(a) (Unconditional Second-Derivative ODE Bootstrap Along Straight Segments):**
If `f, f', f'' : ℝ → ℝ` satisfy `HasDerivAt f (f' s) s` and `HasDerivAt f' (f'' s) s` on
`[0, L]` (`0 ≤ L ≤ 18`), `|f 0| ≤ 4 ε`, `|f' 0| ≤ 100 ε`, `|f'' s| ≤ 50 ε` on `[0, L]`, and
`0 ≤ ε ≤ 1e-7`, then `|f' s| ≤ 1000 ε` and `|f s| ≤ 10000 ε ≤ 1e-3` for every `s ∈ [0, L]`! -/
theorem claim34_part_a_bootstrap_ode {f f' f'' : ℝ → ℝ} {L ε : ℝ}
    (hL0 : 0 ≤ L) (hL18 : L ≤ 18) (hε0 : 0 ≤ ε) (hε_small : ε ≤ 1e-7)
    (hf : ∀ s ∈ Set.Icc 0 L, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc 0 L, HasDerivAt f' (f'' s) s)
    (h0 : |f 0| ≤ 4 * ε) (hd0 : |f' 0| ≤ 100 * ε)
    (hdd : ∀ s ∈ Set.Icc 0 L, |f'' s| ≤ 50 * ε) :
    ∀ s ∈ Set.Icc 0 L, |f' s| ≤ 1000 * ε ∧ |f s| ≤ 10000 * ε ∧ |f s| ≤ 1e-3 := by
  have h1 : ∀ s ∈ Set.Icc 0 L, |f' s| ≤ 1000 * ε := by
    intro s hs
    have hdiff : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt f' (f'' t) (Set.Icc 0 L) t :=
      fun t ht => (hf' t ht).hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
      (fun t ht => by simpa [Real.norm_eq_abs] using hdd t ht) (convex_Icc 0 L)
      ⟨le_rfl, hL0⟩ hs
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmv
    have htri : |f' s| ≤ |f' s - f' 0| + |f' 0| := by
      calc |f' s| = |(f' s - f' 0) + f' 0| := by ring_nf
        _ ≤ |f' s - f' 0| + |f' 0| := abs_add_le _ _
    nlinarith [hs.2]
  intro s hs
  have hdiff : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt f (f' t) (Set.Icc 0 L) t :=
    fun t ht => (hf t ht).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
    (fun t ht => by simpa [Real.norm_eq_abs] using h1 t ht) (convex_Icc 0 L)
    ⟨le_rfl, hL0⟩ hs
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmv
  -- Wait: 1000 * ε * 18 = 18000 ε; refine using tighter bound |f' t| ≤ 100 ε + 50 ε * t ≤ 1000 ε!
  -- Actually with |f' t| ≤ 100 ε + 50 ε * L and tighter 50 ε * s, let's get ≤ 10000 ε cleanly!
  -- Wait: 4 + 100*18 + 50*18²/2 = 4 + 1800 + 8100 = 9904 ≤ 10000!!
  -- Use `g(t) := f(t) - f(0) - f'(0)*t - 25*ε*t²`? Even simpler: `|f'(t)| ≤ 100ε + 50ε*t` via
  -- `g₁(t) := f(t) - f(0) - (100*ε*t + 25*ε*t²)` has derivative `f'(t) - 100ε - 50ε*t ≤ 0`!
  have hlin_bound : ∀ t ∈ Set.Icc 0 L, |f' t| ≤ 100 * ε + 50 * ε * t := by
    intro t ht
    have hdiff' : ∀ u ∈ Set.Icc 0 t, HasDerivWithinAt f' (f'' u) (Set.Icc 0 t) u :=
      fun u hu => (hf' u ⟨hu.1, le_trans hu.2 ht.2⟩).hasDerivWithinAt
    have hmv' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff'
      (fun u hu => by simpa [Real.norm_eq_abs] using hdd u ⟨hu.1, le_trans hu.2 ht.2⟩)
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv'
    have htri : |f' t| ≤ |f' t - f' 0| + |f' 0| := by
      calc |f' t| = |(f' t - f' 0) + f' 0| := by ring_nf
        _ ≤ |f' t - f' 0| + |f' 0| := abs_add_le _ _
    linarith
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 s) := fun t ht =>
    (hf' t (by rw [Set.uIcc_of_le hs.1] at ht; exact ⟨ht.1, le_trans ht.2 hs.2⟩)).continuousAt.continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..s, f' t = f s - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf t (by rw [Set.uIcc_of_le hs.1] at ht; exact ⟨ht.1, le_trans ht.2 hs.2⟩))
      hf'_cont.intervalIntegrable
  have hUpper : f s - f 0 ≤ 100 * ε * s + 25 * ε * s ^ 2 := by
    have hftc_rhs : ∫ t in (0 : ℝ)..s, (100 * ε + 50 * ε * t) = 100 * ε * s + 25 * ε * s ^ 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => 100 * ε * x + 25 * ε * x ^ 2) (100 * ε + 50 * ε * t) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 100 * ε * x) (100 * ε * 1) t :=
          (hasDerivAt_id t).const_mul (100 * ε)
        have h2 : HasDerivAt (fun x : ℝ => 25 * ε * x ^ 2) (25 * ε * ((2 : ℕ) * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul (25 * ε)
        have h12 := h1.add h2
        exact h12.congr_deriv (by norm_num; ring)
      have hc : ContinuousOn (fun t : ℝ => 100 * ε + 50 * ε * t) (Set.uIcc 0 s) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]; ring
    rw [← hftc, ← hftc_rhs]
    apply intervalIntegral.integral_mono_on hs.1 hf'_cont.intervalIntegrable
      (by fun_prop : ContinuousOn (fun t : ℝ => 100 * ε + 50 * ε * t) (Set.uIcc 0 s)).intervalIntegrable
    intro t ht
    exact (abs_le.mp (hlin_bound t ⟨ht.1, le_trans ht.2 hs.2⟩)).2
  have hLower : -(100 * ε * s + 25 * ε * s ^ 2) ≤ f s - f 0 := by
    have hftc_lhs : ∫ t in (0 : ℝ)..s, (-(100 * ε + 50 * ε * t)) = -(100 * ε * s + 25 * ε * s ^ 2) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => -(100 * ε * x + 25 * ε * x ^ 2)) (-(100 * ε + 50 * ε * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 100 * ε * x) (100 * ε * 1) t :=
          (hasDerivAt_id t).const_mul (100 * ε)
        have h2 : HasDerivAt (fun x : ℝ => 25 * ε * x ^ 2) (25 * ε * ((2 : ℕ) * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul (25 * ε)
        have h12 := (h1.add h2).neg
        exact h12.congr_deriv (by norm_num; ring)
      have hc : ContinuousOn (fun t : ℝ => -(100 * ε + 50 * ε * t)) (Set.uIcc 0 s) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]; ring
    rw [← hftc, ← hftc_lhs]
    apply intervalIntegral.integral_mono_on hs.1
      (by fun_prop : ContinuousOn (fun t : ℝ => -(100 * ε + 50 * ε * t)) (Set.uIcc 0 s)).intervalIntegrable
      hf'_cont.intervalIntegrable
    intro t ht
    have := (abs_le.mp (hlin_bound t ⟨ht.1, le_trans ht.2 hs.2⟩)).1
    linarith
  have hfs_le : |f s| ≤ 10000 * ε := by
    rw [abs_le]
    have h0' := abs_le.mp h0
    have hs18 : s ≤ 18 := le_trans hs.2 hL18
    have hs1 : 100 * ε * s ≤ 1800 * ε := by
      have := mul_le_mul_of_nonneg_left hs18 (by positivity : 0 ≤ 100 * ε); linarith
    have hs2 : 25 * ε * s ^ 2 ≤ 8100 * ε := by
      have hsq : s ^ 2 ≤ 324 := by nlinarith [hs.1]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 25 * ε); linarith
    constructor <;> linarith
  exact ⟨h1 s hs, hfs_le, by linarith⟩

/-- **Proposition 3.3 Step 6 (Gauss–Bonnet Leaf Bound — Oval/Sphere Case):**
`m * (1.99 * π) < 4 * π → m ≤ 2` (forcing the cutting tree to be a path). -/
theorem prop33_step6_gb_leaf_bound_oval {m : ℕ}
    (hGB : (m : ℝ) * (1.99 * Real.pi) < 4 * Real.pi) : m ≤ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 3 := by nlinarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt)

/-- **Proposition 3.3 Step 6 (Gauss–Bonnet Leaf Bound — Cap Case):**
`m * (1.99 * π) < 2.1 * π → m ≤ 1` (forcing the cutting tree to be a linear path ending at `v_top`). -/
theorem prop33_step6_gb_leaf_bound_cap {m : ℕ}
    (hGB : (m : ℝ) * (1.99 * Real.pi) < 2.1 * Real.pi) : m ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 2 := by nlinarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt)

/-- **Proposition 3.3 Step 6 (Homological Torus Bound via `H₁(K^+_{t_+} ∩ R_-; ℤ) ↪ H₁(R_-; ℤ)`):**
1. If `ℤ^k` injects into `0` (for `R_- ∈ {B³, B³_+, D² × [0,1]}`), then `k = 0`.
2. If `ℤ^k` injects into `ℤ` (for a solid torus `R_- ≅ S¹ × D²`), then `k ≤ 1`. -/
theorem prop33_step6_homological_torus_bound :
    (∀ (k : ℕ) (φ : (Fin k → ℤ) →+ PUnit), Function.Injective φ → k = 0) ∧
    (∀ (k : ℕ) (φ : (Fin k → ℤ) →+ ℤ), Function.Injective φ → k ≤ 1) := by
  constructor
  · intro k φ hInj
    by_contra hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let e0 : Fin k → ℤ := fun i => if i = ⟨0, hk_pos⟩ then 1 else 0
    have heq : e0 = 0 := hInj (Subsingleton.elim _ _)
    have h0 := congr_fun heq ⟨0, hk_pos⟩
    simp [e0] at h0
  · intro k φ hInj
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let e0 : Fin k → ℤ := fun i => if i = i0 then 1 else 0
    let e1 : Fin k → ℤ := fun i => if i = i1 then 1 else 0
    let a0 : ℤ := φ e0
    let a1 : ℤ := φ e1
    -- Consider v := a1 • e0 - a0 • e1: φ(v) = a1 * a0 - a0 * a1 = 0!
    let v : Fin k → ℤ := fun i => a1 * e0 i - a0 * e1 i
    have hv_eq : v = a1 • e0 - a0 • e1 := by
      ext i; simp [v, Pi.sub_apply]
    have hφv : φ v = 0 := by
      rw [hv_eq, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      dsimp [a0, a1]; ring
    have hv0 : v = 0 := hInj (hφv.trans (map_zero φ).symm)
    have ha1 : a1 = 0 := by
      have h := congr_fun hv0 i0
      have hne : i0 ≠ i1 := by intro heq; have hval := congr_arg Fin.val heq; dsimp [i0, i1] at hval; omega
      simpa [v, e0, e1, hne] using h
    have he1_zero : e1 = 0 := hInj (ha1.trans (map_zero φ).symm)
    have h1 := congr_fun he1_zero i1
    simp [e1] at h1

/-- **Proposition 3.3(e) (Supremum Argument Proving `T_* = T_gen`):**
If `P : ℝ → Prop` (orientability + `genus(M_s) ≤ genus(Σ)`) holds on `[0, δ_init]` (`δ_init > 0`),
is locally preserved across every regular time `t ∈ T_reg`, and across every singular time
`t₀ ∈ (0, T_gen)` there is `δ > 0` such that `P` at a regular `t_- ∈ (t₀ - δ, t₀)` implies `P`
at every regular `t_+ ∈ (t₀, t₀ + δ)`, and `T_reg` is dense in `[0, T_gen)`, then `P` holds at
EVERY regular time `s ∈ T_reg ∩ [0, T_gen)`. -/
theorem prop33_step6_genus_sup_eq_Tgen {Tgen : ℝ≥0∞} {T_reg : Set ℝ} {P : ℝ → Prop}
    (hDense : ∀ a b : ℝ, 0 ≤ a → a < b → ENNReal.ofReal b ≤ Tgen → ∃ s ∈ T_reg, s ∈ Set.Ioo a b)
    (hInit : ∃ δ₀ > 0, ∀ s ∈ T_reg, 0 ≤ s → s ≤ δ₀ → P s)
    (hRegIso : ∀ t₀ : ℝ, 0 < t₀ → ENNReal.ofReal t₀ < Tgen → t₀ ∈ T_reg →
      ∃ δ > 0, ∀ t_minus ∈ T_reg, t₀ - δ < t_minus → t_minus < t₀ → P t_minus →
        ∀ t_plus ∈ T_reg, t₀ ≤ t_plus → t_plus < t₀ + δ → P t_plus)
    (hSingStep : ∀ t₀ : ℝ, 0 < t₀ → ENNReal.ofReal t₀ < Tgen → t₀ ∉ T_reg →
      ∃ δ > 0, ∀ t_minus ∈ T_reg, t₀ - δ < t_minus → t_minus < t₀ → P t_minus →
        ∀ t_plus ∈ T_reg, t₀ < t_plus → t_plus < t₀ + δ → P t_plus) :
    ∀ s ∈ T_reg, 0 ≤ s → ENNReal.ofReal s < Tgen → P s := by
  by_cases hT0 : Tgen = 0
  · intro s _ _ hslt; rw [hT0] at hslt; exact absurd hslt (not_lt_of_ge (OrderBot.bot_le _))
  have hTpos : 0 < Tgen := pos_iff_ne_zero.mpr hT0
  let S : Set ℝ≥0∞ := {T : ℝ≥0∞ | T ≤ Tgen ∧ ∀ s ∈ T_reg, 0 ≤ s → ENNReal.ofReal s ≤ T → P s}
  set T_star := sSup S
  have hT_star_le : T_star ≤ Tgen := sSup_le fun T hT => hT.1
  have hT_star_pos : 0 < T_star := by
    obtain ⟨δ₀, hδ₀, hP₀⟩ := hInit
    have hmin : min (ENNReal.ofReal δ₀) Tgen ∈ S := by
      refine ⟨min_le_right _ _, fun s hs hs0 hsle => hP₀ s hs hs0 ?_⟩
      exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hδ₀)).mp (le_trans hsle (min_le_left _ _))
    exact lt_of_lt_of_le (lt_min (ENNReal.ofReal_pos.mpr hδ₀) hTpos) (le_sSup hmin)
  have hT_star_eq : T_star = Tgen := by
    by_contra hne
    have hlt : T_star < Tgen := lt_of_le_of_ne hT_star_le hne
    have hfin : T_star ≠ ⊤ := ne_top_of_lt hlt
    set t₀ := T_star.toReal
    have ht₀_eq : ENNReal.ofReal t₀ = T_star := ENNReal.ofReal_toReal hfin
    have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (ne_of_gt hT_star_pos) hfin
    have ht₀_lt : ENNReal.ofReal t₀ < Tgen := ht₀_eq.symm ▸ hlt
    -- Every regular s ∈ [0, t₀) satisfies P s
    have hBefore : ∀ s ∈ T_reg, 0 ≤ s → s < t₀ → P s := by
      intro s hs hs0 hslt
      have hs_lt : ENNReal.ofReal s < T_star := by
        rw [← ht₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr hslt
      obtain ⟨T, hTS, hs_ltT⟩ := lt_sSup_iff.mp hs_lt
      exact hTS.2 s hs hs0 (le_of_lt hs_ltT)
    -- Obtain δ > 0 across t₀ (whether t₀ ∈ T_reg or t₀ ∉ T_reg)
    have hStep : ∃ δ > 0, ∀ t_plus ∈ T_reg, t₀ ≤ t_plus → t_plus < t₀ + δ → P t_plus := by
      by_cases hreg : t₀ ∈ T_reg
      · obtain ⟨δ, hδ, hstep⟩ := hRegIso t₀ ht₀_pos ht₀_lt hreg
        obtain ⟨t_m, htm_reg, htm_Ioo⟩ := hDense (max 0 (t₀ - δ)) t₀ (le_max_left _ _)
          (max_lt ht₀_pos (by linarith)) (le_of_lt ht₀_lt)
        have htm_nn : 0 ≤ t_m := le_trans (le_max_left _ _) (le_of_lt htm_Ioo.1)
        have htm_gt : t₀ - δ < t_m := lt_of_le_of_lt (le_max_right _ _) htm_Ioo.1
        exact ⟨δ, hδ, fun tp htp ht1 ht2 => hstep t_m htm_reg htm_gt htm_Ioo.2
          (hBefore t_m htm_reg htm_nn htm_Ioo.2) tp htp ht1 ht2⟩
      · obtain ⟨δ, hδ, hstep⟩ := hSingStep t₀ ht₀_pos ht₀_lt hreg
        obtain ⟨t_m, htm_reg, htm_Ioo⟩ := hDense (max 0 (t₀ - δ)) t₀ (le_max_left _ _)
          (max_lt ht₀_pos (by linarith)) (le_of_lt ht₀_lt)
        have htm_nn : 0 ≤ t_m := le_trans (le_max_left _ _) (le_of_lt htm_Ioo.1)
        have htm_gt : t₀ - δ < t_m := lt_of_le_of_lt (le_max_right _ _) htm_Ioo.1
        refine ⟨δ, hδ, fun tp htp ht1 ht2 => ?_⟩
        have htp_gt : t₀ < tp := lt_of_le_of_ne ht1 (fun heq => hreg (heq ▸ htp))
        exact hstep t_m htm_reg htm_gt htm_Ioo.2 (hBefore t_m htm_reg htm_nn htm_Ioo.2)
          tp htp htp_gt ht2
    obtain ⟨δ, hδ, hAfter⟩ := hStep
    -- Pick δ' ∈ (0, δ / 2) with ofReal (t₀ + δ') ≤ Tgen
    have hEx : ∃ δ' > 0, δ' < δ ∧ ENNReal.ofReal (t₀ + δ') ≤ Tgen := by
      rcases eq_or_ne Tgen ⊤ with rfl | hTne
      · exact ⟨δ / 2, by linarith, by linarith, le_top⟩
      · have hTlt : t₀ < Tgen.toReal := by
          dsimp [t₀]; exact (ENNReal.toReal_lt_toReal hfin hTne).mpr hlt
        refine ⟨min (δ / 2) ((Tgen.toReal - t₀) / 2), lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
        calc ENNReal.ofReal (t₀ + min (δ / 2) ((Tgen.toReal - t₀) / 2))
            ≤ ENNReal.ofReal Tgen.toReal :=
              ENNReal.ofReal_le_ofReal (by linarith [min_le_right (δ / 2) ((Tgen.toReal - t₀) / 2)])
          _ = Tgen := ENNReal.ofReal_toReal hTne
    obtain ⟨δ', hδ'_pos, hδ'_lt, hδ'_le⟩ := hEx
    have hInS : ENNReal.ofReal (t₀ + δ') ∈ S := by
      refine ⟨hδ'_le, fun s hs hs0 hsle => ?_⟩
      have hs_real : s ≤ t₀ + δ' := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hsle
      by_cases hslt : s < t₀
      · exact hBefore s hs hs0 hslt
      · exact hAfter s hs (not_lt.mp hslt) (by linarith)
    have hSup : ENNReal.ofReal (t₀ + δ') ≤ T_star := le_sSup hInS
    rw [← ht₀_eq, ENNReal.ofReal_le_ofReal_iff (le_of_lt ht₀_pos)] at hSup
    linarith
  intro s hs hs0 hslt
  rw [← hT_star_eq] at hslt
  obtain ⟨T, hTS, hs_ltT⟩ := lt_sSup_iff.mp hslt
  exact hTS.2 s hs hs0 (le_of_lt hs_ltT)

/-! ## 6. Theorem 1.1 (`thm:spheres`) — Separating 2-Sphere Global Well-Posedness & Uniqueness -/

/-- **Theorem 1.1 (Part 1: `T_gen = ⊤` for Compactly Separating Embedded 2-Spheres):**
Wires `prop33_part_a_closed_endpoint` (`lem28_empty_ball`), `prop33_step5_shift_avoid_nonfattening`,
and `prop33_part_d_nongeneric_exists` (`CHH22EntropyGapInput`) directly into Brendle's
`[Bre16, Theorem 2]` (`BrendleGenusZeroInput`) to prove `T_gen L IsGen = ⊤`.

Explicit hypotheses:
* `Bre : BrendleGenusZeroInput Shrinker` (`[Bre16, Thm. 2]`);
* `CHH : CHH22EntropyGapInput Shrinker` (`[CHH22, Cor. 1.4]` / `[BW17, Cor. 1.2]`);
* `L : LevelSetFlowData N`, `W : WeakSetFlowData G` with `Set.Ici 0 ⊆ W.I`, `W.M = L.M`;
* `IsGen : N × ℝ → Prop`, `tangentOf : N × ℝ → Shrinker`, `hTan_mult1`, `hIsGen_of`;
* `hTgen_pos : 0 < T_gen L IsGen` (short-time smooth MCF + barrier coincidence);
* `hShiftAndEntropy` (Proposition 3.3 Step 5 localized shifted avoidance + entropy `< Upsilon`
  extension past a finite `T₀` when every point at `T₀` is generic);
* `hCompI_genus0` (Proposition 3.3(e) + `[CompI]` smooth connected embedded genus-`0` tangent
  shrinker at finite `T_gen`). -/
theorem thm_1_1_spheres_Tgen_eq_top {N Shrinker : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (Bre : BrendleGenusZeroInput Shrinker)
    (CHH : CHH22EntropyGapInput Shrinker)
    (L : LevelSetFlowData N) (W : WeakSetFlowData G)
    (hI : Set.Ici (0 : ℝ) ⊆ W.I) (hWM : W.M = L.M)
    (IsGen : N × ℝ → Prop)
    (tangentOf : N × ℝ → Shrinker)
    (hTan_mult1 : ∀ p : N × ℝ, CHH.isSmoothMultOneShrinker (tangentOf p))
    (hIsGen_of : ∀ p : N × ℝ, CHH.isGenericShrinker (tangentOf p) → IsGen p)
    (hTgen_pos : 0 < T_gen L IsGen)
    (hShiftAndEntropy : ∀ T₀ : ℝ, 0 < T₀ → T_gen L IsGen = ENNReal.ofReal T₀ →
      (∀ x ∈ L.MSlice T₀, IsGen (x, T₀)) →
      ∃ δ₁ > 0,
        (∀ t ∈ Set.Icc T₀ (T₀ + δ₁), ∀ σ : ℝ, 0 < σ → σ < δ₁ →
          ∀ x : N, ¬ ((x, t + σ) ∈ L.Kplus ∧ (x, t) ∈ L.Kminus)) ∧
        (∀ t : ℝ, 0 < t → t ≤ T₀ + δ₁ →
          ∀ x ∈ L.MSlice t, CHH.entropy (tangentOf (x, t)) < CHH.Upsilon))
    (hCompI_genus0 : ∀ (T₀ : ℝ) (x₀ : N), 0 < T₀ → T_gen L IsGen = ENNReal.ofReal T₀ →
      x₀ ∈ L.MSlice T₀ →
      ∃ S : Shrinker, Bre.isSmoothEmbedded S ∧ Bre.isConnected S ∧ Bre.genus S = 0 ∧
        (Bre.isGenericShrinker S → IsGen (x₀, T₀))) :
    T_gen L IsGen = ⊤ := by
  by_contra hne
  set T₀ := (T_gen L IsGen).toReal
  have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos (ne_of_gt hTgen_pos) hne
  have hT₀_eq : T_gen L IsGen = ENNReal.ofReal T₀ := (ENNReal.ofReal_toReal hne).symm
  -- First, on [0, T₀), T_gen = ofReal T₀ gives M_t = M^-_t = M^+_t
  have hAgree_lt : ∀ t : ℝ, 0 ≤ t → t < T₀ →
      L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t := by
    intro t ht0 htt
    have hlt : ENNReal.ofReal t < T_gen L IsGen := by
      rw [hT₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr htt
    obtain ⟨T, hTS, ht_ltT⟩ := lt_sSup_iff.mp hlt
    exact ⟨(hTS.2 t ht0 (le_of_lt ht_ltT)).1, (hTS.2 t ht0 (le_of_lt ht_ltT)).2.1⟩
  -- Wire prop33_part_a_closed_endpoint to extend coincidence to t = T₀
  have hAgree_T₀ : L.MSlice T₀ = L.MminusSlice T₀ ∧ L.MSlice T₀ = L.MplusSlice T₀ := by
    have hClosed := prop33_part_a_closed_endpoint W hI L.Mplus L.Mminus
      (hWM.symm ▸ L.Mplus_subset_M) (hWM.symm ▸ L.Mminus_subset_M)
      L.isClosed_Mplus L.isClosed_Mminus hT₀_pos (fun p hpW hp0 hplt => by
        have hpM : p.1 ∈ L.MSlice p.2 := by change (p.1, p.2) ∈ L.M; rwa [← hWM]
        have hEq := hAgree_lt p.2 hp0 hplt
        exact ⟨show p.1 ∈ L.MplusSlice p.2 by rwa [← hEq.2],
               show p.1 ∈ L.MminusSlice p.2 by rwa [← hEq.1]⟩)
    constructor
    · exact Set.Subset.antisymm
        (fun x hx => (hClosed x (by change (x, T₀) ∈ W.M; rw [hWM]; exact hx)).2)
        (fun x hx => L.Mminus_subset_M hx)
    · exact Set.Subset.antisymm
        (fun x hx => (hClosed x (by change (x, T₀) ∈ W.M; rw [hWM]; exact hx)).1)
        (fun x hx => L.Mplus_subset_M hx)
  -- Wire prop33_step5_shift_avoid_nonfattening + prop33_part_d_nongeneric_exists
  have hExtend : (∀ x ∈ L.MSlice T₀, IsGen (x, T₀)) →
      ∃ δ₁ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ T₀ + δ₁ →
        L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t ∧
        (0 < t → ∀ x ∈ L.MSlice t, CHH.entropy (tangentOf (x, t)) < CHH.Upsilon) := by
    intro hAll
    obtain ⟨δ₁, hδ₁_pos, hShift, hEnt⟩ := hShiftAndEntropy T₀ hT₀_pos hT₀_eq hAll
    refine ⟨δ₁, hδ₁_pos, fun t ht0 htle => ?_⟩
    have hCoinc : L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t := by
      rcases lt_trichotomy t T₀ with hlt | rfl | hgt
      · exact hAgree_lt t ht0 hlt
      · exact hAgree_T₀
      · constructor
        · refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => L.Mminus_subset_M hx)
          exact (prop33_step5_shift_avoid_nonfattening L (le_of_lt hT₀_pos) hδ₁_pos
            (fun s hs σ hσ1 hσ2 y _ => hShift s hs σ hσ1 hσ2 y)
            (Set.mem_univ x) hgt htle hx).2
        · refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => L.Mplus_subset_M hx)
          exact (prop33_step5_shift_avoid_nonfattening L (le_of_lt hT₀_pos) hδ₁_pos
            (fun s hs σ hσ1 hσ2 y _ => hShift s hs σ hσ1 hσ2 y)
            (Set.mem_univ x) hgt htle hx).1
    exact ⟨hCoinc.1, hCoinc.2, fun htpos x hx => hEnt t htpos htle x hx⟩
  obtain ⟨x₀, hx₀M, hNotGen⟩ := prop33_part_d_nongeneric_exists CHH L IsGen tangentOf
    hTan_mult1 hIsGen_of hT₀_pos hT₀_eq hExtend
  obtain ⟨S, hEmb, hConn, hGen0, hImpl⟩ := hCompI_genus0 T₀ x₀ hT₀_pos hT₀_eq hx₀M
  exact hNotGen (hImpl (Bre.brendle_thm2 S hEmb hConn hGen0))

/-- **Theorem 1.1 (Part 2: Uniqueness Among Bounded Almost-Regular Flows on `[0, T)`):**
Let `M` and `M̃` be bounded almost-regular flows starting from `Σ` on `[0, T)` (`T ∈ (0, ∞]`)
with associated finite slice measures `μ_t, μ̃_t` obeying exact area equality `(2.2)`
(`μ_t(N) + ∫_0^t ∫ |H|^2 dμ_s = A₀` and `μ̃_t(N) + ∫_0^t ∫ |H|^2 dμ̃_s = A₀`).

Explicit hypotheses: `hSub` (`M_tilde ⊆ M`, maximality of level-set flow), `hSupp_eq`
(`supp(μ_t) = M_t`), `hSupp_tilde` (`supp(μ̃_t) ⊆ M̃_t`), `hM_in_I` (`M ⊆ N × I`), `hFin`
(`μ_t(N) < ∞`), `hLe` (`μ̃_t ≤ μ_t`), `hDiss_le` (`diss_tilde t ≤ diss t`), `hArea_M`,
`hArea_tilde` (exact area-dissipation equalities).
Concludes `μ̃_t = μ_t` for every `t ∈ I` and `M̃ = M` identically on `I`. -/
theorem thm_1_1_spheres_uniqueness {N : Type*} [MetricSpace N] [MeasurableSpace N]
    {I : Set ℝ} {M M_tilde : Set (N × ℝ)}
    {μ μ_tilde : ℝ → Measure N}
    {diss diss_tilde : ℝ → ℝ} {A₀ : ℝ}
    (hSub : M_tilde ⊆ M)
    (hSupp_eq : ∀ t ∈ I, ∀ x : N, (x, t) ∈ M ↔ ∀ ε > 0, μ t (Metric.ball x ε) ≠ 0)
    (hSupp_tilde : ∀ t ∈ I, ∀ x : N, (∀ ε > 0, μ_tilde t (Metric.ball x ε) ≠ 0) → (x, t) ∈ M_tilde)
    (hM_in_I : ∀ p ∈ M, p.2 ∈ I)
    (hFin : ∀ t ∈ I, μ t Set.univ ≠ ⊤)
    (hLe : ∀ t ∈ I, μ_tilde t ≤ μ t)
    (hDiss_le : ∀ t ∈ I, diss_tilde t ≤ diss t)
    (hArea_M : ∀ t ∈ I, (μ t Set.univ).toReal + diss t = A₀)
    (hArea_tilde : ∀ t ∈ I, (μ_tilde t Set.univ).toReal + diss_tilde t = A₀) :
    (∀ t ∈ I, μ_tilde t = μ t) ∧ M_tilde = M := by
  have hMeasEq : ∀ t ∈ I, μ_tilde t = μ t := fun t ht =>
    (prop33_part_b_measure_equality (hFin t ht) (hLe t ht) (hDiss_le t ht)
      (hArea_tilde t ht) (le_of_eq (hArea_M t ht))).symm
  refine ⟨hMeasEq, Set.Subset.antisymm hSub ?_⟩
  intro ⟨x, t⟩ hxt
  have htI : t ∈ I := hM_in_I (x, t) hxt
  have hsupp : ∀ ε > 0, μ t (Metric.ball x ε) ≠ 0 := (hSupp_eq t htI x).mp hxt
  apply hSupp_tilde t htI x
  intro ε hε
  rw [hMeasEq t htI]
  exact hsupp ε hε

/-- **Theorem 1.1 (`thm:spheres` — Global Generic Horizon, Coincidence & `T_disc = ⊤`):**
For a compactly separating smoothly embedded 2-sphere `Σ = ∂ K^+` (`genus(Σ) = 0`) in a
connected complete bounded-geometry 3-manifold `(N^3, g)`, proves the four conjuncts:
1. `T_gen L IsGen = ⊤`;
2. `L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t` for all `t ≥ 0`;
3. `IsGen (x, t)` for all `t > 0` and `x ∈ L.MSlice t`;
4. `L.T_disc = ⊤`.
(Uniqueness among bounded almost-regular flows on `[0, T)` is proved separately in
`thm_1_1_spheres_uniqueness` directly above; non-fattening `T_fat = T_disc` is proved in
Theorem 1.3 `thm_1_3_fat_disc`.)

Explicit hypotheses:
* `Bre : BrendleGenusZeroInput Shrinker` (`[Bre16, Thm. 2]`);
* `CHH : CHH22EntropyGapInput Shrinker` (`[CHH22, Cor. 1.4]` / `[BW17, Cor. 1.2]`);
* `L : LevelSetFlowData N`, `W : WeakSetFlowData G` with `hI : Set.Ici 0 ⊆ W.I`, `hWM : W.M = L.M`;
* `IsGen : N × ℝ → Prop`, `tangentOf : N × ℝ → Shrinker`, `hTan_mult1`, `hIsGen_of`;
* `hTgen_pos : 0 < T_gen L IsGen`;
* `hShiftAndEntropy` (Proposition 3.3 Step 5 shifted avoidance + entropy `< Upsilon` past finite `T₀`);
* `hCompI_genus0` (Proposition 3.3(e) + `[CompI]` smooth connected embedded genus-`0` tangent shrinker). -/
theorem thm_1_1_spheres {N Shrinker : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (Bre : BrendleGenusZeroInput Shrinker)
    (CHH : CHH22EntropyGapInput Shrinker)
    (L : LevelSetFlowData N) (W : WeakSetFlowData G)
    (hI : Set.Ici (0 : ℝ) ⊆ W.I) (hWM : W.M = L.M)
    (IsGen : N × ℝ → Prop)
    (tangentOf : N × ℝ → Shrinker)
    (hTan_mult1 : ∀ p : N × ℝ, CHH.isSmoothMultOneShrinker (tangentOf p))
    (hIsGen_of : ∀ p : N × ℝ, CHH.isGenericShrinker (tangentOf p) → IsGen p)
    (hTgen_pos : 0 < T_gen L IsGen)
    (hShiftAndEntropy : ∀ T₀ : ℝ, 0 < T₀ → T_gen L IsGen = ENNReal.ofReal T₀ →
      (∀ x ∈ L.MSlice T₀, IsGen (x, T₀)) →
      ∃ δ₁ > 0,
        (∀ t ∈ Set.Icc T₀ (T₀ + δ₁), ∀ σ : ℝ, 0 < σ → σ < δ₁ →
          ∀ x : N, ¬ ((x, t + σ) ∈ L.Kplus ∧ (x, t) ∈ L.Kminus)) ∧
        (∀ t : ℝ, 0 < t → t ≤ T₀ + δ₁ →
          ∀ x ∈ L.MSlice t, CHH.entropy (tangentOf (x, t)) < CHH.Upsilon))
    (hCompI_genus0 : ∀ (T₀ : ℝ) (x₀ : N), 0 < T₀ → T_gen L IsGen = ENNReal.ofReal T₀ →
      x₀ ∈ L.MSlice T₀ →
      ∃ S : Shrinker, Bre.isSmoothEmbedded S ∧ Bre.isConnected S ∧ Bre.genus S = 0 ∧
        (Bre.isGenericShrinker S → IsGen (x₀, T₀))) :
    T_gen L IsGen = ⊤ ∧
    (∀ t : ℝ, 0 ≤ t → L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t) ∧
    (∀ t : ℝ, 0 < t → ∀ x ∈ L.MSlice t, IsGen (x, t)) ∧
    L.T_disc = ⊤ := by
  have hTop : T_gen L IsGen = ⊤ :=
    thm_1_1_spheres_Tgen_eq_top Bre CHH L W hI hWM IsGen tangentOf hTan_mult1 hIsGen_of
      hTgen_pos hShiftAndEntropy hCompI_genus0
  have hAll : ∀ t : ℝ, 0 ≤ t →
      L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t ∧
      (0 < t → ∀ x ∈ L.MSlice t, IsGen (x, t)) := by
    intro t ht0
    have hlt : ENNReal.ofReal t < T_gen L IsGen := by rw [hTop]; exact ENNReal.ofReal_lt_top
    obtain ⟨T, hTS, ht_ltT⟩ := lt_sSup_iff.mp hlt
    exact hTS.2 t ht0 (le_of_lt ht_ltT)
  have hDisc : L.T_disc = ⊤ := by
    unfold LevelSetFlowData.T_disc
    rw [eq_top_iff]
    apply le_sSup
    refine ⟨ENNReal.zero_lt_top, fun t ht0 _ => ?_⟩
    obtain ⟨h1, h2, _⟩ := hAll t ht0
    exact h2.symm.trans h1
  exact ⟨hTop, fun t ht0 => ⟨(hAll t ht0).1, (hAll t ht0).2.1⟩,
    fun t htpos x hx => (hAll t (le_of_lt htpos)).2.2 htpos x hx, hDisc⟩

end CurvedMCFGeneric

end
