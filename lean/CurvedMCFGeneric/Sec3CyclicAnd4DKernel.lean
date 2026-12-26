module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 3.1 — Lemma 3.1 (`lem:cyclic-closure`) & Lemma 3.2 (`lem:cyclic-brakke`)

Unconditional analytic, measure-theoretic, and topological pillars for Section 3.1:
1. **Lemma 3.1 (`lem:cyclic-closure`):**
   * `lem31_young_pointwise`: Young inequality `2 φ ⟨∇φ, H⟩ ≤ (1/2) φ² ‖H‖² + 2 ‖∇φ‖²`.
   * `lem31_spacetime_L2_bound`: Uniform spacetime `L²`-curvature bound from Brakke testing.
   * `lem31_eucl_first_var_bound`: Euclidean first-variation bound via Nash embedding & Cauchy–Schwarz.
   * `lem31_fatou_ae_finite`: Fatou's lemma (`lintegral_liminf_le`) proving `liminf_i ‖δ V_t^i‖ < ∞`
     for a.e. `t ∈ [a, b]`.
   * `lem31_product_slicing_area`: Product-measure Fubini identity `∫_{K × (1,2)} f = ∫_K f` for `m = 3`.
2. **Lemma 3.2 (`lem:cyclic-brakke`):**
   * `lem32_paraboloid_div_neg`: Exact calibrated curved paraboloid barrier divergence
     `div(e^{-z/ε} ν) ≤ e^{-z/ε}(-2.98 * 4 r² - 0.98 * 49 ε²) / L³ < 0` from `Δ(r²) ≤ 6.02`.
   * `lem32_paraboloid_shift_limit`: Exact `ε ↓ 0` paraboloid shift barrier forcing initial support
     `supp(B)_0 = Σ`.
   * `lem32_bv_L1_slicing_bound`, `lem32_open_slab_bv_limit`, `lem32_t0_L1_decay`, and
     `lem32_initial_measure_sandwich`: Exact BV `L¹`-slicing volume estimate `(ε + √(t + ε²)) A`,
     open-slab `ε ↓ 0` limit `√h * A`, and outer-regular `t = 0` initial measure sandwich.
   * `lem32_4d_trace_hess_lower`, `lem32_4d_quartic_cancel`, `lem32_4d_boxStar_exact`,
     `lem32_4d_pointwise_supersol`, `lem32_4d_cutoff_young_absorption`, `lem32_4d_cutoff_exp_tail`:
     **Unconditional 4D product quartic-kernel supersolution** `□_{4D}^* W ≥ ‖H + V_{4D}‖² W ≥ 0`
     and zero-`H`-leak 4D product cutoff Young absorption & exponential tail on `(Ñ × (0, ∞), g̃ ⊕ dz²)`.
   * `lem32_4d_clearing_out_contra`: Exact `τ ↓ 0` clearing-out contradiction `1 ≤ C M ρ⁻³ e^{-ρ²/(25 τ)}`.
   * `lem32_enhanced_motion_empty_component` & `lem32_supp_Bplus_eq_Mplus`: Empty-ball minimum-time
     proof of enhanced-motion nesting `K(D') ⊆ E` and connectedness/clearing-out proof of `supp(B^+) = M^+`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal Topology

/-! ## 1. Lemma 3.1 (`lem:cyclic-closure`) — Young, First Variation, Fatou, and Product Slicing -/

/-- Pointwise Young inequality used in Lemma 3.1 Step 1:
`2 φ ⟨gφ, H⟩ ≤ (1/2) φ² ‖H‖² + 2 ‖gφ‖²`. -/
theorem lem31_young_pointwise (φ : ℝ) (gφ H : E3) :
    2 * φ * inner ℝ gφ H ≤ (1 / 2) * φ ^ 2 * ‖H‖ ^ 2 + 2 * ‖gφ‖ ^ 2 := by
  have hcs : |inner ℝ gφ H| ≤ ‖gφ‖ * ‖H‖ := abs_real_inner_le_norm gφ H
  have hle : φ * inner ℝ gφ H ≤ |φ| * (‖gφ‖ * ‖H‖) := by
    calc φ * inner ℝ gφ H ≤ |φ * inner ℝ gφ H| := le_abs_self _
      _ = |φ| * |inner ℝ gφ H| := abs_mul _ _
      _ ≤ |φ| * (‖gφ‖ * ‖H‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg φ)
  have hsq : 0 ≤ (|φ| * ‖H‖ / 2 - 2 * ‖gφ‖) ^ 2 := sq_nonneg _
  have habs_sq : |φ| ^ 2 = φ ^ 2 := sq_abs φ
  nlinarith [sq_nonneg (|φ| * ‖H‖ - 2 * ‖gφ‖)]

/-- Lemma 3.1 Step 1: Uniform spacetime `L²`-curvature bound from Brakke testing against `φ²`
and dropping the nonpositive boundary term `-∫ φ² dμ_b ≤ 0`. -/
theorem lem31_spacetime_L2_bound {I_b I_a I_H2 I_grad : ℝ}
    (hIb_nn : 0 ≤ I_b)
    (hBrakke : I_b + I_H2 ≤ I_a + ((1 / 2) * I_H2 + 2 * I_grad)) :
    (1 / 2) * I_H2 ≤ I_a + 2 * I_grad := by
  linarith

/-- Lemma 3.1 Step 1: Euclidean first-variation bound via Nash embedding and Cauchy–Schwarz:
if `0 ≤ H_eucl x ≤ H_int x + m * Λ` on measurable `B'` and `μ B' < ∞`, then
`∫ x in B', H_eucl x ∂μ ≤ √(μ.real B') * √(∫ x in B', (H_int x)^2 ∂μ) + m * Λ * μ.real B'`. -/
theorem lem31_eucl_first_var_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B' : Set α) (hB'_meas : MeasurableSet B') (hB' : μ B' ≠ ⊤)
    (H_eucl H_int : α → ℝ) (m : ℕ) (Λ : ℝ)
    (hH_int_meas : AEStronglyMeasurable H_int (μ.restrict B'))
    (hH_int_sq : Integrable (fun x => (H_int x) ^ 2) (μ.restrict B'))
    (hH_eucl_int : Integrable H_eucl (μ.restrict B'))
    (hBound : ∀ x ∈ B', H_eucl x ≤ H_int x + (m : ℝ) * Λ) :
    ∫ x in B', H_eucl x ∂μ ≤
      Real.sqrt (μ.real B') * Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) +
        (m : ℝ) * Λ * μ.real B' := by
  have : IsFiniteMeasure (μ.restrict B') :=
    ⟨by simpa [Measure.restrict_apply_univ] using hB'.lt_top⟩
  have hC_int : Integrable (fun _ : α => (m : ℝ) * Λ) (μ.restrict B') := integrable_const _
  have hH_int_L1 : Integrable H_int (μ.restrict B') := by
    refine ((integrable_const (1 : ℝ)).add hH_int_sq).mono' hH_int_meas
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (H_int x + 1), sq_nonneg (H_int x - 1)]
  have hle1 : ∫ x in B', H_eucl x ∂μ ≤
      (∫ x in B', H_int x ∂μ) + (m : ℝ) * Λ * μ.real B' := by
    have hstep : ∫ x in B', H_eucl x ∂μ ≤ ∫ x in B', (H_int x + (m : ℝ) * Λ) ∂μ := by
      refine integral_mono_ae hH_eucl_int (hH_int_L1.add hC_int) ?_
      filter_upwards [ae_restrict_mem hB'_meas] with x hx
      exact hBound x hx
    rw [integral_add hH_int_L1 hC_int, setIntegral_const, smul_eq_mul, mul_comm (μ.real B')] at hstep
    exact hstep
  -- Cauchy-Schwarz: ∫_{B'} H_int ≤ √(μ.real B') * √(∫_{B'} H_int²)
  have hCS : ∫ x in B', H_int x ∂μ ≤
      Real.sqrt (μ.real B') * Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) := by
    have h1_memLp : MemLp (fun _ : α => (1 : ℝ)) 2 (μ.restrict B') := memLp_const 1
    have hmul_int : Integrable (fun x => (1 : ℝ) * H_int x) (μ.restrict B') := by
      simpa using hH_int_L1
    -- Direct algebraic Cauchy-Schwarz via 0 ≤ ∫ (t * 1 - H_int)² for every t ∈ ℝ!
    by_cases hI2 : ∫ x in B', (H_int x) ^ 2 ∂μ = 0
    · have h0 : ∫ x in B', H_int x ∂μ ≤ 0 := by
        -- For every ε > 0, H_int ≤ ε / 2 + H_int² / (2 ε)
        by_contra hpos
        push Not at hpos
        have hvol_pos : 0 < μ.real B' := by
          by_contra hle0
          have hvol0 : μ.real B' = 0 := le_antisymm (not_lt.mp hle0) ENNReal.toReal_nonneg
          have hμ0 : μ B' = 0 := (ENNReal.toReal_eq_zero_iff _).mp hvol0 |>.resolve_right hB'
          have hzero : ∫ x in B', H_int x ∂μ = 0 := by simp [Measure.restrict_eq_zero.mpr hμ0]
          linarith
        set ε := (∫ x in B', H_int x ∂μ) / (2 * μ.real B')
        have hε : 0 < ε := by positivity
        have hpt : ∫ x in B', H_int x ∂μ ≤
            ∫ x in B', (ε + (H_int x) ^ 2 / (4 * ε)) ∂μ := by
          refine integral_mono hH_int_L1 ((integrable_const ε).add (hH_int_sq.div_const _)) ?_
          intro x
          have hsq : 0 ≤ (H_int x / (2 * Real.sqrt ε) - Real.sqrt ε) ^ 2 := sq_nonneg _
          have hsqrt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
          have hne : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
          have hid : (H_int x / (2 * Real.sqrt ε) - Real.sqrt ε) ^ 2 =
              (H_int x) ^ 2 / (4 * ε) - H_int x + ε := by
            field_simp [hne]; rw [show (Real.sqrt ε) ^ 2 = ε from hsqrt]; ring
          linarith
        rw [integral_add (integrable_const ε) (hH_int_sq.div_const _), setIntegral_const,
          smul_eq_mul, integral_div, hI2, zero_div, add_zero] at hpt
        have hcalc : μ.real B' * ε = (∫ x in B', H_int x ∂μ) / 2 := by
          dsimp [ε]; field_simp [ne_of_gt hvol_pos]
        linarith
      rw [hI2, Real.sqrt_zero, mul_zero]; exact h0
    · have hI2_nn : 0 ≤ ∫ x in B', (H_int x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
      have hI2_pos : 0 < ∫ x in B', (H_int x) ^ 2 ∂μ := lt_of_le_of_ne hI2_nn (Ne.symm hI2)
      by_cases hV0 : μ.real B' = 0
      · have hμ0 : μ B' = 0 := (ENNReal.toReal_eq_zero_iff _).mp hV0 |>.resolve_right hB'
        simp [Measure.restrict_eq_zero.mpr hμ0]
      · have hV_pos : 0 < μ.real B' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
        set t := Real.sqrt ((∫ x in B', (H_int x) ^ 2 ∂μ) / μ.real B')
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hI2_pos hV_pos)
        have hpt : ∫ x in B', H_int x ∂μ ≤
            ∫ x in B', (t / 2 + (H_int x) ^ 2 / (2 * t)) ∂μ := by
          refine integral_mono hH_int_L1 ((integrable_const _).add (hH_int_sq.div_const _)) ?_
          intro x
          have hsq : 0 ≤ (H_int x - t) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (H_int x - t) ^ 2 / (2 * t) := div_nonneg hsq (by positivity)
          have hid : t / 2 + (H_int x) ^ 2 / (2 * t) - H_int x = (H_int x - t) ^ 2 / (2 * t) := by
            field_simp [ne_of_gt ht_pos]; ring
          linarith
        rw [integral_add (integrable_const _) (hH_int_sq.div_const _), setIntegral_const,
          smul_eq_mul, integral_div] at hpt
        have ht_sq : t ^ 2 = (∫ x in B', (H_int x) ^ 2 ∂μ) / μ.real B' :=
          Real.sq_sqrt (le_of_lt (div_pos hI2_pos hV_pos))
        have hrhs : μ.real B' * (t / 2) + (∫ x in B', (H_int x) ^ 2 ∂μ) / (2 * t) =
            Real.sqrt (μ.real B') * Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) := by
          have h1 : t = Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) / Real.sqrt (μ.real B') := by
            dsimp [t]; exact Real.sqrt_div hI2_nn _
          have hsqV : Real.sqrt (μ.real B') ^ 2 = μ.real B' := Real.sq_sqrt (le_of_lt hV_pos)
          have hsqI : Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) ^ 2 = ∫ x in B', (H_int x) ^ 2 ∂μ :=
            Real.sq_sqrt (le_of_lt hI2_pos)
          have hVne : Real.sqrt (μ.real B') ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hV_pos)
          have hIne : Real.sqrt (∫ x in B', (H_int x) ^ 2 ∂μ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hI2_pos)
          rw [h1]; field_simp [hVne, hIne]; nlinarith [hsqV, hsqI]
        linarith
  linarith

/-- **Lemma 3.1 Step 1 (Fatou's Lemma → a.e. Finite Euclidean First Variation):**
If `f_i : ℝ → ℝ≥0∞` are measurable with uniform integral ceiling `∫_a^b f_i(t) dt ≤ C < ∞`,
then `∫_a^b liminf_i f_i(t) dt ≤ C < ∞` and `liminf_i f_i(t) < ∞` for a.e. `t ∈ [a, b]`. -/
theorem lem31_fatou_ae_finite (f : ℕ → ℝ → ℝ≥0∞) (a b : ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hf_meas : ∀ i : ℕ, Measurable (f i))
    (hBound : ∀ i : ℕ, ∫⁻ t in Set.Icc a b, f i t ∂volume ≤ C) :
    (∫⁻ t in Set.Icc a b, Filter.liminf (fun i : ℕ => f i t) atTop ∂volume ≤ C) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), Filter.liminf (fun i : ℕ => f i t) atTop < ⊤) := by
  have hFatou : ∫⁻ t in Set.Icc a b, Filter.liminf (fun i : ℕ => f i t) atTop ∂volume ≤
      Filter.liminf (fun i : ℕ => ∫⁻ t in Set.Icc a b, f i t ∂volume) atTop :=
    lintegral_liminf_le hf_meas
  have hLimLe : Filter.liminf (fun i : ℕ => ∫⁻ t in Set.Icc a b, f i t ∂volume) atTop ≤ C :=
    Filter.liminf_le_of_le (by isBoundedDefault) (fun b' hb' => by
      obtain ⟨i, hi⟩ := hb'.exists
      exact le_trans hi (hBound i))
  have hIntLe : ∫⁻ t in Set.Icc a b, Filter.liminf (fun i : ℕ => f i t) atTop ∂volume ≤ C :=
    le_trans hFatou hLimLe
  refine ⟨hIntLe, ?_⟩
  have hlt : ∫⁻ t in Set.Icc a b, Filter.liminf (fun i : ℕ => f i t) atTop ∂volume ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hIntLe hC.lt_top)
  have hae := ae_lt_top (Measurable.liminf hf_meas) hlt
  exact hae

/-- **Lemma 3.1(2) (Product Slicing Integral Identity for `m = 3`):**
For a product measure `μ.prod volume` and any measurable `f : W₀ → ℝ≥0∞`,
`∫⁻ p in K ×ˢ Ioo 1 2, f p.1 ∂(μ.prod volume) = ∫⁻ x in K, f x ∂μ`. -/
theorem lem31_product_slicing_area {W₀ : Type*} [MeasurableSpace W₀]
    (μ : Measure W₀) [SFinite μ] (K : Set W₀) (_hK : MeasurableSet K)
    (f : W₀ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in K ×ˢ Set.Ioo (1 : ℝ) 2, f p.1 ∂(μ.prod volume) =
      ∫⁻ x in K, f x ∂μ := by
  rw [← Measure.prod_restrict, lintegral_prod (fun p : W₀ × ℝ => f p.1)
    (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-! ## 2. Lemma 3.2 — Calibrated Paraboloid Barrier & BV `L¹`-Slicing Bounds -/

/-- **Lemma 3.2 (Calibrated Curved Paraboloid Barrier):**
On `G_ε` where Hessian comparison gives `Δ_{g̃}(r²) ≤ 6.02` (`r ≤ r̃_0`),
for every `r ≥ 0`, `ε > 0`, `z ∈ ℝ`,
`div(e^{-z/ε} ν) ≤ e^{-z/ε} (-2.98 * 4 r² - 0.98 * 49 ε²) / L³ < 0`. -/
theorem lem32_paraboloid_div_neg {Δr2 r z ε : ℝ}
    (hΔ : Δr2 ≤ 6.02) (hε : 0 < ε) :
    paraboloidDiv Δr2 r z ε ≤
      Real.exp (-z / ε) * (-2.98 * (4 * r ^ 2) - 0.98 * (49 * ε ^ 2)) /
        (Real.sqrt (4 * r ^ 2 + 49 * ε ^ 2)) ^ 3 ∧
    paraboloidDiv Δr2 r z ε < 0 := by
  set L := Real.sqrt (4 * r ^ 2 + 49 * ε ^ 2) with hL_def
  have hL2_pos : 0 < 4 * r ^ 2 + 49 * ε ^ 2 := by positivity
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hL_sq : L ^ 2 = 4 * r ^ 2 + 49 * ε ^ 2 := Real.sq_sqrt (le_of_lt hL2_pos)
  have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  have hexp_pos : 0 < Real.exp (-z / ε) := Real.exp_pos _
  have hrew : paraboloidDiv Δr2 r z ε =
      Real.exp (-z / ε) * ((Δr2 - 9) * (4 * r ^ 2) + (Δr2 - 7) * (49 * ε ^ 2)) / L ^ 3 := by
    unfold paraboloidDiv
    rw [← hL_def]
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    field_simp [hL_ne]
    nlinarith [hL_sq]
  have hnum_le : (Δr2 - 9) * (4 * r ^ 2) + (Δr2 - 7) * (49 * ε ^ 2) ≤
      -2.98 * (4 * r ^ 2) - 0.98 * (49 * ε ^ 2) := by
    nlinarith [sq_nonneg r, sq_pos_of_pos hε]
  have hnum_neg : -2.98 * (4 * r ^ 2) - 0.98 * (49 * ε ^ 2) < 0 := by
    nlinarith [sq_nonneg r, sq_pos_of_pos hε]
  constructor
  · rw [hrew]
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left hnum_le (le_of_lt hexp_pos)
    · exact le_of_lt hL3_pos
  · rw [hrew]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hexp_pos (lt_of_le_of_lt hnum_le hnum_neg)) hL3_pos

/-- **Lemma 3.2 (Paraboloid Shift Limit as `ε ↓ 0`):**
If for every `ε > 0`, `Γ^ε_t` avoids `{(x, z) | d(x, x₀)² + 7 ε z < R² - 7 t}`, then for
every `t ∈ [0, R²/7)`, `r₁ ∈ (0, √(R² - 7 t))`, and `z₂ > 0`, there exists `ε_* > 0` such that
for all `ε ∈ (0, ε_*)`, `B(x₀, r₁) × (0, z₂)` lies inside the avoided paraboloid. -/
theorem lem32_paraboloid_shift_limit {N : Type*} [MetricSpace N]
    {x₀ : N} {R t r₁ z₂ : ℝ}
    (ht : 7 * t < R ^ 2) (hr₁_nn : 0 ≤ r₁) (hr₁_lt : r₁ < Real.sqrt (R ^ 2 - 7 * t))
    (hz₂ : 0 < z₂) :
    ∃ ε_star > 0, ∀ ε : ℝ, 0 < ε → ε < ε_star →
      ∀ (x : N) (z : ℝ), dist x x₀ < r₁ → z < z₂ →
        (dist x x₀) ^ 2 + 7 * ε * z < R ^ 2 - 7 * t := by
  have hr₁_sq : r₁ ^ 2 < R ^ 2 - 7 * t := by
    have hsq := Real.sq_sqrt (show 0 ≤ R ^ 2 - 7 * t by linarith)
    nlinarith [Real.sqrt_nonneg (R ^ 2 - 7 * t)]
  refine ⟨(R ^ 2 - 7 * t - r₁ ^ 2) / (7 * z₂), by positivity, fun ε hε hε_lt x z hx hz => ?_⟩
  have hdx_sq : (dist x x₀) ^ 2 < r₁ ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := x₀)]
  have h7 : 7 * ε * z < R ^ 2 - 7 * t - r₁ ^ 2 := by
    have h1 : 7 * ε * z < 7 * ε * z₂ := by nlinarith
    have h2 : 7 * ε * z₂ < R ^ 2 - 7 * t - r₁ ^ 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 7 * z₂)).mp hε_lt
      linarith
    linarith
  linarith

/-- **Lemma 3.2 (Exact BV `L¹`-Slicing Volume Estimate):**
From the trace-jump bound `jump ≤ ε A`, dissipation bound `diss ≤ A`, slab area bound
`area ≤ (t / ε + ε) A`, and Cauchy–Schwarz `L1 ≤ jump + √diss * √(ε * area)`,
we obtain `L1 ≤ (ε + √(t + ε²)) A`. -/
theorem lem32_bv_L1_slicing_bound {ε t A jump diss area L1 : ℝ}
    (hε : 0 < ε) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hjump : jump ≤ ε * A)
    (_hdiss_nn : 0 ≤ diss) (hdiss : diss ≤ A)
    (_harea_nn : 0 ≤ area) (harea : area ≤ (t / ε + ε) * A)
    (hCS : L1 ≤ jump + Real.sqrt diss * Real.sqrt (ε * area)) :
    L1 ≤ (ε + Real.sqrt (t + ε ^ 2)) * A := by
  have h1 : Real.sqrt diss ≤ Real.sqrt A := Real.sqrt_le_sqrt hdiss
  have h2 : ε * area ≤ (t + ε ^ 2) * A := by
    have hmul := mul_le_mul_of_nonneg_left harea (le_of_lt hε)
    have hEq : ε * ((t / ε + ε) * A) = (t + ε ^ 2) * A := by
      field_simp [ne_of_gt hε]
    linarith
  have h3 : Real.sqrt (ε * area) ≤ Real.sqrt ((t + ε ^ 2) * A) := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt diss * Real.sqrt (ε * area) ≤ Real.sqrt A * Real.sqrt ((t + ε ^ 2) * A) :=
    mul_le_mul h1 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h5 : Real.sqrt A * Real.sqrt ((t + ε ^ 2) * A) = Real.sqrt (t + ε ^ 2) * A := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ t + ε ^ 2), ← mul_assoc,
      mul_comm (Real.sqrt A) (Real.sqrt (t + ε ^ 2)), mul_assoc, Real.mul_self_sqrt hA]
  linarith

/-- **Open-slab BV extinction limit (Lemma 3.2 & Theorem 1.3(2)):**
If `vol ≤ (ε + √(h + 2 ε + ε²)) * A` for every `ε > 0`, then `vol ≤ √h * A`. -/
theorem lem32_open_slab_bv_limit {vol h A : ℝ} (_hh : 0 ≤ h) (_hA : 0 ≤ A)
    (hbound : ∀ ε : ℝ, 0 < ε → vol ≤ (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * A) :
    vol ≤ Real.sqrt h * A := by
  have hlim : Tendsto (fun ε : ℝ => (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt h * A)) := by
    have hc : Continuous (fun ε : ℝ => (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * A) := by fun_prop
    have h0 : Tendsto (fun ε : ℝ => (ε + Real.sqrt (h + 2 * ε + ε ^ 2)) * A)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (((0 : ℝ) + Real.sqrt (h + 2 * 0 + 0 ^ 2)) * A)) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)

/-! ## 3. Lemma 3.2 — Unconditional 4D Product Quartic-Kernel Supersolution & Clearing-Out -/

section Product4DKernel

/-- Helper: Orthonormal basis on `E4` formed by `{e₁, e₂, e₃, n}` of a `SurfaceFrame4D`,
giving exact Parseval identity `∑_{a=1}^3 ⟨v, e_a⟩² + ⟨v, n⟩² = ‖v‖²` for every `v : E4`. -/
private lemma parseval_4d {K₀ r₀ r u : ℝ} (F : SurfaceFrame4D K₀ r₀ r u) (v : E4) :
    (inner ℝ v F.e₁) ^ 2 + (inner ℝ v F.e₂) ^ 2 + (inner ℝ v F.e₃) ^ 2 +
      (inner ℝ v F.n) ^ 2 = ‖v‖ ^ 2 := by
  let vec : Fin 4 → E4 := ![F.e₁, F.e₂, F.e₃, F.n]
  have hortho : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vec, F.he₁, F.he₂, F.he₃, F.hn,
        F.he₁₂, F.he₁₃, F.he₂₃, F.he₁n, F.he₂n, F.he₃n,
        real_inner_comm]
  have hfin : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simp [E4]
  let b0 : Module.Basis (Fin 4) ℝ E4 := basisOfOrthonormalOfCardEqFinrank hortho hfin
  have hb0_coe : ∀ i : Fin 4, b0 i = vec i := fun i => by simp [b0]
  have hb0_ortho : Orthonormal ℝ b0 := by
    have hfun : (b0 : Fin 4 → E4) = vec := funext hb0_coe
    rwa [hfun]
  let b : OrthonormalBasis (Fin 4) ℝ E4 := b0.toOrthonormalBasis hb0_ortho
  have hsum := b.sum_sq_inner_right v
  rw [Fin.sum_univ_four] at hsum
  have hb0' : b 0 = F.e₁ := by simp [b, b0, vec]
  have hb1' : b 1 = F.e₂ := by simp [b, b0, vec]
  have hb2' : b 2 = F.e₃ := by simp [b, b0, vec]
  have hb3' : b 3 = F.n := by simp [b, b0, vec]
  rw [hb0', hb1', hb2', hb3'] at hsum
  simpa [real_inner_comm] using hsum

/-- Helper: Because `H ⊥ e₁, e₂, e₃` and `{e₁, e₂, e₃, n}` is an orthonormal basis of `E4`,
`H = ⟨H, n⟩ • n` and `⟨H, v⟩ = ⟨H, normalProj4D n v⟩`. -/
private lemma meanCurv_eq_normal_4d {K₀ r₀ r u : ℝ} (F : SurfaceFrame4D K₀ r₀ r u) :
    F.H = (inner ℝ F.H F.n) • F.n := by
  have hnorm_sq : ‖F.H - (inner ℝ F.H F.n) • F.n‖ ^ 2 = 0 := by
    rw [← parseval_4d F (F.H - (inner ℝ F.H F.n) • F.n)]
    simp [inner_sub_left, inner_smul_left, F.hH₁, F.hH₂, F.hH₃,
      F.he₁n, F.he₂n, F.he₃n, real_inner_comm, F.hn]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Norm of `eVertical4D` is `1`. -/
lemma norm_eVertical4D : ‖eVertical4D‖ = 1 := by
  simp [eVertical4D]

/-- Exact norm-squared of `∇ F = f'(r) ∂_r + 2 u ∂_z`:
`‖∇ F‖² = (f'(r))² + 4 u²` (using `∂_r ⊥ ∂_z`). -/
theorem lem32_4d_gradF_norm_sq {K₀ r₀ r u : ℝ} (F : SurfaceFrame4D K₀ r₀ r u) :
    ‖gradF4D K₀ r u F.radDir‖ ^ 2 = (fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2 := by
  unfold gradF4D
  rw [norm_add_sq_real, norm_smul, norm_smul, F.hradDir, norm_eVertical4D,
    inner_smul_left, inner_smul_right, F.hradDir_horiz]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs]
  ring

/-- **Lemma 3.2 (4D Quartic Cancellation):**
`(z - z₀)²` cancels identically in `4 (f(r) + u²) - (f'(r)² + 4 u²) = 4 f(r) - f'(r)² ≥ 8 K₀ r⁴`
whenever `0 ≤ K₀` and `K₀ r² ≤ 1/100`. -/
theorem lem32_4d_quartic_cancel {K₀ r u : ℝ}
    (hK₀ : 0 ≤ K₀) (hKr : K₀ * r ^ 2 ≤ 1 / 100) :
    4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2) =
      12 * K₀ * r ^ 4 - 16 * K₀ ^ 2 * r ^ 6 ∧
    8 * K₀ * r ^ 4 ≤ 4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2) := by
  have heq : 4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2) =
      12 * K₀ * r ^ 4 - 16 * K₀ ^ 2 * r ^ 6 := by
    unfold fQuad fQuadDeriv; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have h16 : 16 * K₀ ^ 2 * r ^ 6 = 16 * (K₀ * r ^ 2) * (K₀ * r ^ 4) := by ring
  rw [h16]
  have hKr4 : 0 ≤ K₀ * r ^ 4 := mul_nonneg hK₀ hr4
  nlinarith

/-- **Lemma 3.2 (4D Hypersurface Hessian Trace Lower Bound):**
On any smooth 3-hypersurface `Γ ⊂ Ñ × ℝ` with unit normal `n = n_N + β ∂_z` (`‖n_N‖² + β² = 1`),
`tr_Γ Hess(f(r) + u²) ≥ 6 - 26 K₀ r²` whenever `0 ≤ K₀` and `K₀ r² ≤ 1/100`. -/
theorem lem32_4d_trace_hess_lower {K₀ r₀ r u : ℝ} (F : SurfaceFrame4D K₀ r₀ r u)
    (hK₀ : 0 ≤ K₀) (hKr : K₀ * r ^ 2 ≤ 1 / 100) :
    6 - 26 * K₀ * r ^ 2 ≤
      hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
      hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
      hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃ := by
  set x := K₀ * r ^ 2 with hx_def
  have hx0 : 0 ≤ x := mul_nonneg hK₀ (sq_nonneg r)
  have h1m2x : 0 ≤ 1 - 2 * x := by linarith
  -- Horizontal component of unit normal n: ‖n - β e_z‖² = 1 - β²
  set β := inner ℝ F.n eVertical4D with hβ_def
  have hnh_sq : ‖F.n - β • eVertical4D‖ ^ 2 = 1 - β ^ 2 := by
    rw [norm_sub_sq_real, F.hn, norm_smul, norm_eVertical4D, inner_smul_right,
      Real.norm_eq_abs, mul_one, sq_abs, ← hβ_def]
    ring
  have hβ_le : 0 ≤ 1 - β ^ 2 := by linarith [sq_nonneg ‖F.n - β • eVertical4D‖]
  -- From Parseval for eVertical4D: ∑_{a=1}^3 ⟨e_z, e_a⟩² = 1 - β²
  have hez_sum : (inner ℝ eVertical4D F.e₁) ^ 2 + (inner ℝ eVertical4D F.e₂) ^ 2 +
      (inner ℝ eVertical4D F.e₃) ^ 2 = 1 - β ^ 2 := by
    have hp := parseval_4d F eVertical4D
    rw [norm_eVertical4D, one_pow] at hp
    have hcomm : inner ℝ eVertical4D F.n = β := real_inner_comm _ _
    rw [hcomm] at hp
    linarith
  -- From Parseval for radDir: ∑_{a=1}^3 ⟨∂_r, e_a⟩² ≤ 1
  have hrad_sum : (inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 +
      (inner ℝ F.radDir F.e₃) ^ 2 ≤ 1 := by
    have hp := parseval_4d F F.radDir
    rw [F.hradDir, one_pow] at hp
    nlinarith [sq_nonneg (inner ℝ F.radDir F.n)]
  -- Upper bound on hess_r2_horiz F.n
  have hn_hess : F.hess_r2_horiz F.n ≤ (2 + x) * (1 - β ^ 2) := by
    have hc := (F.hess_r2_comp F.n).2
    change F.hess_r2_horiz F.n ≤ (2 + K₀ * r ^ 2) * ‖F.n - (inner ℝ F.n eVertical4D) • eVertical4D‖ ^ 2 at hc
    rw [← hβ_def, hnh_sq, ← hx_def] at hc
    exact hc
  -- Lower bound on ∑_{a=1}^3 hess_r2_horiz F.e_a
  have htr_sub : 6 - 3 * x - (2 + x) * (1 - β ^ 2) ≤
      F.hess_r2_horiz F.e₁ + F.hess_r2_horiz F.e₂ + F.hess_r2_horiz F.e₃ := by
    have htr := F.hess_r2_trace_eq
    rw [show 3 * K₀ * r ^ 2 = 3 * x by rw [hx_def]; ring] at htr
    linarith
  unfold hessF4D
  have hmul_tr : (1 - 2 * x) * (6 - 3 * x - (2 + x) * (1 - β ^ 2)) ≤
      (1 - 2 * x) * (F.hess_r2_horiz F.e₁ + F.hess_r2_horiz F.e₂ + F.hess_r2_horiz F.e₃) :=
    mul_le_mul_of_nonneg_left htr_sub h1m2x
  have hrad_term : 8 * x * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 +
      (inner ℝ F.radDir F.e₃) ^ 2) ≤ 8 * x := by
    nlinarith
  have hkey : (1 - 2 * x) * (6 - 3 * x - (2 + x) * (1 - β ^ 2)) - 8 * x + 2 * (1 - β ^ 2) =
      6 - 23 * x + 6 * x ^ 2 + (3 * x + 2 * x ^ 2) * (1 - β ^ 2) := by ring
  have hpos_extra : 0 ≤ 6 * x ^ 2 + (3 * x + 2 * x ^ 2) * (1 - β ^ 2) := by
    nlinarith [sq_nonneg x]
  have hgoal_rew :
      (1 - 2 * K₀ * r ^ 2) * F.hess_r2_horiz F.e₁ - 8 * K₀ * r ^ 2 * (inner ℝ F.radDir F.e₁) ^ 2 +
        2 * (inner ℝ eVertical4D F.e₁) ^ 2 +
      ((1 - 2 * K₀ * r ^ 2) * F.hess_r2_horiz F.e₂ - 8 * K₀ * r ^ 2 * (inner ℝ F.radDir F.e₂) ^ 2 +
        2 * (inner ℝ eVertical4D F.e₂) ^ 2) +
      ((1 - 2 * K₀ * r ^ 2) * F.hess_r2_horiz F.e₃ - 8 * K₀ * r ^ 2 * (inner ℝ F.radDir F.e₃) ^ 2 +
        2 * (inner ℝ eVertical4D F.e₃) ^ 2) =
      (1 - 2 * x) * (F.hess_r2_horiz F.e₁ + F.hess_r2_horiz F.e₂ + F.hess_r2_horiz F.e₃) -
        8 * x * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 +
          (inner ℝ F.radDir F.e₃) ^ 2) +
        2 * ((inner ℝ eVertical4D F.e₁) ^ 2 + (inner ℝ eVertical4D F.e₂) ^ 2 +
          (inner ℝ eVertical4D F.e₃) ^ 2) := by
    rw [hx_def]; ring
  rw [hgoal_rew, hez_sum]
  rw [show 26 * K₀ * r ^ 2 = 26 * x by rw [hx_def]; ring]
  linarith

/-- **Lemma 3.2 (Exact 4D Conjugate-Heat Identity):**
Exact algebraic expansion of `□_{4D}^* W` along a 3-dimensional hypersurface `Γ ⊂ Ñ × ℝ`. -/
theorem lem32_4d_boxStar_exact {K₀ r₀ r u τ : ℝ} (F : SurfaceFrame4D K₀ r₀ r u) (hτ : 0 < τ) :
    boxStar4D F τ = wKernel4D K₀ r u τ *
      (‖F.H + VDrift4D τ F‖ ^ 2 +
        (4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2)) / (16 * τ ^ 2) +
        22 * K₀ +
        (hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
         hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
         hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃ - 6) / (4 * τ)) := by
  set gF := gradF4D K₀ r u F.radDir with hgF_def
  set W := wKernel4D K₀ r u τ with hW_def
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  -- Parseval on gF: ∑_{a=1}^3 ⟨gF, e_a⟩² = ‖gF‖² - ⟨gF, n⟩²
  have hP := parseval_4d F gF
  have hgF_sq : ‖gF‖ ^ 2 = (fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2 := lem32_4d_gradF_norm_sq F
  -- Expand ‖H + V_{4D}‖² using H = ⟨H, n⟩ • n and V_{4D} = (1/(4τ)) ⟨gF, n⟩ • n
  have hV_norm_sq : ‖VDrift4D τ F‖ ^ 2 = (1 / (16 * τ ^ 2)) * (inner ℝ gF F.n) ^ 2 := by
    unfold VDrift4D normalProj4D
    rw [← hgF_def, norm_smul, norm_smul, F.hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_abs]
    field_simp [hτ_ne]; ring
  have hHV_inner : inner ℝ F.H (VDrift4D τ F) = (1 / (4 * τ)) * inner ℝ gF F.H := by
    unfold VDrift4D normalProj4D
    rw [← hgF_def, inner_smul_right, inner_smul_right]
    have hH_eq := meanCurv_eq_normal_4d F
    conv_rhs => rw [hH_eq, inner_smul_right]
    ring
  have hHV_sq : ‖F.H + VDrift4D τ F‖ ^ 2 =
      ‖F.H‖ ^ 2 + 2 * ((1 / (4 * τ)) * inner ℝ gF F.H) +
        (1 / (16 * τ ^ 2)) * (inner ℝ gF F.n) ^ 2 := by
    rw [norm_add_sq_real, hHV_inner, hV_norm_sq]
  have hgradW_inner : inner ℝ (gradW4D K₀ r u τ F.radDir) F.H =
      (-(1 / (4 * τ)) * W) * inner ℝ gF F.H := by
    unfold gradW4D
    rw [← hgF_def, ← hW_def, inner_smul_left]
    simp
  unfold boxStar4D dtAmbW4D hessW4D
  rw [hgradW_inner, hHV_sq, ← hgF_def, ← hW_def]
  have htan : (inner ℝ gF F.e₁) ^ 2 + (inner ℝ gF F.e₂) ^ 2 + (inner ℝ gF F.e₃) ^ 2 =
      ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2) - (inner ℝ gF F.n) ^ 2 := by
    linarith
  have hlin :
      ((1 / (16 * τ ^ 2)) * (inner ℝ gF F.e₁) ^ 2 -
          (1 / (4 * τ)) * hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁) * W +
      ((1 / (16 * τ ^ 2)) * (inner ℝ gF F.e₂) ^ 2 -
          (1 / (4 * τ)) * hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂) * W +
      ((1 / (16 * τ ^ 2)) * (inner ℝ gF F.e₃) ^ 2 -
          (1 / (4 * τ)) * hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃) * W =
      W * ((1 / (16 * τ ^ 2)) * ((inner ℝ gF F.e₁) ^ 2 + (inner ℝ gF F.e₂) ^ 2 +
            (inner ℝ gF F.e₃) ^ 2) -
        (1 / (4 * τ)) * (hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
          hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
          hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃)) := by ring
  rw [hlin, htan]
  field_simp [hτ_ne]
  ring

/-- **Lemma 3.2 (Unconditional 4D Product Quartic-Kernel Pointwise Supersolution):**
For every `0 ≤ K₀`, `K₀ r² ≤ 1/100`, `0 < τ`, and every `SurfaceFrame4D K₀ r₀ r u`,
`□_{4D}^* W ≥ ‖H + V_{4D}‖² W ≥ 0` pointwise! -/
theorem lem32_4d_pointwise_supersol {K₀ r₀ r u τ : ℝ} (F : SurfaceFrame4D K₀ r₀ r u)
    (hK₀ : 0 ≤ K₀) (hKr : K₀ * r ^ 2 ≤ 1 / 100) (hτ : 0 < τ) :
    ‖F.H + VDrift4D τ F‖ ^ 2 * wKernel4D K₀ r u τ ≤ boxStar4D F τ ∧
    0 ≤ boxStar4D F τ := by
  have hW_pos : 0 < wKernel4D K₀ r u τ := by
    unfold wKernel4D
    exact mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * τ) _) (Real.exp_pos _)
  rw [lem32_4d_boxStar_exact F hτ]
  have hq := (lem32_4d_quartic_cancel (u := u) hK₀ hKr).2
  have htr := lem32_4d_trace_hess_lower F hK₀ hKr
  -- AM-GM absorption: (13/2) K₀ r² / τ ≤ K₀ r⁴ / (2 τ²) + 22 K₀  (since (13/2)²/2 = 21.125 < 22!)
  have hnonneg_extra : 0 ≤
      (4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2)) / (16 * τ ^ 2) +
      22 * K₀ +
      (hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
       hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
       hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃ - 6) / (4 * τ) := by
    have h1 : (8 * K₀ * r ^ 4) / (16 * τ ^ 2) ≤
        (4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2)) / (16 * τ ^ 2) :=
      div_le_div_of_nonneg_right hq (by positivity)
    have h2 : (-26 * K₀ * r ^ 2) / (4 * τ) ≤
        (hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
         hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
         hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃ - 6) / (4 * τ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hamgm : 0 ≤ (8 * K₀ * r ^ 4) / (16 * τ ^ 2) + 22 * K₀ + (-26 * K₀ * r ^ 2) / (4 * τ) := by
      have hsq_id : (8 * K₀ * r ^ 4) / (16 * τ ^ 2) + 22 * K₀ + (-26 * K₀ * r ^ 2) / (4 * τ) =
          K₀ * ((1 / 2) * (r ^ 2 / τ - 13 / 2) ^ 2 + 7 / 8) := by
        field_simp [ne_of_gt hτ]; ring
      rw [hsq_id]
      exact mul_nonneg hK₀ (by nlinarith [sq_nonneg (r ^ 2 / τ - 13 / 2)])
    linarith
  have hge1 : ‖F.H + VDrift4D τ F‖ ^ 2 * wKernel4D K₀ r u τ ≤
      wKernel4D K₀ r u τ *
        (‖F.H + VDrift4D τ F‖ ^ 2 +
          (4 * (fQuad K₀ r + u ^ 2) - ((fQuadDeriv K₀ r) ^ 2 + 4 * u ^ 2)) / (16 * τ ^ 2) +
          22 * K₀ +
          (hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₁ +
           hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₂ +
           hessF4D K₀ r F.hess_r2_horiz F.radDir F.e₃ - 6) / (4 * τ)) := by
    nlinarith
  exact ⟨hge1, le_trans (by positivity) hge1⟩

/-- **Lemma 3.2 (4D Clearing-Out Contradiction as `τ ↓ 0`):**
For any `C_mon, M_k, ρ > 0`, it is impossible that
`1 ≤ C_mon * M_k * ρ⁻¹ ^ 3 * exp (-(ρ²) / (25 * τ))` for all `τ ∈ (0, τ₀)`. -/
theorem lem32_4d_clearing_out_contra {C_mon_4d M_k ρ τ₀ : ℝ}
    (hC : 0 ≤ C_mon_4d) (hM : 0 ≤ M_k) (hρ : 0 < ρ) (hτ₀ : 0 < τ₀)
    (hAll : ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      1 ≤ C_mon_4d * M_k * ρ⁻¹ ^ 3 * Real.exp (-(ρ ^ 2) / (25 * τ))) :
    False := by
  set B := C_mon_4d * M_k * ρ⁻¹ ^ 3
  have hB_nn : 0 ≤ B := by positivity
  -- Use exp(-x) ≤ 1 / (1 + x) for x > 0, i.e., exp(x) ≥ 1 + x!
  set τ := min (τ₀ / 2) (ρ ^ 2 / (25 * (B + 1)))
  have hτ_pos : 0 < τ := lt_min (by linarith) (by positivity)
  have hτ_lt : τ < τ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτ_le : τ ≤ ρ ^ 2 / (25 * (B + 1)) := min_le_right _ _
  have hx_ge : B + 1 ≤ ρ ^ 2 / (25 * τ) := by
    rw [le_div_iff₀ (by positivity : 0 < 25 * τ)]
    have hmul := (le_div_iff₀ (by positivity : 0 < 25 * (B + 1))).mp hτ_le
    linarith
  have hexp_ge : B + 2 ≤ Real.exp (ρ ^ 2 / (25 * τ)) := by
    linarith [Real.add_one_le_exp (ρ ^ 2 / (25 * τ))]
  have hexp_inv : Real.exp (-(ρ ^ 2) / (25 * τ)) ≤ 1 / (B + 2) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hexp_ge
  have h1 := hAll τ hτ_pos hτ_lt
  have h2 : B * Real.exp (-(ρ ^ 2) / (25 * τ)) ≤ B / (B + 2) := by
    have := mul_le_mul_of_nonneg_left hexp_inv hB_nn
    simpa [div_eq_mul_inv] using this
  have h3 : B / (B + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Quartic 4D product cutoff `Ψ(r, u) := φ(r / ρ)^4 * φ(|u| / ρ)^4` (Lemma 3.2). -/
def psiProd4D (C : RadialCutoffData) (ρ r u : ℝ) : ℝ :=
  (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 4

/-- Ambient spatial gradient of the 4D product cutoff `Ψ(r, u) = φ(r / ρ)^4 φ(|u| / ρ)^4`:
`∇Ψ = (4 φ₁³ φ₂⁴ φ₁'/ρ) ∂_r + (4 φ₁⁴ φ₂³ (φ₂'/ρ) sgn(u)) ∂_z`. -/
def gradPsiProd4D (C : RadialCutoffData) (ρ r u : ℝ) (radDir : E4) : E4 :=
  (4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (C.φ' (r / ρ) / ρ)) • radDir +
  (4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (C.φ' (|u| / ρ) / ρ) *
    (if 0 ≤ u then 1 else -1)) • eVertical4D

/-- **Lemma 3.2 (4D Product Cutoff Gradient Ratio Bound):**
For every `0 < ρ`, `‖∇Ψ‖² ≤ Ψ * (3200 / ρ²)` (valid everywhere, including where `Ψ = 0`!). -/
theorem lem32_4d_gradPsi_norm_sq_le (C : RadialCutoffData) {K₀ r₀ r u ρ : ℝ}
    (F : SurfaceFrame4D K₀ r₀ r u) (hρ : 0 < ρ) :
    ‖gradPsiProd4D C ρ r u F.radDir‖ ^ 2 ≤ psiProd4D C ρ r u * (3200 / ρ ^ 2) := by
  set a := C.φ (r / ρ)
  set b := C.φ (|u| / ρ)
  set a' := C.φ' (r / ρ)
  set b' := C.φ' (|u| / ρ)
  set sgn : ℝ := if 0 ≤ u then 1 else -1
  have ha0 : 0 ≤ a := C.nonneg _
  have ha1 : a ≤ 1 := C.le_one _
  have hb0 : 0 ≤ b := C.nonneg _
  have hb1 : b ≤ 1 := C.le_one _
  have ha'2 : a' ^ 2 ≤ 100 := by
    have := C.deriv₁_bound (r / ρ)
    nlinarith [sq_abs a', abs_nonneg a']
  have hb'2 : b' ^ 2 ≤ 100 := by
    have := C.deriv₁_bound (|u| / ρ)
    nlinarith [sq_abs b', abs_nonneg b']
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hnorm : ‖gradPsiProd4D C ρ r u F.radDir‖ ^ 2 =
      (4 * a ^ 3 * b ^ 4 * (a' / ρ)) ^ 2 + (4 * a ^ 4 * b ^ 3 * (b' / ρ) * sgn) ^ 2 := by
    unfold gradPsiProd4D
    rw [norm_add_sq_real, norm_smul, norm_smul, F.hradDir, norm_eVertical4D,
      inner_smul_left, inner_smul_right, F.hradDir_horiz]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs]
    ring
  rw [hnorm]
  unfold psiProd4D
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have ha2_le1 : a ^ 2 ≤ 1 := by nlinarith
  have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith
  have ha4_le1 : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg a]
  have hb4_le1 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
  have ht1 : (4 * a ^ 3 * b ^ 4 * (a' / ρ)) ^ 2 ≤ a ^ 4 * b ^ 4 * (1600 / ρ ^ 2) := by
    have hrew : (4 * a ^ 3 * b ^ 4 * (a' / ρ)) ^ 2 =
        a ^ 4 * b ^ 4 * (a ^ 2 * b ^ 4 * (16 * a' ^ 2 / ρ ^ 2)) := by
      field_simp [ne_of_gt hρ]; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h16 : 16 * a' ^ 2 / ρ ^ 2 ≤ 1600 / ρ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hρ2)
    have hprod : a ^ 2 * b ^ 4 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b ^ 2)]
    nlinarith [div_nonneg (show 0 ≤ 16 * a' ^ 2 by positivity) (le_of_lt hρ2)]
  have ht2 : (4 * a ^ 4 * b ^ 3 * (b' / ρ) * sgn) ^ 2 ≤ a ^ 4 * b ^ 4 * (1600 / ρ ^ 2) := by
    have hrew : (4 * a ^ 4 * b ^ 3 * (b' / ρ) * sgn) ^ 2 =
        a ^ 4 * b ^ 4 * (a ^ 4 * b ^ 2 * (16 * b' ^ 2 / ρ ^ 2)) := by
      field_simp [ne_of_gt hρ]
      rw [hsgn2]
      ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h16 : 16 * b' ^ 2 / ρ ^ 2 ≤ 1600 / ρ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hρ2)
    have hprod : a ^ 4 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a ^ 2), sq_nonneg b]
    nlinarith [div_nonneg (show 0 ≤ 16 * b' ^ 2 by positivity) (le_of_lt hρ2)]
  calc (4 * a ^ 3 * b ^ 4 * (a' / ρ)) ^ 2 + (4 * a ^ 4 * b ^ 3 * (b' / ρ) * sgn) ^ 2
      ≤ a ^ 4 * b ^ 4 * (1600 / ρ ^ 2) + a ^ 4 * b ^ 4 * (1600 / ρ ^ 2) := add_le_add ht1 ht2
    _ = C.φ (r / ρ) ^ 4 * C.φ (|u| / ρ) ^ 4 * (3200 / ρ ^ 2) := by dsimp [a, b]; ring

/-- **Lemma 3.2 (Unconditional 4D Product Cutoff Young Absorption — ZERO `H` Leak):**
On any 3D hypersurface `Γ ⊂ (Ñ × (0, ∞), g̃ ⊕ dz²)` with `0 ≤ K₀`, `K₀ r² ≤ 1/100`, `0 < ρ`,
`0 ≤ r ≤ (3/4) ρ`, `|u| ≤ (3/4) ρ`, and `0 < τ`:
the exact product-rule operator
`□_{4D}^*(Ψ W) = Ψ □_{4D}^* W - (Δ_Γ Ψ) W + (1/(2τ)) ⟨(∇Ψ)^⊤, ∇F⟩ W - 2 ⟨∇Ψ, H⟩ W`
recombines the normal/tangential drift terms into `(1/(2τ)) ⟨∇Ψ, ∇F⟩ W - 2 ⟨(∇Ψ)^⊥, H + V_{4D}⟩ W`
and absorbs `-2 ⟨(∇Ψ)^⊥, H + V_{4D}⟩ W` completely into `Ψ ‖H + V_{4D}‖² W`, leaving **ZERO `H` leak**:
`□_{4D}^*(Ψ W) ≥ -(3200 / ρ² + |Δ_Γ Ψ| + 60 / τ) * W`! -/
theorem lem32_4d_cutoff_young_absorption (C : RadialCutoffData) {K₀ r₀ r u ρ τ lapPsi : ℝ}
    (F : SurfaceFrame4D K₀ r₀ r u)
    (hK₀ : 0 ≤ K₀) (hKr : K₀ * r ^ 2 ≤ 1 / 100) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hr_nn : 0 ≤ r) (hr_le : r ≤ (3 / 4) * ρ) (hu_le : |u| ≤ (3 / 4) * ρ) :
    let Ψ := psiProd4D C ρ r u;
    let gΨ := gradPsiProd4D C ρ r u F.radDir;
    let gΨ_tan := gΨ - normalProj4D F.n gΨ;
    let W := wKernel4D K₀ r u τ;
    -(3200 / ρ ^ 2 + |lapPsi| + 60 / τ) * W ≤
      Ψ * boxStar4D F τ - lapPsi * W +
        (1 / (2 * τ)) * inner ℝ gΨ_tan (gradF4D K₀ r u F.radDir) * W -
        2 * inner ℝ gΨ F.H * W := by
  intro Ψ gΨ gΨ_tan W
  have hW_pos : 0 < W := by
    dsimp [W]; unfold wKernel4D
    exact mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * τ) _) (Real.exp_pos _)
  have hΨ_nn : 0 ≤ Ψ := by dsimp [Ψ]; unfold psiProd4D; positivity
  have hSup := (lem32_4d_pointwise_supersol F hK₀ hKr hτ).1
  have hgΨ_H : inner ℝ gΨ F.H = inner ℝ (normalProj4D F.n gΨ) F.H := by
    have hH := meanCurv_eq_normal_4d F
    unfold normalProj4D
    conv_lhs => rw [hH]
    conv_rhs => rw [hH]
    simp [inner_smul_left, inner_smul_right, F.hn]
  -- Exact tangential-normal recombination:
  -- (1/(2τ)) ⟨gΨ^⊤, ∇F⟩ - 2 ⟨gΨ, H⟩ = (1/(2τ)) ⟨gΨ, ∇F⟩ - 2 ⟨gΨ^⊥, H + V_{4D}⟩!
  have hRecombine :
      (1 / (2 * τ)) * inner ℝ gΨ_tan (gradF4D K₀ r u F.radDir) - 2 * inner ℝ gΨ F.H =
      (1 / (2 * τ)) * inner ℝ gΨ (gradF4D K₀ r u F.radDir) -
        2 * inner ℝ (normalProj4D F.n gΨ) (F.H + VDrift4D τ F) := by
    have hV : inner ℝ (normalProj4D F.n gΨ) (VDrift4D τ F) =
        (1 / (4 * τ)) * inner ℝ (normalProj4D F.n gΨ) (gradF4D K₀ r u F.radDir) := by
      unfold VDrift4D normalProj4D
      simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, F.hn]
      rw [real_inner_comm F.n (gradF4D K₀ r u F.radDir)]
      ring
    rw [hgΨ_H, inner_add_right, hV]
    dsimp [gΨ_tan]
    rw [inner_sub_left]
    ring
  have hgΨ_perp_sq : ‖normalProj4D F.n gΨ‖ ^ 2 ≤ Ψ * (3200 / ρ ^ 2) := by
    have h1 : ‖normalProj4D F.n gΨ‖ ^ 2 = (inner ℝ gΨ F.n) ^ 2 := by
      unfold normalProj4D
      rw [norm_smul, F.hn, mul_one, Real.norm_eq_abs, sq_abs]
    have h2 : (inner ℝ gΨ F.n) ^ 2 ≤ ‖gΨ‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm gΨ F.n
      rw [F.hn, mul_one] at hcs
      nlinarith [sq_abs (inner ℝ gΨ F.n), abs_nonneg (inner ℝ gΨ F.n), norm_nonneg gΨ]
    exact le_trans (h1.le.trans h2) (lem32_4d_gradPsi_norm_sq_le C F hρ)
  have hYoung : -(3200 / ρ ^ 2) ≤
      Ψ * ‖F.H + VDrift4D τ F‖ ^ 2 - 2 * inner ℝ (normalProj4D F.n gΨ) (F.H + VDrift4D τ F) := by
    set B := 3200 / ρ ^ 2
    set p := normalProj4D F.n gΨ
    set v := F.H + VDrift4D τ F
    have hcs : inner ℝ p v ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    have hsq : 0 ≤ (Real.sqrt Ψ * ‖v‖ - Real.sqrt B) ^ 2 := sq_nonneg _
    have hp_le : ‖p‖ ≤ Real.sqrt Ψ * Real.sqrt B := by
      rw [← Real.sqrt_mul hΨ_nn]
      exact Real.le_sqrt_of_sq_le hgΨ_perp_sq
    have hprod : ‖p‖ * ‖v‖ ≤ (Real.sqrt Ψ * ‖v‖) * Real.sqrt B := by
      have := mul_le_mul_of_nonneg_right hp_le (norm_nonneg v)
      linarith
    have hB_nn : 0 ≤ B := by positivity
    nlinarith [Real.sq_sqrt hΨ_nn, Real.sq_sqrt hB_nn]
  have hinner_gF : |inner ℝ gΨ (gradF4D K₀ r u F.radDir)| ≤ 120 := by
    have hcalc : inner ℝ gΨ (gradF4D K₀ r u F.radDir) =
        (4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (C.φ' (r / ρ) / ρ)) * fQuadDeriv K₀ r +
        (4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (C.φ' (|u| / ρ) / ρ) *
          (if 0 ≤ u then 1 else -1)) * (2 * u) := by
      dsimp [gΨ]; unfold gradPsiProd4D gradF4D
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, F.hradDir, norm_eVertical4D, F.hradDir_horiz,
        starRingEnd_apply, star_trivial]
      rw [show inner ℝ eVertical4D F.radDir = 0 by rw [real_inner_comm]; exact F.hradDir_horiz]
      ring
    rw [hcalc]
    have ha0 : 0 ≤ C.φ (r / ρ) := C.nonneg _
    have ha1 : C.φ (r / ρ) ≤ 1 := C.le_one _
    have hb0 : 0 ≤ C.φ (|u| / ρ) := C.nonneg _
    have hb1 : C.φ (|u| / ρ) ≤ 1 := C.le_one _
    have ha' : |C.φ' (r / ρ)| ≤ 10 := C.deriv₁_bound _
    have hb' : |C.φ' (|u| / ρ)| ≤ 10 := C.deriv₁_bound _
    have hf'_nn : 0 ≤ fQuadDeriv K₀ r := by unfold fQuadDeriv; nlinarith
    have hf'_le : fQuadDeriv K₀ r ≤ (3 / 2) * ρ := by
      unfold fQuadDeriv; nlinarith [mul_nonneg hK₀ (pow_nonneg hr_nn 3)]
    have ht1 : |4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (C.φ' (r / ρ) / ρ) * fQuadDeriv K₀ r| ≤ 60 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (pow_nonneg ha0 3), abs_of_nonneg (pow_nonneg hb0 4),
        abs_of_pos hρ, abs_of_nonneg hf'_nn]
      have hpow1 : (C.φ (r / ρ)) ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
      have hpow2 : (C.φ (|u| / ρ)) ^ 4 ≤ 1 := pow_le_one₀ hb0 hb1
      have hprod : 4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 ≤ 4 := by
        nlinarith [pow_nonneg ha0 3, pow_nonneg hb0 4]
      have h1 : 4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (|C.φ' (r / ρ)| / ρ) ≤ 40 / ρ := by
        have hdiv : |C.φ' (r / ρ)| / ρ ≤ 10 / ρ := div_le_div_of_nonneg_right ha' (le_of_lt hρ)
        calc 4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (|C.φ' (r / ρ)| / ρ)
            ≤ 4 * (10 / ρ) := mul_le_mul hprod hdiv (by positivity) (by norm_num)
          _ = 40 / ρ := by ring
      have h2 : (40 / ρ) * ((3 / 2) * ρ) = 60 := by field_simp [ne_of_gt hρ]; ring
      calc 4 * (C.φ (r / ρ)) ^ 3 * (C.φ (|u| / ρ)) ^ 4 * (|C.φ' (r / ρ)| / ρ) * fQuadDeriv K₀ r
          ≤ (40 / ρ) * ((3 / 2) * ρ) := mul_le_mul h1 hf'_le hf'_nn (by positivity)
        _ = 60 := h2
    have ht2 : |4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (C.φ' (|u| / ρ) / ρ) *
        (if 0 ≤ u then (1 : ℝ) else -1) * (2 * u)| ≤ 60 := by
      have hsgn : |if 0 ≤ u then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, hsgn, mul_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (pow_nonneg ha0 4),
        abs_of_nonneg (pow_nonneg hb0 3), abs_of_pos hρ, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpow1 : (C.φ (r / ρ)) ^ 4 ≤ 1 := pow_le_one₀ ha0 ha1
      have hpow2 : (C.φ (|u| / ρ)) ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
      have hprod : 4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 ≤ 4 := by
        nlinarith [pow_nonneg ha0 4, pow_nonneg hb0 3]
      have h1 : 4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (|C.φ' (|u| / ρ)| / ρ) ≤ 40 / ρ := by
        have hdiv : |C.φ' (|u| / ρ)| / ρ ≤ 10 / ρ := div_le_div_of_nonneg_right hb' (le_of_lt hρ)
        calc 4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (|C.φ' (|u| / ρ)| / ρ)
            ≤ 4 * (10 / ρ) := mul_le_mul hprod hdiv (by positivity) (by norm_num)
          _ = 40 / ρ := by ring
      have h2 : (40 / ρ) * (2 * ((3 / 4) * ρ)) = 60 := by field_simp [ne_of_gt hρ]; ring
      calc 4 * (C.φ (r / ρ)) ^ 4 * (C.φ (|u| / ρ)) ^ 3 * (|C.φ' (|u| / ρ)| / ρ) * (2 * |u|)
          ≤ (40 / ρ) * (2 * ((3 / 4) * ρ)) := mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = 60 := h2
    exact le_trans (abs_add_le _ _) (by linarith)
  have h120 : -(60 / τ) ≤ (1 / (2 * τ)) * inner ℝ gΨ (gradF4D K₀ r u F.radDir) := by
    have hge : -120 ≤ inner ℝ gΨ (gradF4D K₀ r u F.radDir) := (abs_le.mp hinner_gF).1
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (2 * τ))
    have heq : (1 / (2 * τ)) * (-120) = -(60 / τ) := by field_simp [ne_of_gt hτ]; ring
    linarith
  have hlap : -|lapPsi| ≤ -lapPsi := neg_le_neg (le_abs_self lapPsi)
  have hSup_mul : Ψ * (‖F.H + VDrift4D τ F‖ ^ 2 * W) ≤ Ψ * boxStar4D F τ :=
    mul_le_mul_of_nonneg_left hSup hΨ_nn
  have hCombined : -(3200 / ρ ^ 2 + |lapPsi| + 60 / τ) * W ≤
      (Ψ * ‖F.H + VDrift4D τ F‖ ^ 2 - lapPsi +
        (1 / (2 * τ)) * inner ℝ gΨ (gradF4D K₀ r u F.radDir) -
        2 * inner ℝ (normalProj4D F.n gΨ) (F.H + VDrift4D τ F)) * W :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hW_pos)
  have hEq_rhs :
      Ψ * (‖F.H + VDrift4D τ F‖ ^ 2 * W) - lapPsi * W +
        (1 / (2 * τ)) * inner ℝ gΨ_tan (gradF4D K₀ r u F.radDir) * W -
        2 * inner ℝ gΨ F.H * W =
      (Ψ * ‖F.H + VDrift4D τ F‖ ^ 2 - lapPsi +
        (1 / (2 * τ)) * inner ℝ gΨ (gradF4D K₀ r u F.radDir) -
        2 * inner ℝ (normalProj4D F.n gΨ) (F.H + VDrift4D τ F)) * W := by
    have h := congr_arg (· * W) hRecombine
    linarith
  linarith

/-- **Lemma 3.2 (4D Product Cutoff Exponential Tail Bound):**
On the transition zone `ρ / 2 ≤ max r |u|` (`0 < ρ ≤ r₀`, `0 < τ ≤ ρ²`, `0 ≤ K₀`,
`K₀ r₀² ≤ 1/100`, `0 ≤ r ≤ r₀`),
`(15200 / ρ² + 60 / τ) * wKernel4D K₀ r u τ ≤ (455000 * exp 1) * ρ⁻¹ ^ 3 * (ρ² / (25 * τ²)) * exp(-ρ² / (25 * τ))`. -/
theorem lem32_4d_cutoff_exp_tail {K₀ r₀ r u ρ τ : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ r₀) (hτ_pos : 0 < τ) (hτ_le : τ ≤ ρ ^ 2)
    (hr_nn : 0 ≤ r) (hr_le : r ≤ r₀)
    (hZone : ρ / 2 ≤ r ∨ ρ / 2 ≤ |u|) :
    (15200 / ρ ^ 2 + 60 / τ) * wKernel4D K₀ r u τ ≤
      (455000 * Real.exp 1) * ρ⁻¹ ^ 3 * (ρ ^ 2 / (25 * τ ^ 2)) *
        Real.exp (-(ρ ^ 2) / (25 * τ)) := by
  set s := ρ ^ 2 / τ with hs_def
  have hs_ge1 : 1 ≤ s := (one_le_div hτ_pos).mpr hτ_le
  have hs_pos : 0 < s := by linarith
  have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
    have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  have hf_nn : 0 ≤ fQuad K₀ r := by unfold fQuad; nlinarith [sq_nonneg r]
  have hFu_ge : (99 / 400) * ρ ^ 2 ≤ fQuad K₀ r + u ^ 2 := by
    rcases hZone with hr_big | hu_big
    · unfold fQuad
      have hr2 : (ρ / 2) ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    · have hu2 : (ρ / 2) ^ 2 ≤ u ^ 2 := by
        have := sq_abs u
        nlinarith [abs_nonneg u]
      linarith
  have hKτ : 22 * K₀ * τ ≤ 1 := by
    have h1 : K₀ * ρ ^ 2 ≤ 1 / 100 := by
      have : ρ ^ 2 ≤ r₀ ^ 2 := by nlinarith
      nlinarith
    have h2 : K₀ * τ ≤ K₀ * ρ ^ 2 := mul_le_mul_of_nonneg_left hτ_le hK₀
    linarith
  have hexp_bound : Real.exp (-(fQuad K₀ r + u ^ 2) / (4 * τ) + 22 * K₀ * τ) ≤
      Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ)) * Real.exp (-(s / 50)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv : -(fQuad K₀ r + u ^ 2) / (4 * τ) ≤ -((99 / 400) * ρ ^ 2) / (4 * τ) := by
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hFu_ge (by positivity))
    have halg : -((99 / 400) * ρ ^ 2) / (4 * τ) ≤ -(ρ ^ 2) / (25 * τ) + -(s / 50) := by
      dsimp [s]; field_simp [ne_of_gt hτ_pos]; nlinarith [sq_pos_of_pos hρ_pos]
    linarith
  -- Bound (4 * π * τ)^(-3/2) ≤ τ^(-3/2) = ρ^(-3) * s^(3/2)
  have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hrpow_le : (4 * Real.pi * τ) ^ (-(3 / 2 : ℝ)) ≤ τ ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hτ_pos)]
    have h1 : (4 * Real.pi) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h4pi (by norm_num)
    exact mul_le_of_le_one_left (Real.rpow_nonneg (le_of_lt hτ_pos) _) h1
  have hτ_rpow : τ ^ (-(3 / 2 : ℝ)) = ρ⁻¹ ^ 3 * s ^ (3 / 2 : ℝ) := by
    have hτ_eq : τ = ρ ^ 2 * s⁻¹ := by
      dsimp [s]; field_simp [ne_of_gt hρ_pos, ne_of_gt hτ_pos]
    rw [hτ_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (le_of_lt hs_pos), Real.rpow_neg (le_of_lt hs_pos), inv_inv]
    have hρ_pow : (ρ ^ 2) ^ (-(3 / 2 : ℝ)) = ρ⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul (le_of_lt hρ_pos)]
      norm_num
    rw [hρ_pow]
  have hs32_le : s ^ (3 / 2 : ℝ) ≤ s ^ 2 := by
    calc s ^ (3 / 2 : ℝ) ≤ s ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      _ = s ^ 2 := by norm_cast
  have hs52_exp : s * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)) ≤ 50 * s ^ 2 := by
    have hexp50 : s / 50 ≤ Real.exp (s / 50) := by linarith [Real.add_one_le_exp (s / 50)]
    have hinv : Real.exp (-(s / 50)) ≤ 50 / s := by
      rw [Real.exp_neg]
      calc (Real.exp (s / 50))⁻¹ ≤ (s / 50)⁻¹ := inv_anti₀ (by positivity) hexp50
        _ = 50 / s := by field_simp [ne_of_gt hs_pos]
    have h1 : s * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)) ≤ s * s ^ 2 * (50 / s) := by
      have hm1 : s * s ^ (3 / 2 : ℝ) ≤ s * s ^ 2 :=
        mul_le_mul_of_nonneg_left hs32_le (le_of_lt hs_pos)
      exact mul_le_mul hm1 hinv (le_of_lt (Real.exp_pos _)) (by positivity)
    have h2 : s * s ^ 2 * (50 / s) = 50 * s ^ 2 := by field_simp [ne_of_gt hs_pos]
    linarith
  have h15200 : 15200 * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)) ≤ 15200 * s ^ 2 := by
    have he1 : Real.exp (-(s / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg (le_of_lt hs_pos) (3 / 2 : ℝ), Real.exp_pos (-(s / 50))]
  have hW_le : wKernel4D K₀ r u τ ≤
      ρ⁻¹ ^ 3 * s ^ (3 / 2 : ℝ) * (Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ)) * Real.exp (-(s / 50))) := by
    unfold wKernel4D
    rw [← hτ_rpow]
    exact mul_le_mul hrpow_le hexp_bound (le_of_lt (Real.exp_pos _))
      (Real.rpow_nonneg (le_of_lt hτ_pos) _)
  have hfactor : (15200 / ρ ^ 2 + 60 / τ) * (ρ⁻¹ ^ 3 * s ^ (3 / 2 : ℝ) *
      (Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ)) * Real.exp (-(s / 50)))) =
      (15200 * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)) +
        60 * (s * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)))) *
      (ρ⁻¹ ^ 5 * Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ))) := by
    dsimp [s]; field_simp [ne_of_gt hρ_pos, ne_of_gt hτ_pos]
  have hRHS_eq : (455000 * Real.exp 1) * ρ⁻¹ ^ 3 * (ρ ^ 2 / (25 * τ ^ 2)) *
      Real.exp (-(ρ ^ 2) / (25 * τ)) =
      (18200 * s ^ 2) * (ρ⁻¹ ^ 5 * Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ))) := by
    dsimp [s]; field_simp [ne_of_gt hρ_pos, ne_of_gt hτ_pos]; norm_num
  have hmain : (15200 / ρ ^ 2 + 60 / τ) * wKernel4D K₀ r u τ ≤
      (15200 / ρ ^ 2 + 60 / τ) * (ρ⁻¹ ^ 3 * s ^ (3 / 2 : ℝ) *
        (Real.exp 1 * Real.exp (-(ρ ^ 2) / (25 * τ)) * Real.exp (-(s / 50)))) :=
    mul_le_mul_of_nonneg_left hW_le (by positivity)
  rw [hfactor] at hmain
  rw [hRHS_eq]
  have hcoef : 15200 * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50)) +
      60 * (s * s ^ (3 / 2 : ℝ) * Real.exp (-(s / 50))) ≤ 18200 * s ^ 2 := by
    linarith
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- **Lemma 3.2 (`t = 0` Exact Initial Measure Identification Sandwich):**
If `μ₀, ν₀` are finite outer-regular Borel measures on a topological space `X` satisfying
`ν₀ U ≤ μ₀ U` for every open set `U` (BV perimeter LSC + Portmanteau USC) and
`μ₀ univ ≤ ν₀ univ` (Portmanteau LSC on the open slab), then `μ₀ = ν₀` identically! -/
theorem lem32_initial_measure_sandwich {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ₀ ν₀ : Measure X} [μ₀.OuterRegular]
    (hν_fin : ν₀ Set.univ ≠ ⊤)
    (hOpen : ∀ U : Set X, IsOpen U → ν₀ U ≤ μ₀ U)
    (hTop : μ₀ Set.univ ≤ ν₀ Set.univ) :
    μ₀ = ν₀ := by
  have hμ_fin : μ₀ Set.univ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hTop hν_fin.lt_top)
  have hLe : ∀ s : Set X, MeasurableSet s → ν₀ s ≤ μ₀ s := by
    intro s hs
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    obtain ⟨U, hsU, hU_open, hU_lt⟩ := Measure.OuterRegular.outerRegular hs r hr
    exact le_of_lt (lt_of_le_of_lt (le_trans (measure_mono hsU) (hOpen U hU_open)) hU_lt)
  have hUniv_eq : μ₀ Set.univ = ν₀ Set.univ := le_antisymm hTop (hLe Set.univ MeasurableSet.univ)
  ext s hs
  have h1 : ν₀ s ≤ μ₀ s := hLe s hs
  have h2 : ν₀ sᶜ ≤ μ₀ sᶜ := hLe sᶜ hs.compl
  have hsum_μ : μ₀ s + μ₀ sᶜ = μ₀ Set.univ := measure_add_measure_compl hs
  have hsum_ν : ν₀ s + ν₀ sᶜ = ν₀ Set.univ := measure_add_measure_compl hs
  have hfin_μs : μ₀ s ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_fin.lt_top)
  have hfin_μc : μ₀ sᶜ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_fin.lt_top)
  have hfin_νs : ν₀ s ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hν_fin.lt_top)
  have hfin_νc : ν₀ sᶜ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) hν_fin.lt_top)
  have hr1 : (ν₀ s).toReal ≤ (μ₀ s).toReal := ENNReal.toReal_mono hfin_μs h1
  have hr2 : (ν₀ sᶜ).toReal ≤ (μ₀ sᶜ).toReal := ENNReal.toReal_mono hfin_μc h2
  have hrm : (μ₀ s).toReal + (μ₀ sᶜ).toReal = (μ₀ Set.univ).toReal := by
    rw [← ENNReal.toReal_add hfin_μs hfin_μc, hsum_μ]
  have hrn : (ν₀ s).toReal + (ν₀ sᶜ).toReal = (ν₀ Set.univ).toReal := by
    rw [← ENNReal.toReal_add hfin_νs hfin_νc, hsum_ν]
  have hreq : (μ₀ s).toReal = (ν₀ s).toReal := by rw [hUniv_eq] at hrm; linarith
  exact (ENNReal.toReal_eq_toReal_iff' hfin_μs hfin_νs).mp hreq

/-- **Lemma 3.2 (`t = 0` Uniform `L¹` Slice Convergence on Compact Height Slabs):**
For any fixed `z ≥ 0` and `A ≥ 0`, `(ε + √(ε * z + ε²)) * A → 0` as `ε → 0⁺`. -/
theorem lem32_t0_L1_decay {z A : ℝ} (_hz : 0 ≤ z) (_hA : 0 ≤ A) :
    Tendsto (fun ε : ℝ => (ε + Real.sqrt (ε * z + ε ^ 2)) * A)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun ε : ℝ => (ε + Real.sqrt (ε * z + ε ^ 2)) * A) := by fun_prop
  have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using h0

end Product4DKernel

/-! ## 4. Lemma 3.2 — Enhanced-Motion Sandwiching & `supp(B^+) = M^+` -/

/-- **Lemma 3.2(iii) (Compact Minimum-Time Empty-Ball Sandwiching):**
If `W : WeakSetFlowData G` (modeling `K(D')`) is disjoint from `supp(B)` on `[0, T']`,
`V ⊆ N × [0, ∞) \ supp(B)` is an open component disjoint from `W_0 × {0}`, and
`K_V := W.M ∩ V ∩ (N × [0, T'])` is compact, then `K_V = ∅`!
(Proved genuinely via minimum-time extraction + `lem28_empty_ball`.) -/
theorem lem32_enhanced_motion_empty_component {N : Type*} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (W : WeakSetFlowData G) {T' : ℝ} (hI : Set.Icc 0 T' ⊆ W.I)
    (V : Set (N × ℝ)) (hV_open : IsOpen V)
    (hV_init : ∀ x : N, (x, 0) ∈ W.M → (x, 0) ∉ V)
    (hKV_compact : IsCompact (W.M ∩ V ∩ (Set.univ ×ˢ Set.Icc 0 T'))) :
    W.M ∩ V ∩ (Set.univ ×ˢ Set.Icc 0 T') = ∅ := by
  by_contra hne
  change (W.M ∩ V ∩ (Set.univ ×ˢ Set.Icc 0 T')) ≠ ∅ at hne
  rw [Set.ne_empty_iff_nonempty] at hne
  -- Minimize t over the compact nonempty set K_V
  obtain ⟨⟨x_star, t_star⟩, hxs_mem, hxs_min⟩ :=
    hKV_compact.exists_isMinOn hne continuous_snd.continuousOn
  have ht_ge0 : 0 ≤ t_star := hxs_mem.2.2.1
  have ht_leT : t_star ≤ T' := hxs_mem.2.2.2
  have ht_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_ge0 with h0 | hpos
    · exfalso; subst h0; exact hV_init x_star hxs_mem.1.1 hxs_mem.1.2
    · exact hpos
  -- Because V is open and (x_star, t_star) ∈ V, pick ρ ∈ (0, r₀] and δ ∈ (0, min(t_star, ρ²/5))
  -- with closedBall x_star ρ × [t_star - δ, t_star] ⊆ V
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨ε, hε_pos, hball⟩ := hV_open (x_star, t_star) hxs_mem.1.2
  set ρ := min G.r₀ (ε / 2)
  have hρ_pos : 0 < ρ := lt_min G.hr₀_pos (by linarith)
  have hρ_le : ρ ≤ G.r₀ := min_le_left _ _
  have hρ_lt_ε : ρ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set δ := min (t_star / 2) (min (ε / 2) (ρ ^ 2 / 5))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hδ_le_t : δ ≤ t_star / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_ρ : δ ≤ ρ ^ 2 / 5 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- At time s₀ := t_star - δ, closedBall x_star ρ is disjoint from W.slice s₀
  have hEmpty : Disjoint (W.slice (t_star - δ)) (Metric.closedBall x_star ρ) := by
    rw [Set.disjoint_left]
    intro y hyM hyB
    have hyV : (y, t_star - δ) ∈ V := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hyB) hρ_lt_ε, ?_⟩
      rw [Real.dist_eq, show (t_star - δ) - t_star = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith
    have hyKV : (y, t_star - δ) ∈ W.M ∩ V ∩ (Set.univ ×ˢ Set.Icc 0 T') :=
      ⟨⟨hyM, hyV⟩, trivial, ⟨by linarith, by linarith⟩⟩
    have hmin : t_star ≤ t_star - δ := hxs_min hyKV
    linarith
  have hI_sub : Set.Icc (t_star - δ) t_star ⊆ W.I := fun s hs =>
    hI ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h41 : 4.1 * (t_star - (t_star - δ)) < ρ ^ 2 := by
    have : t_star - (t_star - δ) = δ := by ring
    rw [this]; nlinarith [sq_pos_of_pos hρ_pos]
  have hDisj := lem28_empty_ball W x_star hI_sub hρ_pos hρ_le hEmpty t_star
    ⟨by linarith, le_rfl⟩ h41
  have hx_in_ball : x_star ∈ Metric.ball x_star (Real.sqrt (ρ ^ 2 - 4.1 * (t_star - (t_star - δ)))) := by
    rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
  exact Set.disjoint_left.mp hDisj hxs_mem.1.1 hx_in_ball

/-- **Lemma 3.2 (Connectedness & Clearing-Out Proof that `supp(B^+) = M^+` on `t > 0`):**
If `supp(B^+) ⊆ M^+ = ∂_{N × [0,∞)} K^+`, `K^+ = ⋂_j K^+_j`, `K^+ ⊆ E_j ⊆ K^+_j`,
`∂ E_j ⊆ supp(B_j)`, and every compact set disjoint from `supp(B^+)` in `N × (0, ∞)` misses
`supp(B_j)` for all sufficiently large `j` (curved clearing-out, Lemma 2.7(b)), then
`M^+ ∩ (N × (0, ∞)) ⊆ supp(B^+)`. -/
theorem lem32_supp_Bplus_eq_Mplus {N : Type*} [MetricSpace N] [ProperSpace N]
    (L : LevelSetFlowData N)
    (suppB : Set (N × ℝ)) (hsuppB_closed : IsClosed suppB)
    (K_j E_j suppB_j : ℕ → Set (N × ℝ))
    (hK_anti : Antitone K_j)
    (hK_inter : L.Kplus = ⋂ j : ℕ, K_j j)
    (hE_lo : ∀ j : ℕ, L.Kplus ⊆ E_j j)
    (hE_hi : ∀ j : ℕ, E_j j ⊆ K_j j)
    (hfr_E : ∀ j : ℕ, frontier (E_j j) ⊆ suppB_j j)
    (hClear : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) →
      Disjoint K suppB → ∀ᶠ (j : ℕ) in atTop, Disjoint K (suppB_j j))
    (hConnBall : ∀ (x : N) (r : ℝ), 0 < r → IsConnected (Metric.ball x r))
    {p : N × ℝ} (hp_pos : 0 < p.2) (hp_Mplus : p ∈ L.Mplus) :
    p ∈ suppB := by
  by_contra hp_not
  have hopen : IsOpen ((Set.univ ×ˢ Set.Ioi (0 : ℝ)) \ suppB) :=
    (isOpen_univ.prod isOpen_Ioi).sdiff hsuppB_closed
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε_pos, hε_sub⟩ := hopen p ⟨⟨trivial, hp_pos⟩, hp_not⟩
  set r := ε / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_ε : r < ε := by dsimp [r]; linarith
  set W' : Set (N × ℝ) := Metric.ball p.1 r ×ˢ Set.Ioo (p.2 - r) (p.2 + r)
  set K : Set (N × ℝ) := Metric.closedBall p.1 r ×ˢ Set.Icc (p.2 - r) (p.2 + r)
  have hK_compact : IsCompact K := (isCompact_closedBall p.1 r).prod isCompact_Icc
  have hW'_sub_K : W' ⊆ K :=
    Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self
  have hK_sub : K ⊆ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) \ suppB := by
    intro q ⟨hq1, hq2⟩
    apply hε_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hq1) hr_lt_ε, ?_⟩
    rw [Real.dist_eq]
    have habs : |q.2 - p.2| ≤ r := abs_le.mpr ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
    exact lt_of_le_of_lt habs hr_lt_ε
  have hClear_ev := hClear K hK_compact (fun q hq => (hK_sub hq).1)
    (Set.disjoint_left.mpr fun q hq => (hK_sub hq).2)
  rcases hp_Mplus with ⟨hp_nn, hp_fr⟩
  have hp_Kplus : p ∈ L.Kplus := by
    have hcl : IsClosed {q : HalfSpace N | 0 ≤ L.u q.1} :=
      isClosed_le continuous_const (L.hu_cont.comp continuous_subtypeVal)
    have hmem : (⟨p, hp_nn⟩ : HalfSpace N) ∈ {q : HalfSpace N | 0 ≤ L.u q.1} := by
      rw [← hcl.closure_eq]; exact hp_fr.1
    exact ⟨hp_nn, hmem⟩
  have hW'_open : IsOpen W' := Metric.isOpen_ball.prod isOpen_Ioo
  have hp_W' : p ∈ W' := ⟨Metric.mem_ball_self hr_pos, by linarith, by linarith⟩
  have hnot_sub_K : ¬ (W' ⊆ L.Kplus) := by
    intro hsub
    have hopen_H : IsOpen {q : HalfSpace N | q.1 ∈ W'} :=
      hW'_open.preimage continuous_subtypeVal
    have hsub_H : {q : HalfSpace N | q.1 ∈ W'} ⊆ {q : HalfSpace N | 0 ≤ L.u q.1} :=
      fun q hq => (hsub hq).2
    have hint : (⟨p, hp_nn⟩ : HalfSpace N) ∈ interior {q : HalfSpace N | 0 ≤ L.u q.1} :=
      mem_interior.mpr ⟨{q : HalfSpace N | q.1 ∈ W'}, hsub_H, hopen_H, hp_W'⟩
    exact hp_fr.2 hint
  rw [Set.not_subset] at hnot_sub_K
  obtain ⟨q₂, hq₂_W', hq₂_notK⟩ := hnot_sub_K
  rw [hK_inter, Set.mem_iInter, not_forall] at hq₂_notK
  obtain ⟨j₀, hj₀⟩ := hq₂_notK
  rw [Filter.eventually_atTop] at hClear_ev
  obtain ⟨j₁, hj₁⟩ := hClear_ev
  set j := max j₀ j₁
  have hDisj_j : Disjoint W' (frontier (E_j j)) :=
    Set.disjoint_of_subset hW'_sub_K (hfr_E j) (hj₁ j (le_max_right _ _))
  have hp_in_E : p ∈ E_j j := hE_lo j hp_Kplus
  have hq₂_not_E : q₂ ∉ E_j j := fun hmem =>
    hj₀ (hK_anti (le_max_left j₀ j₁) (hE_hi j hmem))
  have hW'_conn : IsConnected W' :=
    (hConnBall p.1 r hr_pos).prod (isConnected_Ioo (by linarith))
  -- Direct clopen split of W' into (W' ∩ interior (E_j j)) and (W' ∩ (closure (E_j j))ᶜ)
  have hsplit : W' ⊆ interior (E_j j) ∪ (closure (E_j j))ᶜ := by
    intro x hx
    by_cases hxcl : x ∈ closure (E_j j)
    · left
      by_contra hnotint
      exact Set.disjoint_left.mp hDisj_j hx ⟨hxcl, hnotint⟩
    · right; exact hxcl
  have hp_int : p ∈ W' ∩ interior (E_j j) := by
    refine ⟨hp_W', ?_⟩
    by_contra hnotint
    exact Set.disjoint_left.mp hDisj_j hp_W' ⟨subset_closure hp_in_E, hnotint⟩
  have hq₂_ext : q₂ ∈ W' ∩ (closure (E_j j))ᶜ := by
    refine ⟨hq₂_W', ?_⟩
    intro hcl
    by_cases hint : q₂ ∈ interior (E_j j)
    · exact hq₂_not_E (interior_subset hint)
    · exact Set.disjoint_left.mp hDisj_j hq₂_W' ⟨hcl, hint⟩
  have hdisj_sides := hW'_conn.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl
    hsplit ⟨p, hp_int⟩ ⟨q₂, hq₂_ext⟩
  rcases hdisj_sides with ⟨z, _, hz_int, hz_ncl⟩
  exact hz_ncl (subset_closure (interior_subset hz_int))

end CurvedMCFGeneric

end
