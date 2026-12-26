module

public import CurvedMCFGeneric.Defs
public import CurvedMCFGeneric.BarriersAndCutoff
public import CurvedMCFGeneric.Sec3CyclicAnd4DKernel
public import CurvedMCFGeneric.Sec3PropTgenAndSpheres
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Bases
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2 — Lemma 4.1 (`lem:curved-density-drop`) and Theorem 1.2 (`thm:generic`)

Formalizes the curved one-sided density drop along smooth nested normal foliations and
**Theorem 1.2 (`thm:generic` — Curved Huisken Genericity)**:
1. **Lemma 4.1 (`lem:curved-density-drop`):**
   * `lem41_part1_uniform_density_ceiling`: Explicit uniform density ceiling
     `Λ₀ = ((4πτ₀)⁻¹ e^{16 K₀ τ₀} + C_mon r₀⁻² e^{-r₀²/(25 τ₀)}) M_area`.
   * `lem41_step2_dyadic_annuli_tail`: **Unconditional** convergent dyadic-annuli Gaussian tail
     bound `∑' m, (e^{16 K₀ τ'}/(4πτ)) e^{-(2^m R)²/(5 τ)} Λ (2^{m+1} R)² ≤ (4800 e Λ / π) e^{-R²/(6 τ)}`.
   * `lem41_part2_curved_density_drop`: Curved one-sided density drop
     `Θ_lim ≤ Θ_g(B_{s₀}, X₀) - η₀` via `[CCMS24b, Proposition 4.1]` (`CCMS24bDensityDropInput`).
2. **Theorem 1.2 (`thm:generic`):**
   * `second_countable_isolated_countable`: **Unconditional** Mathlib topological theorem: any
     subset of a second-countable space consisting of isolated points is countable.
   * `thm_1_2_part1_countable_bad_slices`: **Assertion (1)** — injective embedding
     `p(s) = (s, X_s, Θ_g(B_s, X_s))` into the second-countable product space `ℝ × (N × ℝ) × ℝ`
     yields countability of `E_k` and `E_∞ = ⋃_k E_k`, so all but countably many slices satisfy
     `T_gen(Σ_s) = ⊤`.
   * `thm_1_2_part2_dense_Ginf`: Density of `G_∞` (and `G_T`) from uncountability of `(0, δ)`.
   * `thm_1_2_part2_open_GT`: Openness of `G_T` in `S_sep` from sandwiching + `[CHH22, Cor. 1.4]`
     entropy gap `Υ > λ₁`.
   * `thm_1_2_generic`: Full assembled **Theorem 1.2** showing
     `G_T` is open and dense for every finite `T > 0` and `G_∞ = ⋂_{k=1}^∞ G_k` is dense `G_δ`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open MeasureTheory Real Set Filter TopologicalSpace
open scoped ENNReal Topology

/-! ## 1. Lemma 4.1 (`lem:curved-density-drop`) — Uniform Ceiling & Dyadic Gaussian Tail -/

/-- **Lemma 4.1(1) (Uniform Density Ceiling `Λ₀`):**
If `0 < τ₀`, `0 < r₀`, `0 ≤ K₀`, `K₀ r₀² ≤ 1/100`, `μ t (univ) ≤ M_area`, `0 ≤ ψ ≤ 1` supported
in `B(x₀, r₀)`, and `Θ_g ≤ Θ̂(τ₀)`, then
`Θ_g ≤ ((4 π τ₀)⁻¹ e^{16 K₀ τ₀} + C_mon r₀⁻² e^{-r₀²/(25 τ₀)}) * M_area`. -/
theorem lem41_part1_uniform_density_ceiling {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) {K₀ r₀ τ₀ M_area Θ_g : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hτ₀ : 0 < τ₀) (_hM : 0 ≤ M_area)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ : ℝ)
    (hμ_fin : μ (t₀ - τ₀) Set.univ ≠ ⊤)
    (hμ_area : (μ (t₀ - τ₀) Set.univ).toReal ≤ M_area)
    (hInt : Integrable (fun x => psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ₀) (μ (t₀ - τ₀)))
    (hMon : Θ_g ≤ ThetaHat C K₀ r₀ M_area μ x₀ t₀ τ₀) :
    Θ_g ≤ ((4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) +
      C_mon * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ₀))) * M_area := by
  have : IsFiniteMeasure (μ (t₀ - τ₀)) := ⟨hμ_fin.lt_top⟩
  have hpt : ∀ x : N, psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ₀ ≤
      (4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) := by
    intro x
    by_cases hfar : 3 / 4 ≤ dist x₀ x / r₀
    · have hpsi0 : psiCutoff C r₀ x₀ x = 0 := by
        unfold psiCutoff psiRadial; rw [C.eq_zero _ hfar]; ring
      rw [hpsi0, zero_mul]; positivity
    · push Not at hfar
      have hr_lt : dist x₀ x < r₀ := by
        have := (div_lt_iff₀ hr₀).mp hfar; linarith
      have hr_nn : 0 ≤ dist x₀ x := dist_nonneg
      have hf_nn : 0 ≤ fQuad K₀ (dist x₀ x) := by
        unfold fQuad
        have hsq : (dist x₀ x) ^ 2 ≤ r₀ ^ 2 := by nlinarith
        have hKr : K₀ * (dist x₀ x) ^ 2 ≤ 1 / 100 := by nlinarith
        nlinarith [sq_nonneg (dist x₀ x)]
      have hexp_le : Real.exp (-(fQuad K₀ (dist x₀ x)) / (4 * τ₀) + 16 * K₀ * τ₀) ≤
          Real.exp (16 * K₀ * τ₀) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ fQuad K₀ (dist x₀ x) / (4 * τ₀) := div_nonneg hf_nn (by positivity)
        rw [neg_div]; linarith
      have hpsi_nn : 0 ≤ psiCutoff C r₀ x₀ x := by
        unfold psiCutoff psiRadial; positivity
      have hpsi_le1 : psiCutoff C r₀ x₀ x ≤ 1 := by
        unfold psiCutoff psiRadial
        exact pow_le_one₀ (C.nonneg _) (C.le_one _)
      have hw_nn : 0 ≤ wKernel K₀ (dist x₀ x) τ₀ := by unfold wKernel; positivity
      have hw_le : wKernel K₀ (dist x₀ x) τ₀ ≤ (4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) := by
        unfold wKernel
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      calc psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ₀
          ≤ 1 * wKernel K₀ (dist x₀ x) τ₀ := mul_le_mul_of_nonneg_right hpsi_le1 hw_nn
        _ = wKernel K₀ (dist x₀ x) τ₀ := one_mul _
        _ ≤ (4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) := hw_le
  have hTilde_le : ThetaTilde C K₀ r₀ μ x₀ t₀ τ₀ ≤
      (4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) * M_area := by
    unfold ThetaTilde
    calc ∫ x, psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ₀ ∂(μ (t₀ - τ₀))
        ≤ ∫ _x, ((4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀)) ∂(μ (t₀ - τ₀)) :=
          integral_mono hInt (integrable_const _) hpt
      _ = (μ (t₀ - τ₀) Set.univ).toReal * ((4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀)) := by
          rw [integral_const, smul_eq_mul]; rfl
      _ ≤ M_area * ((4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀)) :=
          mul_le_mul_of_nonneg_right hμ_area (by positivity)
      _ = (4 * Real.pi * τ₀)⁻¹ * Real.exp (16 * K₀ * τ₀) * M_area := mul_comm _ _
  unfold ThetaHat at hMon
  linarith

/-- **Lemma 4.1 Step 2 (Unconditional Dyadic-Annuli Gaussian Tail Bound):**
For `τ > 0`, `R ≥ √τ` (i.e. `R² ≥ τ`), `Λ ≥ 0`, and `16 K₀ τ' ≤ 1`, the infinite dyadic-annuli
sum obeys
`∑' m : ℕ, (exp(16 K₀ τ') / (4 π τ)) * exp(-(2^m * R)² / (5 τ)) * (Λ * (2^(m+1) * R)²) ≤ (4800 * exp 1 * Λ / π) * exp(-R² / (6 τ))`. -/
theorem lem41_step2_dyadic_annuli_tail {τ R Λ K₀τ' : ℝ}
    (hτ : 0 < τ) (hR : τ ≤ R ^ 2) (hΛ : 0 ≤ Λ) (hK : K₀τ' ≤ 1) :
    let term : ℕ → ℝ := fun m =>
      (Real.exp K₀τ' / (4 * Real.pi * τ)) *
        Real.exp (-((2 : ℝ) ^ m * R) ^ 2 / (5 * τ)) * (Λ * ((2 : ℝ) ^ (m + 1) * R) ^ 2)
    Summable term ∧
    (∑' m : ℕ, term m) ≤ (4800 * Real.exp 1 * Λ / Real.pi) * Real.exp (-(R ^ 2) / (6 * τ)) := by
  intro term
  set u := R ^ 2 / τ with hu_def
  have hu_ge1 : 1 ≤ u := (one_le_div hτ).mpr hR
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Bound each term by ((3600 * exp 1 * Λ / π) * exp(-u / 6)) * (1/4)^m
  set C0 := (3600 * Real.exp 1 * Λ / Real.pi) * Real.exp (-(R ^ 2) / (6 * τ))
  have hC0_nn : 0 ≤ C0 := by positivity
  have hterm_nn : ∀ m : ℕ, 0 ≤ term m := fun m => by dsimp [term]; positivity
  have hterm_le : ∀ m : ℕ, term m ≤ C0 * (1 / 4 : ℝ) ^ m := by
    intro m
    have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have h4m_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hpow2 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    have hpow2s : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * (4 : ℝ) ^ m := by
      rw [pow_succ (2 : ℝ) m, mul_pow, hpow2]; ring
    have hrew : term m =
        (Real.exp K₀τ' * Λ / Real.pi) * ((4 : ℝ) ^ m * u) *
          Real.exp (-((4 : ℝ) ^ m * u) / 5) := by
      dsimp [term, u]
      rw [mul_pow, mul_pow, hpow2, hpow2s]
      field_simp [ne_of_gt hτ, ne_of_gt hpi]
    -- Exponent split: 4^m u / 5 ≥ u / 6 + 4^m u / 30 (since 6 * 4^m - 5 ≥ 4^m)
    have hexp_split : -((4 : ℝ) ^ m * u) / 5 ≤ -(u / 6) + -((4 : ℝ) ^ m * u / 30) := by
      have h6 : (4 : ℝ) ^ m ≤ 6 * (4 : ℝ) ^ m - 5 := by linarith
      have h6u : (4 : ℝ) ^ m * u ≤ (6 * (4 : ℝ) ^ m - 5) * u := by nlinarith
      linarith
    have hexp_le1 : Real.exp (-((4 : ℝ) ^ m * u) / 5) ≤
        Real.exp (-(u / 6)) * Real.exp (-((4 : ℝ) ^ m * u / 30)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_split
    -- Quadratic lower bound on exp(y): exp(4^m u / 30) = (exp(4^m u / 60))² ≥ (4^m u / 60)²
    set y := (4 : ℝ) ^ m * u / 60
    have hy_pos : 0 < y := by positivity
    have hey_ge : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hexp2_ge : y ^ 2 ≤ Real.exp ((4 : ℝ) ^ m * u / 30) := by
      have h2y : (4 : ℝ) ^ m * u / 30 = y + y := by dsimp [y]; ring
      rw [h2y, Real.exp_add, sq]
      exact mul_le_mul hey_ge hey_ge (le_of_lt hy_pos) (le_of_lt (Real.exp_pos y))
    have hexp_inv : Real.exp (-((4 : ℝ) ^ m * u / 30)) ≤ (y ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (sq_pos_of_pos hy_pos) hexp2_ge
    have hprod_le : ((4 : ℝ) ^ m * u) * Real.exp (-((4 : ℝ) ^ m * u / 30)) ≤
        3600 * (1 / 4 : ℝ) ^ m := by
      have h1 : ((4 : ℝ) ^ m * u) * Real.exp (-((4 : ℝ) ^ m * u / 30)) ≤
          ((4 : ℝ) ^ m * u) * (y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      have h2 : ((4 : ℝ) ^ m * u) * (y ^ 2)⁻¹ = 3600 / ((4 : ℝ) ^ m * u) := by
        dsimp [y]; field_simp [ne_of_gt h4m_pos, show u ≠ 0 by linarith]; ring
      have h3 : 3600 / ((4 : ℝ) ^ m * u) ≤ 3600 / (4 : ℝ) ^ m :=
        div_le_div_of_nonneg_left (by norm_num) h4m_pos (by nlinarith)
      have h4 : 3600 / (4 : ℝ) ^ m = 3600 * (1 / 4 : ℝ) ^ m := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    have hexpK : Real.exp K₀τ' ≤ Real.exp 1 := Real.exp_le_exp.mpr hK
    have hu6 : -(u / 6) = -(R ^ 2) / (6 * τ) := by
      dsimp [u]; field_simp [ne_of_gt hτ]
    rw [hrew]
    calc (Real.exp K₀τ' * Λ / Real.pi) * ((4 : ℝ) ^ m * u) * Real.exp (-((4 : ℝ) ^ m * u) / 5)
        ≤ (Real.exp 1 * Λ / Real.pi) * ((4 : ℝ) ^ m * u) *
            (Real.exp (-(u / 6)) * Real.exp (-((4 : ℝ) ^ m * u / 30))) := by
          have hA : Real.exp K₀τ' * Λ / Real.pi ≤ Real.exp 1 * Λ / Real.pi :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexpK hΛ) (le_of_lt hpi)
          have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ (4 : ℝ) ^ m * u by positivity)
          exact mul_le_mul hB hexp_le1 (by positivity) (by positivity)
      _ = (Real.exp 1 * Λ / Real.pi) * Real.exp (-(u / 6)) *
            (((4 : ℝ) ^ m * u) * Real.exp (-((4 : ℝ) ^ m * u / 30))) := by ring
      _ ≤ (Real.exp 1 * Λ / Real.pi) * Real.exp (-(u / 6)) * (3600 * (1 / 4 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = C0 * (1 / 4 : ℝ) ^ m := by dsimp [C0]; rw [hu6]; ring
  have hGeom : HasSum (fun m : ℕ => C0 * (1 / 4 : ℝ) ^ m) (C0 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C0
  have hSumm : Summable term :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hGeom.summable
  refine ⟨hSumm, ?_⟩
  calc ∑' m : ℕ, term m
      ≤ ∑' m : ℕ, C0 * (1 / 4 : ℝ) ^ m := hSumm.tsum_le_tsum hterm_le hGeom.summable
    _ = C0 * (1 - 1 / 4)⁻¹ := hGeom.tsum_eq
    _ = (4800 * Real.exp 1 * Λ / Real.pi) * Real.exp (-(R ^ 2) / (6 * τ)) := by
        dsimp [C0]; norm_num; ring

/-- **Lemma 4.1 Step 2 (Unconditional Outer-Annulus Decay as `λ → 0⁺`):**
On `B(x_i, r₀) \ B(x_i, ρ_ar)`, the outer-annulus integral bound
`(4 π λ² τ)⁻¹ * exp(-ρ_ar² / (5 λ² τ) + 16 K₀ λ² τ) * M_area` converges to `0` as `λ → 0⁺`! -/
theorem lem41_step2_outer_annulus_decay {ρ_ar τ K₀ M_area : ℝ}
    (hρ : 0 < ρ_ar) (hτ : 0 < τ) (hK₀ : 0 ≤ K₀) (hM : 0 ≤ M_area) :
    Tendsto
      (fun lam : ℝ =>
        (4 * Real.pi * lam ^ 2 * τ)⁻¹ *
          Real.exp (-(ρ_ar ^ 2) / (5 * lam ^ 2 * τ) + 16 * K₀ * lam ^ 2 * τ) * M_area)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  -- Use quadratic lower bound exp(x) ≥ (x / 2)² for x > 0 so (1 / u) exp(-c / u) ≤ (4 / c²) u → 0!
  have hpi : 0 < Real.pi := Real.pi_pos
  let C_dom : ℝ := (25 * Real.exp (16 * K₀ * τ) * M_area * τ) / (Real.pi * ρ_ar ^ 4)
  have hDom_tend : Tendsto (fun lam : ℝ => C_dom * lam ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun lam : ℝ => C_dom * lam ^ 2) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  refine squeeze_zero' (g := fun lam : ℝ => C_dom * lam ^ 2) ?_ ?_ hDom_tend
  · exact eventually_nhdsWithin_of_forall fun lam hlam => by positivity
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with lam hlam hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam] at hball
    have hlam_pos : 0 < lam := hlam
    have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
    have hlam2_le1 : lam ^ 2 ≤ 1 := by nlinarith
    have hK_le : 16 * K₀ * lam ^ 2 * τ ≤ 16 * K₀ * τ := by
      have : 16 * K₀ * τ * lam ^ 2 ≤ 16 * K₀ * τ * 1 :=
        mul_le_mul_of_nonneg_left hlam2_le1 (by positivity)
      linarith
    set y := ρ_ar ^ 2 / (10 * lam ^ 2 * τ)
    have hy_pos : 0 < y := by positivity
    have hey : y ^ 2 ≤ Real.exp (ρ_ar ^ 2 / (5 * lam ^ 2 * τ)) := by
      have h2y : ρ_ar ^ 2 / (5 * lam ^ 2 * τ) = y + y := by
        dsimp [y]; field_simp [ne_of_gt hlam2_pos, ne_of_gt hτ]; ring
      rw [h2y, Real.exp_add, sq]
      have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      exact mul_le_mul h1 h1 (le_of_lt hy_pos) (le_of_lt (Real.exp_pos y))
    have hexp_inv : Real.exp (-(ρ_ar ^ 2) / (5 * lam ^ 2 * τ)) ≤ (y ^ 2)⁻¹ := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (sq_pos_of_pos hy_pos) hey
    have hexp_split : Real.exp (-(ρ_ar ^ 2) / (5 * lam ^ 2 * τ) + 16 * K₀ * lam ^ 2 * τ) ≤
        (y ^ 2)⁻¹ * Real.exp (16 * K₀ * τ) := by
      rw [Real.exp_add]
      exact mul_le_mul hexp_inv (Real.exp_le_exp.mpr hK_le) (le_of_lt (Real.exp_pos _)) (by positivity)
    have h1 : (4 * Real.pi * lam ^ 2 * τ)⁻¹ *
        Real.exp (-(ρ_ar ^ 2) / (5 * lam ^ 2 * τ) + 16 * K₀ * lam ^ 2 * τ) * M_area ≤
        (4 * Real.pi * lam ^ 2 * τ)⁻¹ * ((y ^ 2)⁻¹ * Real.exp (16 * K₀ * τ)) * M_area := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_split (by positivity)) hM
    have h2 : (4 * Real.pi * lam ^ 2 * τ)⁻¹ * ((y ^ 2)⁻¹ * Real.exp (16 * K₀ * τ)) * M_area =
        C_dom * lam ^ 2 := by
      dsimp [y, C_dom]
      field_simp [ne_of_gt hpi, ne_of_gt hlam2_pos, ne_of_gt hτ, ne_of_gt hρ]
      ring
    linarith

/-- **Lemma 4.1(2) (Curved One-Sided Density Drop via `[CCMS24b, Proposition 4.1]`):**
Combining Step 1 (shrinker limit `Σ_*` with `genus(Σ_*) ≤ g`, `F(Σ_*) = Θ₀ ≤ Λ₀`), Step 2
(`Θ_lim ≤ densityAt B̃ X̃`), Step 3 (`entropy B̃ ≤ F(Σ_*)`), and Step 4 (`isOneSidedOf B̃ Σ_*`
and `X̃ ≠ (0, 0)`) with `CCMS24bDensityDropInput` immediately yields `Θ_lim ≤ Θ₀ - η₀`. -/
theorem lem41_part2_curved_density_drop {Shrinker AncientFlow : Type*}
    (CCMS : CCMS24bDensityDropInput Shrinker AncientFlow)
    {g : ℕ} {Λ₀ Θ₀ Θ_lim : ℝ}
    (S_star : Shrinker) (Btilde : AncientFlow) (Xtilde : E3 × ℝ)
    (hNG : CCMS.isNonGeneric S_star)
    (hGen : CCMS.genus S_star ≤ max 1 g)
    (hFeq : CCMS.F_val S_star = Θ₀)
    (hF_le : Θ₀ ≤ Λ₀)
    (hStep2 : Θ_lim ≤ CCMS.densityAt Btilde Xtilde)
    (hStep3 : CCMS.entropy Btilde ≤ CCMS.F_val S_star)
    (hStep4_side : CCMS.isOneSidedOf Btilde S_star)
    (hStep4_ne : Xtilde ≠ (0, 0)) :
    Θ_lim ≤ Θ₀ - CCMS.eta0 g Λ₀ := by
  have hdrop := CCMS.prop41_density_drop g Λ₀ S_star Btilde Xtilde
    hNG hGen (hFeq.symm ▸ hF_le) hStep3 hStep4_side hStep4_ne
  linarith

/-! ## 2. Unconditional Second-Countable Topology Theorem & Theorem 1.2 (`thm:generic`) -/

/-- **Unconditional Second-Countable Isolated-Points Theorem:**
In any second-countable topological space `X`, any subset `S : Set X` whose every point is
isolated in `S` is at most countable (`S.Countable`). -/
theorem second_countable_isolated_countable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X}
    (hIso : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ U ∩ S = {x}) :
    S.Countable := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hPick : ∀ x : S, ∃ U ∈ B, (x : X) ∈ U ∧ U ∩ S = {(x : X)} := by
    intro ⟨x, hx⟩
    obtain ⟨V, hV_open, hVS⟩ := hIso x hx
    have hxV : x ∈ V := by
      have : x ∈ V ∩ S := by rw [hVS]; exact rfl
      exact this.1
    obtain ⟨U, hUB, hxU, hUV⟩ := hB_basis.mem_nhds_iff.mp (hV_open.mem_nhds hxV)
    refine ⟨U, hUB, hxU, Set.Subset.antisymm ?_ ?_⟩
    · intro y ⟨hyU, hyS⟩
      have : y ∈ V ∩ S := ⟨hUV hyU, hyS⟩
      rwa [hVS] at this
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hxU, hx⟩
  choose f hfB hxf hfS using hPick
  have hf_inj : Function.Injective (fun x : S => (⟨f x, hfB x⟩ : B)) := by
    intro x₁ x₂ heq
    have hUeq : f x₁ = f x₂ := congr_arg Subtype.val heq
    have hx₂_in : (x₂ : X) ∈ f x₁ ∩ S := ⟨hUeq ▸ hxf x₂, x₂.2⟩
    rw [hfS x₁, Set.mem_singleton_iff] at hx₂_in
    exact Subtype.ext hx₂_in.symm
  have : Countable B := hB_count.to_subtype
  have : Countable S := Function.Injective.countable hf_inj
  exact Set.to_countable S

/-- **Theorem 1.2(1) (Countable Bad-Slice Foliation Theorem):**
Wires `lem41_part2_curved_density_drop` (`CCMS24bDensityDropInput`, `[CCMS24b, Proposition 4.1]`)
and `second_countable_isolated_countable` directly along any smooth nested normal foliation
`{Σ_s}_{s ∈ [-ε₀, ε₀]}` in a second-countable metric space `N` to prove that the bad-slice set
`E_∞ := {s ∈ [-ε₀, ε₀] | T_gen(Σ_s) < ⊤}` is **at most countable**.

Explicit hypotheses:
* `CCMS : CCMS24bDensityDropInput Shrinker AncientFlow` (`[CCMS24b, Prop. 4.1]`);
* `F : NormalFoliationData N`, `g : ℕ`, `Λ₀ : ℕ → ℝ`, `Tgen : ℝ → ℝ≥0∞`, `X_first : ℝ → N × ℝ`,
  `Theta_first : ℝ → ℝ`;
* `hBlowUp`: curved blow-up compactness & one-sided ancient limit (`S_star`, `Btilde`, `Xtilde`,
  `Θ_lim`) along any converging sequence `seq i → s₀`, `X_first (seq i) → X_first s₀` in `E_k`,
  obeying Steps 1–4 of Lemma 4.1. -/
theorem thm_1_2_part1_countable_bad_slices {N Shrinker AncientFlow : Type*} [MetricSpace N]
    [SecondCountableTopology N]
    (CCMS : CCMS24bDensityDropInput Shrinker AncientFlow)
    (F : NormalFoliationData N)
    (g : ℕ) (Λ₀ : ℕ → ℝ)
    (Tgen : ℝ → ℝ≥0∞)
    (X_first : ℝ → N × ℝ)
    (Theta_first : ℝ → ℝ)
    (hBlowUp : ∀ k : ℕ,
      ∀ s₀ ∈ Set.Icc (-F.ε₀) F.ε₀, Tgen s₀ ≤ ENNReal.ofReal ((k : ℝ) + 1) →
      ∀ seq : ℕ → ℝ,
        (∀ i : ℕ, seq i ∈ Set.Icc (-F.ε₀) F.ε₀ ∧ seq i ≠ s₀ ∧
          Tgen (seq i) ≤ ENNReal.ofReal ((k : ℝ) + 1)) →
        Tendsto seq atTop (nhds s₀) →
        Tendsto (fun i : ℕ => X_first (seq i)) atTop (nhds (X_first s₀)) →
        ∃ (S_star : Shrinker) (Btilde : AncientFlow) (Xtilde : E3 × ℝ) (Θ_lim : ℝ),
          CCMS.isNonGeneric S_star ∧
          CCMS.genus S_star ≤ max 1 g ∧
          CCMS.F_val S_star = Theta_first s₀ ∧
          Theta_first s₀ ≤ Λ₀ k ∧
          Θ_lim ≤ CCMS.densityAt Btilde Xtilde ∧
          CCMS.entropy Btilde ≤ CCMS.F_val S_star ∧
          CCMS.isOneSidedOf Btilde S_star ∧
          Xtilde ≠ (0, 0) ∧
          ∀ ε > 0, ∃ᶠ (i : ℕ) in atTop, Theta_first (seq i) ≤ Θ_lim + ε) :
    {s ∈ Set.Icc (-F.ε₀) F.ε₀ | Tgen s < ⊤}.Countable := by
  let E : ℕ → Set ℝ := fun k =>
    {s ∈ Set.Icc (-F.ε₀) F.ε₀ | Tgen s ≤ ENNReal.ofReal ((k : ℝ) + 1)}
  have hUnion : {s ∈ Set.Icc (-F.ε₀) F.ε₀ | Tgen s < ⊤} = ⋃ k : ℕ, E k := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨hsI, hlt⟩
      have hne : Tgen s ≠ ⊤ := ne_of_lt hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (Tgen s).toReal
      refine ⟨k, hsI, ?_⟩
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rintro ⟨k, hsI, hle⟩
      exact ⟨hsI, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩
  rw [hUnion]
  apply Set.countable_iUnion
  intro k
  -- Embed E k injectively into the second-countable metric space Z := ℝ × (N × ℝ) × ℝ
  let p : ℝ → ℝ × (N × ℝ) × ℝ := fun s => (s, X_first s, Theta_first s)
  have hp_inj : Function.Injective p := fun s₁ s₂ heq => congr_arg Prod.fst heq
  set η₀ := CCMS.eta0 g (Λ₀ k)
  have hη₀_pos : 0 < η₀ := CCMS.heta0_pos g (Λ₀ k)
  -- Show every point of p '' E k is isolated in p '' E k
  have hIso : ∀ z ∈ p '' E k, ∃ U : Set (ℝ × (N × ℝ) × ℝ), IsOpen U ∧ U ∩ (p '' E k) = {z} := by
    rintro _ ⟨s₀, hs₀E, rfl⟩
    suffices hEx : ∃ r > 0, Metric.ball (p s₀) r ∩ (p '' E k) = {p s₀} by
      obtain ⟨r, _, hball⟩ := hEx
      exact ⟨Metric.ball (p s₀) r, Metric.isOpen_ball, hball⟩
    by_contra hNotIso
    push Not at hNotIso
    have hSeq : ∀ i : ℕ, ∃ s ∈ E k, s ≠ s₀ ∧ dist (p s) (p s₀) < 1 / ((i : ℝ) + 1) := by
      intro i
      have hr : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      have hne := hNotIso (1 / ((i : ℝ) + 1)) hr
      have hsub : {p s₀} ⊆ Metric.ball (p s₀) (1 / ((i : ℝ) + 1)) ∩ (p '' E k) := by
        intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
        exact ⟨Metric.mem_ball_self hr, ⟨s₀, hs₀E, rfl⟩⟩
      have hnot_sub : ¬ (Metric.ball (p s₀) (1 / ((i : ℝ) + 1)) ∩ (p '' E k) ⊆ {p s₀}) :=
        fun h => hne (Set.Subset.antisymm h hsub)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨z, ⟨hzB, ⟨s, hsE, rfl⟩⟩, hzNe⟩ := hnot_sub
      exact ⟨s, hsE, fun heq => hzNe (by rw [heq]; rfl), Metric.mem_ball.mp hzB⟩
    choose seq hseqE hseqNe hseqDist using hSeq
    have hp_tend : Tendsto (fun i : ℕ => p (seq i)) atTop (nhds (p s₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun i hi => lt_trans (hseqDist i) ?_⟩
      calc 1 / ((i : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1)
        _ < ε := hM
    have hs_tend : Tendsto seq atTop (nhds s₀) :=
      (continuous_fst.continuousAt.tendsto.comp hp_tend)
    have hX_tend : Tendsto (fun i : ℕ => X_first (seq i)) atTop (nhds (X_first s₀)) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_tend)
    have hΘ_tend : Tendsto (fun i : ℕ => Theta_first (seq i)) atTop (nhds (Theta_first s₀)) :=
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp_tend)
    obtain ⟨S_star, Btilde, Xtilde, Θ_lim, hNG, hGen, hFeq, hFle, hS2, hS3, hS4a, hS4b, hFreqLim⟩ :=
      hBlowUp k s₀ hs₀E.1 hs₀E.2 seq
        (fun i => ⟨(hseqE i).1, hseqNe i, (hseqE i).2⟩) hs_tend hX_tend
    -- Wire lem41_part2_curved_density_drop directly to obtain Θ_lim ≤ Theta_first s₀ - η₀
    have hDropLim : Θ_lim ≤ Theta_first s₀ - η₀ :=
      lem41_part2_curved_density_drop CCMS S_star Btilde Xtilde hNG hGen hFeq hFle hS2 hS3 hS4a hS4b
    have hFreq : ∃ᶠ (i : ℕ) in atTop, Theta_first (seq i) ≤ Theta_first s₀ - η₀ / 2 :=
      (hFreqLim (η₀ / 2) (by linarith)).mono fun i hi => by linarith
    -- Contradiction: hΘ_tend puts Theta_first (seq i) > Theta_first s₀ - η₀ / 2 eventually!
    have hEv : ∀ᶠ (i : ℕ) in atTop, Theta_first s₀ - η₀ / 2 < Theta_first (seq i) := by
      rw [Metric.tendsto_atTop] at hΘ_tend
      obtain ⟨M, hM⟩ := hΘ_tend (η₀ / 2) (by linarith)
      rw [Filter.eventually_atTop]
      refine ⟨M, fun i hi => ?_⟩
      have hd := hM i hi
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    obtain ⟨i, hi1, hi2⟩ := (hFreq.and_eventually hEv).exists
    linarith
  have hCountImg : (p '' E k).Countable := second_countable_isolated_countable hIso
  exact (hCountImg.preimage hp_inj).mono (Set.subset_preimage_image p (E k))

/-- **Theorem 1.2(2) (Density of `G_∞` and `G_T` from Foliation Countability):**
If every `S ∈ S_sep` admits a continuous normal foliation curve `γ : ℝ → S_sep` with `γ 0 = S`
and `ε₀ > 0` whose bad-slice set `{s ∈ [-ε₀, ε₀] | Tgen (γ s) < ⊤}` is countable, then
`G_∞ = ⋂_{k=1}^∞ G_k` is **dense** in `S_sep` (and hence every `G_T` is dense in `S_sep`). -/
theorem thm_1_2_part2_dense_Ginf {S_sep : Type*} [TopologicalSpace S_sep]
    (Tgen : S_sep → ℝ≥0∞)
    (hFoliation : ∀ S : S_sep, ∃ (ε₀ : ℝ) (γ : ℝ → S_sep),
      0 < ε₀ ∧ Continuous γ ∧ γ 0 = S ∧
      {s ∈ Set.Icc (-ε₀) ε₀ | Tgen (γ s) < ⊤}.Countable) :
    Dense (genericSetGlobal Tgen) ∧
    (∀ T : ℝ, Dense (genericSetHorizon Tgen T)) := by
  have hDenseInf : Dense (genericSetGlobal Tgen) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨S, hSU⟩ := hUne
    obtain ⟨ε₀, γ, hε₀, hγ_cont, hγ0, hBad_count⟩ := hFoliation S
    have hOpenPre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' U := by simp [hγ0, hSU]
    rw [Metric.isOpen_iff] at hOpenPre
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hOpenPre 0 h0_mem
    set δ := min ε₀ δ₁
    have hδ_pos : 0 < δ := lt_min hε₀ hδ₁_pos
    -- Set.Ioo 0 δ is uncountable, whereas {s ∈ Icc (-ε₀) ε₀ | Tgen (γ s) < ⊤} is countable!
    have hNotSub : ¬ (Set.Ioo (0 : ℝ) δ ⊆ {s ∈ Set.Icc (-ε₀) ε₀ | Tgen (γ s) < ⊤}) := by
      intro hsub
      have hCountIoo : (Set.Ioo (0 : ℝ) δ).Countable := hBad_count.mono hsub
      have hvol0 : volume (Set.Ioo (0 : ℝ) δ) = 0 := hCountIoo.measure_zero volume
      rw [Real.volume_Ioo] at hvol0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)) hvol0
    rw [Set.not_subset] at hNotSub
    obtain ⟨s, hs_Ioo, hs_notBad⟩ := hNotSub
    have hs_Icc : s ∈ Set.Icc (-ε₀) ε₀ :=
      ⟨by linarith [hs_Ioo.1], le_trans (le_of_lt hs_Ioo.2) (min_le_left _ _)⟩
    have hTgen_top : Tgen (γ s) = ⊤ := by
      by_contra hne
      exact hs_notBad ⟨hs_Icc, lt_top_iff_ne_top.mpr hne⟩
    have hγs_U : γ s ∈ U := by
      apply hδ₁_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_Ioo.1]
      exact lt_of_lt_of_le hs_Ioo.2 (min_le_right _ _)
    have hγs_Ginf : γ s ∈ genericSetGlobal Tgen := by
      rw [genericSetGlobal, Set.mem_iInter]
      intro k
      show ENNReal.ofReal ((k : ℝ) + 1) < Tgen (γ s)
      rw [hTgen_top]
      exact ENNReal.ofReal_lt_top
    exact ⟨γ s, hγs_U, hγs_Ginf⟩
  refine ⟨hDenseInf, fun T => hDenseInf.mono ?_⟩
  intro S hS
  rw [genericSetGlobal, Set.mem_iInter] at hS
  obtain ⟨k, hk⟩ := exists_nat_gt T
  have hk_mem : ENNReal.ofReal ((k : ℝ) + 1) < Tgen S := hS k
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hk_mem

/-- **Theorem 1.2(2) (Openness of `G_T` via Sandwiching & Universal Entropy Gap `Υ > λ₁`):**
In a first-countable space `S_sep`, if every sequence `S_i → S ∈ G_T` with `Tgen (S_i) ≤ T`
admits a subsequential limit time `t_* ≤ T` and point `X_*` where curved monotonicity +
sandwiching yields `CHH.Upsilon ≤ Θ_limit ≤ CHH.lambda1Cylinder`, then `G_T` is **open**! -/
theorem thm_1_2_part2_open_GT {S_sep Shrinker : Type*} [TopologicalSpace S_sep]
    [FirstCountableTopology S_sep]
    (CHH : CHH22EntropyGapInput Shrinker)
    (Tgen : S_sep → ℝ≥0∞) (T : ℝ)
    (hContra : ∀ (S : S_sep) (seq : ℕ → S_sep),
      S ∈ genericSetHorizon Tgen T →
      Tendsto seq atTop (nhds S) →
      (∀ i : ℕ, Tgen (seq i) ≤ ENNReal.ofReal T) →
      ∃ (S_ng S_lim : Shrinker),
        CHH.isSmoothMultOneShrinker S_ng ∧ ¬ CHH.isGenericShrinker S_ng ∧
        CHH.isSmoothMultOneShrinker S_lim ∧ CHH.isGenericShrinker S_lim ∧
        CHH.entropy S_ng ≤ CHH.entropy S_lim) :
    IsOpen (genericSetHorizon Tgen T) := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro seq S hseq hTend
  by_contra hS_in
  have hS_G : S ∈ genericSetHorizon Tgen T := by
    simpa [Set.mem_compl_iff] using hS_in
  have hseq_le : ∀ i : ℕ, Tgen (seq i) ≤ ENNReal.ofReal T := by
    intro i
    have hi : seq i ∉ genericSetHorizon Tgen T := hseq i
    exact not_lt.mp hi
  obtain ⟨S_ng, S_lim, h1, h2, h3, h4, hle⟩ := hContra S seq hS_G hTend hseq_le
  have hge_Ups : CHH.Upsilon ≤ CHH.entropy S_ng := by
    by_contra hlt
    push Not at hlt
    exact h2 (CHH.generic_of_entropy_lt S_ng h1 hlt)
  have hle_lam : CHH.entropy S_lim ≤ lambda1Cylinder := CHH.generic_entropy_le S_lim h3 h4
  linarith [CHH.hUpsilon_gt]

/-- **Theorem 1.2 (`thm:generic` — Complete Assembled Statement):**
Wires `lem41_part2_curved_density_drop` → `thm_1_2_part1_countable_bad_slices` →
`thm_1_2_part2_dense_Ginf` and `thm_1_2_part2_open_GT` directly together to prove:
1. For every finite `T > 0`, `G_T` is open and dense in `S_sep`;
2. The global generic set `G_∞ = ⋂_{k=1}^∞ G_k` is a dense `G_δ` (comeager) subset of `S_sep`.

Explicit hypotheses:
* `CHH : CHH22EntropyGapInput Shrinker` (`[CHH22, Cor. 1.4]` / `[BW17, Cor. 1.2]`);
* `CCMS : CCMS24bDensityDropInput Shrinker AncientFlow` (`[CCMS24b, Prop. 4.1]`);
* `Tgen : S_sep → ℝ≥0∞` (generic-horizon map on `S_sep`);
* `hTubular`: for each `S : S_sep`, existence of a continuous tubular normal foliation
  `(F : NormalFoliationData N, γ : ℝ → S_sep)` with `γ 0 = S`, genus ceiling `g`, density
  ceilings `Λ₀`, first-nongeneric selectors `(X_first, Theta_first)`, and curved blow-up limit
  satisfying Steps 1–4 of Lemma 4.1 (countability of bad slices along `γ` is **proved**, not
  assumed, via `thm_1_2_part1_countable_bad_slices`);
* `hOpenContra`: sandwiching + `[CompI]` compactness + curved Gaussian USC along
  `seq i → S ∈ G_T` (`Tgen (seq i) ≤ T`) yielding `CHH.entropy S_ng ≤ CHH.entropy S_lim`. -/
theorem thm_1_2_generic {N S_sep Shrinker AncientFlow : Type*} [MetricSpace N]
    [SecondCountableTopology N] [TopologicalSpace S_sep] [FirstCountableTopology S_sep]
    (CHH : CHH22EntropyGapInput Shrinker)
    (CCMS : CCMS24bDensityDropInput Shrinker AncientFlow)
    (Tgen : S_sep → ℝ≥0∞)
    (hTubular : ∀ S : S_sep,
      ∃ (F : NormalFoliationData N) (γ : ℝ → S_sep) (g : ℕ) (Λ₀ : ℕ → ℝ)
        (X_first : ℝ → N × ℝ) (Theta_first : ℝ → ℝ),
        Continuous γ ∧ γ 0 = S ∧
        (∀ k : ℕ,
          ∀ s₀ ∈ Set.Icc (-F.ε₀) F.ε₀, Tgen (γ s₀) ≤ ENNReal.ofReal ((k : ℝ) + 1) →
          ∀ seq : ℕ → ℝ,
            (∀ i : ℕ, seq i ∈ Set.Icc (-F.ε₀) F.ε₀ ∧ seq i ≠ s₀ ∧
              Tgen (γ (seq i)) ≤ ENNReal.ofReal ((k : ℝ) + 1)) →
            Tendsto seq atTop (nhds s₀) →
            Tendsto (fun i : ℕ => X_first (seq i)) atTop (nhds (X_first s₀)) →
            ∃ (S_star : Shrinker) (Btilde : AncientFlow) (Xtilde : E3 × ℝ) (Θ_lim : ℝ),
              CCMS.isNonGeneric S_star ∧
              CCMS.genus S_star ≤ max 1 g ∧
              CCMS.F_val S_star = Theta_first s₀ ∧
              Theta_first s₀ ≤ Λ₀ k ∧
              Θ_lim ≤ CCMS.densityAt Btilde Xtilde ∧
              CCMS.entropy Btilde ≤ CCMS.F_val S_star ∧
              CCMS.isOneSidedOf Btilde S_star ∧
              Xtilde ≠ (0, 0) ∧
              ∀ ε > 0, ∃ᶠ (i : ℕ) in atTop, Theta_first (seq i) ≤ Θ_lim + ε))
    (hOpenContra : ∀ (T : ℝ), 0 < T → ∀ (S : S_sep) (seq : ℕ → S_sep),
      S ∈ genericSetHorizon Tgen T →
      Tendsto seq atTop (nhds S) →
      (∀ i : ℕ, Tgen (seq i) ≤ ENNReal.ofReal T) →
      ∃ (S_ng S_lim : Shrinker),
        CHH.isSmoothMultOneShrinker S_ng ∧ ¬ CHH.isGenericShrinker S_ng ∧
        CHH.isSmoothMultOneShrinker S_lim ∧ CHH.isGenericShrinker S_lim ∧
        CHH.entropy S_ng ≤ CHH.entropy S_lim) :
    (∀ T : ℝ, 0 < T → IsOpen (genericSetHorizon Tgen T) ∧ Dense (genericSetHorizon Tgen T)) ∧
    IsGδ (genericSetGlobal Tgen) ∧
    Dense (genericSetGlobal Tgen) := by
  have hFoliation : ∀ S : S_sep, ∃ (ε₀ : ℝ) (γ : ℝ → S_sep),
      0 < ε₀ ∧ Continuous γ ∧ γ 0 = S ∧
      {s ∈ Set.Icc (-ε₀) ε₀ | Tgen (γ s) < ⊤}.Countable := by
    intro S
    obtain ⟨F, γ, g, Λ₀, X_first, Theta_first, hγ_cont, hγ0, hBlowUp⟩ := hTubular S
    exact ⟨F.ε₀, γ, F.hε₀_pos, hγ_cont, hγ0,
      thm_1_2_part1_countable_bad_slices CCMS F g Λ₀ (fun s => Tgen (γ s))
        X_first Theta_first hBlowUp⟩
  have hDense := thm_1_2_part2_dense_Ginf Tgen hFoliation
  have hOpen : ∀ T : ℝ, 0 < T → IsOpen (genericSetHorizon Tgen T) := fun T hT =>
    thm_1_2_part2_open_GT CHH Tgen T (hOpenContra T hT)
  have hGdelta : IsGδ (genericSetGlobal Tgen) :=
    IsGδ.iInter_of_isOpen fun k => hOpen ((k : ℝ) + 1) (by positivity)
  exact ⟨fun T hT => ⟨hOpen T hT, hDense.2 T⟩, hGdelta, hDense.1⟩

end CurvedMCFGeneric

end
