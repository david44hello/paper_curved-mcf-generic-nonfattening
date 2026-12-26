module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.GDelta.Basic

/-!
# Core Definitions for Curved MCF Non-Fattening, Generic Regularity, and `T_fat = T_disc`

Single shared definitions file for *Mean Curvature Flow Never Fattens Compactly
Separating 2-Spheres or Generic Orientable Surfaces in Bounded-Geometry 3-Manifolds* (Dave Goel,
2026). All compared definitions live in this single file so every downstream theorem shares
identical elaborated types.

Contents:
1. Bounded-geometry 3-manifold parameters (`BoundedGeomData`, eqs. `(1.1)`–`(1.2)`), reused
   from the companion formalization (`CurvedMCFMult1`, Apache-2.0, Dave Goel 2026).
2. Curved 3D backward heat kernel `wKernel`, radial cutoff `RadialCutoffData`, and monotone
   Gaussian area `ThetaTilde`/`ThetaHat` (`Prop 2.5`–`2.6`, reused from `CurvedMCFMult1`).
3. **4D product quartic-kernel supersolution** (`SurfaceFrame4D`, `wKernel4D`, `VDrift4D`,
   `boxStar4D`) and **calibrated curved paraboloid barrier** (`paraboloidDiv`) from Lemma 3.2.
4. **Weak set flows** (`WeakSetFlowData`, `Lem 2.8`), **separating level-set flows**
   (`LevelSetFlowData`) with exact half-space boundaries `Mplus`, `Mminus` in `N × [0, ∞)` and
   `ENNReal`-valued fattening/discrepancy times `T_fat`, `T_disc` (avoiding `Real.sSup` defaults!).
5. **Nested normal foliations** (`NormalFoliationData`), generic horizon `T_gen : ENNReal`,
   and the generic subsets `genericSetHorizon`, `genericSetGlobal` in the space of separating surfaces.
6. Explicit typed external-literature interfaces (ZERO custom `axiom`s):
   `BrendleGenusZeroInput` (`[Bre16, Thm. 2]`), `CHH22EntropyGapInput` (`[CHH22, Cor. 1.4]`),
   `HW20LocalizedAvoidanceInput` (`[HW20, Thm. A2]`), and `CCMS24bDensityDropInput`
   (`[CCMS24b, Prop. 4.1]`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

/-- Local Euclidean model for a 3-dimensional Riemannian tangent space `(T_x N^3, g_x)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Local Euclidean model for a 4-dimensional product tangent space `T_{(x, z)} (N^3 × ℝ)`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Vertical unit basis vector `∂_z = e_3 ∈ E4`. -/
def eVertical4D : E4 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)

/-! ## 1. Bounded-Geometry Ambient 3-Manifold Data (Reused from Companion `CurvedMCFMult1`) -/

/-- Bounded-geometry parameters for a connected complete smooth Riemannian 3-manifold `(N^3, g)`
satisfying equations `(1.1)`–`(1.2)` of the paper:
* `r_inj ∈ (0, ∞]` is half the injectivity radius lower bound (`inj(N^3, g) ≥ 2 r_inj`),
* `K k ≥ 0` bounds `sup |∇^k Rm_g|_g`, with `K 0 = K₀` also bounding `sup |Sec_g|`,
* `r₀ > 0` is the ambient geometric scale obeying `4 r₀ ≤ r_inj` and `K₀ r₀^2 ≤ 1/100`. -/
structure BoundedGeomData (N : Type*) [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] where
  r_inj : WithTop ℝ
  hr_inj_pos : (0 : WithTop ℝ) < r_inj
  K : ℕ → ℝ
  hK_nonneg : ∀ k : ℕ, 0 ≤ K k
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_inj : ((4 * r₀ : ℝ) : WithTop ℝ) ≤ r_inj
  hr₀_curv : K 0 * r₀ ^ 2 ≤ 1 / 100

namespace BoundedGeomData

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [ProperSpace N] [ConnectedSpace N]

/-- Sectional curvature ceiling `K₀ := K 0`. -/
def K₀ (G : BoundedGeomData N) : ℝ := G.K 0

theorem K₀_nonneg (G : BoundedGeomData N) : 0 ≤ G.K₀ := G.hK_nonneg 0

theorem K₀_r₀_sq_le (G : BoundedGeomData N) : G.K₀ * G.r₀ ^ 2 ≤ 1 / 100 := G.hr₀_curv

end BoundedGeomData

/-- Two-sided parabolic cylinder `P_g(x, t, r) := B_g(x, r) × [t - r^2, t + r^2]`. -/
def parabolicCyl {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) (t + r ^ 2)

/-- Backward parabolic cylinder `P_g^-(x, t, r) := B_g(x, r) × [t - r^2, t]`. -/
def parabolicCylBack {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) t

/-- Parabolic distance `d_P((x, t), (x', t')) := max (dist x x') √|t - t'|`. -/
def parabolicDist {N : Type*} [MetricSpace N] (X Y : N × ℝ) : ℝ :=
  max (dist X.1 Y.1) (Real.sqrt |X.2 - Y.2|)

/-! ## 2. Curved 3D Quartic Kernel, Radial Cutoff, and Monotone Gaussian Area -/

/-- Quartic radial deformation `f(r) := r^2 - K₀ r^4`. -/
def fQuad (K₀ r : ℝ) : ℝ := r ^ 2 - K₀ * r ^ 4

/-- First derivative `f'(r) = 2 r - 4 K₀ r^3`. -/
def fQuadDeriv (K₀ r : ℝ) : ℝ := 2 * r - 4 * K₀ * r ^ 3

/-- Curved supersolution backward heat kernel:
`w(r, τ) = (4πτ)^(-1) exp(-(r^2 - K₀ r^4)/(4τ) + 16 K₀ τ)`. -/
def wKernel (K₀ r τ : ℝ) : ℝ :=
  (4 * Real.pi * τ)⁻¹ * Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ)

/-- Universal cutoff absorption constant `C_cut := 8000` (companion `[CompI]`, Prop. 2.5(2)). -/
def C_cut : ℝ := 8000

/-- Universal monotone completion constant `C_mon := 25 * C_cut` (Prop. 2.6). -/
def C_mon : ℝ := 25 * C_cut

/-- Radial `C^2` cutoff profile `φ : ℝ → ℝ` with `φ ≡ 1` on `(-∞, 1/2]`, `φ ≡ 0` on `[3/4, ∞)`,
`0 ≤ φ ≤ 1`, `φ` nonincreasing, `|φ'| ≤ 10`, `|φ''| ≤ 200`. -/
structure RadialCutoffData where
  φ : ℝ → ℝ
  φ' : ℝ → ℝ
  φ'' : ℝ → ℝ
  hasDeriv₁ : ∀ s : ℝ, HasDerivAt φ (φ' s) s
  hasDeriv₂ : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s
  eq_one : ∀ s : ℝ, s ≤ 1 / 2 → φ s = 1
  eq_zero : ∀ s : ℝ, 3 / 4 ≤ s → φ s = 0
  nonneg : ∀ s : ℝ, 0 ≤ φ s
  le_one : ∀ s : ℝ, φ s ≤ 1
  antitone : Antitone φ
  deriv₁_bound : ∀ s : ℝ, |φ' s| ≤ 10
  deriv₂_bound : ∀ s : ℝ, |φ'' s| ≤ 200

/-- Quartic radial cutoff value `ψ(r) = φ(r / r₀)^4`. -/
def psiRadial (C : RadialCutoffData) (r₀ r : ℝ) : ℝ :=
  (C.φ (r / r₀)) ^ 4

/-- Ambient spatial cutoff `ψ_{x₀}(x) := φ(dist x₀ x / r₀)^4`. -/
def psiCutoff {N : Type*} [MetricSpace N] (C : RadialCutoffData) (r₀ : ℝ) (x₀ x : N) : ℝ :=
  psiRadial C r₀ (dist x₀ x)

/-- Measure-based localized curved Gaussian area `Θ̃^B_{(x₀, t₀)}(τ)` (Lemma 3.2). -/
def ThetaTilde {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) (K₀ r₀ : ℝ) (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ∫ x, psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ ∂(μ (t₀ - τ))

/-- Measure-based scale-invariant monotone Gaussian area `Θ̂^B_{(x₀, t₀)}(τ)` (Lemma 3.2). -/
def ThetaHat {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) (K₀ r₀ A₀ : ℝ) (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ThetaTilde C K₀ r₀ μ x₀ t₀ τ + C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ))

/-- Gaussian density of the round shrinking cylinder `λ₁ = √(2π / e) ≈ 1.520`
(threshold separating generic shrinkers from nongeneric shrinkers). -/
def lambda1Cylinder : ℝ := Real.sqrt (2 * Real.pi / Real.exp 1)

/-! ## 3. Lemma 3.2 — Calibrated Paraboloid Barrier & 4D Product Quartic Supersolution Kernel -/

/-- Calibrated translating-paraboloid divergence factor on `G_ε` (Lemma 3.2):
`div(e^{-z/ε} ν) = e^{-z/ε} (Δ(r^2)/L - 8 r^2 / L^3 - 7 / L)` with `L = √(4 r^2 + 49 ε^2)`. -/
def paraboloidDiv (Δr2 r z ε : ℝ) : ℝ :=
  let L := Real.sqrt (4 * r ^ 2 + 49 * ε ^ 2)
  Real.exp (-z / ε) * (Δr2 / L - 8 * r ^ 2 / L ^ 3 - 7 / L)

/-- Pointwise orthonormal frame of a smooth 3-dimensional hypersurface `Γ ⊂ (Ñ × ℝ, g̃ ⊕ dz²)`
at `(x, z)` with horizontal distance `r = d_{g̃}(x, x₀) ∈ [0, r₀)` and vertical offset `u = z - z₀`,
encoding the Riemannian Hessian comparison `2 - K₀ r^2 ≤ Hess_{g̃}(r^2)(e, e) ≤ 2 + K₀ r^2`
on horizontal unit vectors `e ⊥ e_z`. -/
structure SurfaceFrame4D (K₀ r₀ r u : ℝ) where
  e₁ : E4
  e₂ : E4
  e₃ : E4
  n : E4
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  he₃ : ‖e₃‖ = 1
  hn : ‖n‖ = 1
  he₁₂ : inner ℝ e₁ e₂ = 0
  he₁₃ : inner ℝ e₁ e₃ = 0
  he₂₃ : inner ℝ e₂ e₃ = 0
  he₁n : inner ℝ e₁ n = 0
  he₂n : inner ℝ e₂ n = 0
  he₃n : inner ℝ e₃ n = 0
  /-- Horizontal unit radial vector `∂_r ∈ T_x Ñ × {0} ⊂ E4` (`∂_r ⊥ ∂_z`). -/
  radDir : E4
  hradDir : ‖radDir‖ = 1
  hradDir_horiz : inner ℝ radDir eVertical4D = 0
  /-- Mean curvature vector `H ∈ (T Γ)^⊥` (orthogonal to `e₁, e₂, e₃`). -/
  H : E4
  hH₁ : inner ℝ H e₁ = 0
  hH₂ : inner ℝ H e₂ = 0
  hH₃ : inner ℝ H e₃ = 0
  /-- Horizontal ambient Hessian `Hess_{g̃}(r^2)` as a quadratic form on `E4` depending only
  on the horizontal projection (i.e., `v_h := v - ⟨v, e_z⟩ e_z`). -/
  hess_r2_horiz : E4 → ℝ
  /-- Standard Hessian comparison `(2.1)` on the horizontal component `v_h` of any vector `v`:
  `(2 - K₀ r^2) ‖v_h‖^2 ≤ Hess_{g̃}(r^2)(v_h, v_h) ≤ (2 + K₀ r^2) ‖v_h‖^2`. -/
  hess_r2_comp : ∀ v : E4,
    let vh := v - (inner ℝ v eVertical4D) • eVertical4D
    (2 - K₀ * r ^ 2) * ‖vh‖ ^ 2 ≤ hess_r2_horiz v ∧
    hess_r2_horiz v ≤ (2 + K₀ * r ^ 2) * ‖vh‖ ^ 2
  /-- Trace of `Hess_{g̃}(r^2)` over the 3D horizontal tangent space `T_x Ñ`:
  equals `∑_{a=1}^3 hess_r2_horiz e_a + hess_r2_horiz n` (since `{e₁, e₂, e₃, n}` is an
  orthonormal basis of `E4` and `hess_r2_horiz` vanishes on `e_z`), and satisfies
  `6 - 3 K₀ r^2 ≤ tr_{Ñ} Hess_{g̃}(r^2) ≤ 6 + 3 K₀ r^2`. -/
  hess_r2_trace_eq :
    6 - 3 * K₀ * r ^ 2 ≤
      hess_r2_horiz e₁ + hess_r2_horiz e₂ + hess_r2_horiz e₃ + hess_r2_horiz n

/-- Ambient Hessian of the 4D product potential `F(x, z) := f(r(x)) + (z - z₀)^2` along `v ∈ E4`:
`Hess F(v, v) = (1 - 2 K₀ r^2) Hess_{g̃}(r^2)(v_h, v_h) - 8 K₀ r^2 ⟨∂_r, v⟩^2 + 2 ⟨e_z, v⟩^2`. -/
def hessF4D (K₀ r : ℝ) (hess_r2_horiz : E4 → ℝ) (radDir v : E4) : ℝ :=
  (1 - 2 * K₀ * r ^ 2) * hess_r2_horiz v -
    8 * K₀ * r ^ 2 * (inner ℝ radDir v) ^ 2 +
    2 * (inner ℝ eVertical4D v) ^ 2

/-- Ambient gradient of `F(x, z) = f(r(x)) + (z - z₀)^2`:
`∇ F = f'(r) ∂_r + 2 u e_z`. -/
def gradF4D (K₀ r u : ℝ) (radDir : E4) : E4 :=
  (fQuadDeriv K₀ r) • radDir + (2 * u) • eVertical4D

/-- 4D product quartic supersolution kernel (Lemma 3.2):
`W(r, u, τ) = (4πτ)^(-3/2) exp(-(f(r) + u^2)/(4τ) + 22 K₀ τ)`. -/
def wKernel4D (K₀ r u τ : ℝ) : ℝ :=
  (4 * Real.pi * τ) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-(fQuad K₀ r + u ^ 2) / (4 * τ) + 22 * K₀ * τ)

/-- Normal projection onto `(T Γ)^⊥ = span{n}`: `v^⊥ = ⟨v, n⟩ n`. -/
def normalProj4D (n v : E4) : E4 :=
  (inner ℝ v n) • n

/-- 4D shrinker drift vector `V_{4D} = (1 / (4 τ)) (∇ F)^⊥`. -/
def VDrift4D {K₀ r₀ r u : ℝ} (τ : ℝ) (F : SurfaceFrame4D K₀ r₀ r u) : E4 :=
  (1 / (4 * τ)) • normalProj4D F.n (gradF4D K₀ r u F.radDir)

/-- Ambient time derivative `∂_t^{amb} W` at `τ = t₀ - t > 0`. -/
def dtAmbW4D (K₀ r u τ : ℝ) : ℝ :=
  (3 / (2 * τ) - (fQuad K₀ r + u ^ 2) / (4 * τ ^ 2) - 22 * K₀) * wKernel4D K₀ r u τ

/-- Ambient spatial gradient `∇ W = -(1 / (4 τ)) W ∇ F`. -/
def gradW4D (K₀ r u τ : ℝ) (radDir : E4) : E4 :=
  (-(1 / (4 * τ)) * wKernel4D K₀ r u τ) • gradF4D K₀ r u radDir

/-- Ambient Hessian `Hess W(e, e)` along a tangent vector `e`. -/
def hessW4D (K₀ r u τ : ℝ) (hess_r2_horiz : E4 → ℝ) (radDir e : E4) : ℝ :=
  ((1 / (16 * τ ^ 2)) * (inner ℝ (gradF4D K₀ r u radDir) e) ^ 2 -
    (1 / (4 * τ)) * hessF4D K₀ r hess_r2_horiz radDir e) * wKernel4D K₀ r u τ

/-- 4D conjugate-heat operator along a 3-dimensional hypersurface `Γ ⊂ Ñ × ℝ`:
`□_{4D}^* W = -∂_t^{amb} W - ∑_{a=1}^3 Hess W(e_a, e_a) - 2 ⟨∇ W, H⟩ + ‖H‖^2 W`. -/
def boxStar4D {K₀ r₀ r u : ℝ} (F : SurfaceFrame4D K₀ r₀ r u) (τ : ℝ) : ℝ :=
  -dtAmbW4D K₀ r u τ
    - (hessW4D K₀ r u τ F.hess_r2_horiz F.radDir F.e₁ +
       hessW4D K₀ r u τ F.hess_r2_horiz F.radDir F.e₂ +
       hessW4D K₀ r u τ F.hess_r2_horiz F.radDir F.e₃)
    - 2 * inner ℝ (gradW4D K₀ r u τ F.radDir) F.H
    + ‖F.H‖ ^ 2 * wKernel4D K₀ r u τ

/-! ## 4. Weak Set Flows, Separating Level-Set Flows, and `T_fat`, `T_disc` -/

/-- A weak set flow `M ⊂ N × I` in `(N^3, g)` with classical shrinking geodesic-sphere
sweep avoidance (reused from companion `CurvedMCFMult1` `Defs.lean`, Apache-2.0, Dave Goel 2026). -/
structure WeakSetFlowData {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] (G : BoundedGeomData N) where
  I : Set ℝ
  M : Set (N × ℝ)
  hM_sub : ∀ p ∈ M, p.2 ∈ I
  hM_closed : ∀ (p : N) (t : ℝ), t ∈ I →
    (∀ ε > 0, ∃ q ∈ M, dist q.1 p < ε ∧ |q.2 - t| < ε) → (p, t) ∈ M
  exists_two_points_at_dist : ∀ (p : N) (d : ℝ), 0 < d → d < G.r₀ →
    ∃ p₁ p₂ : N, p₁ ≠ p₂ ∧ dist p p₁ = d ∧ dist p p₂ = d
  sphere_sweep_avoidance : ∀ (pCenter : N) (r_lo r_hi : ℝ),
    0 < r_lo → r_lo < r_hi → r_hi ≤ G.r₀ →
    ∃ δ₀ > 0, ∀ (q : N) (s₀ δ ρ_min ρ_max : ℝ),
      r_lo ≤ ρ_min → ρ_min < ρ_max → ρ_max ≤ r_hi →
      0 < δ → δ ≤ δ₀ → 4.02 * δ < ρ_min ^ 2 →
      Set.Icc s₀ (s₀ + δ) ⊆ I →
      (∀ x : N, ρ_min ≤ dist pCenter x → dist pCenter x ≤ ρ_max → (x, s₀) ∉ M) →
      ρ_min ^ 2 - 3.98 * δ < (dist pCenter q) ^ 2 →
      (dist pCenter q) ^ 2 < ρ_max ^ 2 - 4.02 * δ →
      (q, s₀ + δ) ∉ M

/-- Time-slice `M_t := {x ∈ N | (x, t) ∈ M}` of a weak set flow. -/
def WeakSetFlowData.slice {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (W : WeakSetFlowData G) (t : ℝ) : Set N :=
  {x : N | (x, t) ∈ W.M}

/-- Nonnegative-time half-space `N × [0, ∞)` as a subtype of `N × ℝ` so topological boundaries
`∂_{N × [0, ∞)} K^±` are literally relative to `N × [0, ∞)` (including at `t = 0`). -/
abbrev HalfSpace (N : Type*) : Type _ := {p : N × ℝ // 0 ≤ p.2}

/-- Separating level-set mean curvature flow in `(N^3, g)` starting from `Σ = ∂ K^+` (`§3.1`):
given by a continuous level-set function `u : N × ℝ → ℝ` on `N × [0, ∞)` with
`K^+ = {u ≥ 0}`, `K^- = {u ≤ 0}`, `M = {u = 0}`, `M^+ = ∂_{N × [0, ∞)} K^+`,
`M^- = ∂_{N × [0, ∞)} K^-`. -/
structure LevelSetFlowData (N : Type*) [MetricSpace N] where
  u : N × ℝ → ℝ
  hu_cont : Continuous u

namespace LevelSetFlowData

variable {N : Type*} [MetricSpace N]

/-- Outer enclosed phase `K^+ := {(x, t) ∈ N × [0, ∞) | u(x, t) ≥ 0}`. -/
def Kplus (L : LevelSetFlowData N) : Set (N × ℝ) :=
  {p : N × ℝ | 0 ≤ p.2 ∧ 0 ≤ L.u p}

/-- Inner/complementary phase `K^- := {(x, t) ∈ N × [0, ∞) | u(x, t) ≤ 0}`. -/
def Kminus (L : LevelSetFlowData N) : Set (N × ℝ) :=
  {p : N × ℝ | 0 ≤ p.2 ∧ L.u p ≤ 0}

/-- Level-set flow `M := {(x, t) ∈ N × [0, ∞) | u(x, t) = 0} = K^+ ∩ K^-`. -/
def M (L : LevelSetFlowData N) : Set (N × ℝ) :=
  {p : N × ℝ | 0 ≤ p.2 ∧ L.u p = 0}

/-- Outermost flow `M^+ := ∂_{N × [0, ∞)} K^+` (boundary taken inside `N × [0, ∞)`). -/
def Mplus (L : LevelSetFlowData N) : Set (N × ℝ) :=
  {p : N × ℝ | ∃ hp : 0 ≤ p.2,
    (⟨p, hp⟩ : HalfSpace N) ∈ frontier {q : HalfSpace N | 0 ≤ L.u q.1}}

/-- Innermost flow `M^- := ∂_{N × [0, ∞)} K^-` (boundary taken inside `N × [0, ∞)`). -/
def Mminus (L : LevelSetFlowData N) : Set (N × ℝ) :=
  {p : N × ℝ | ∃ hp : 0 ≤ p.2,
    (⟨p, hp⟩ : HalfSpace N) ∈ frontier {q : HalfSpace N | L.u q.1 ≤ 0}}

/-- Time-slice of `K^+`, `K^-`, `M`, `M^+`, `M^-` at time `t`. -/
def KplusSlice (L : LevelSetFlowData N) (t : ℝ) : Set N := {x : N | (x, t) ∈ L.Kplus}
def KminusSlice (L : LevelSetFlowData N) (t : ℝ) : Set N := {x : N | (x, t) ∈ L.Kminus}
def MSlice (L : LevelSetFlowData N) (t : ℝ) : Set N := {x : N | (x, t) ∈ L.M}
def MplusSlice (L : LevelSetFlowData N) (t : ℝ) : Set N := {x : N | (x, t) ∈ L.Mplus}
def MminusSlice (L : LevelSetFlowData N) (t : ℝ) : Set N := {x : N | (x, t) ∈ L.Mminus}

/-- Fattening time `T_fat := sup {T > 0 : Int_{N^3}(M_t) = ∅ ∀ t ∈ [0, T)} ∈ [0, ∞]`
(Theorem 1.3(2), encoded in `ENNReal` so `⊤ = +∞` without `Real.sSup` unbounded defaults). -/
def T_fat (L : LevelSetFlowData N) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | 0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
    interior (L.MSlice t) = ∅}

/-- Discrepancy time `T_disc := sup {T > 0 : M^+_{[0, T)} = M^-_{[0, T)}} ∈ [0, ∞]`
(Theorem 1.3(2), encoded in `ENNReal` so `⊤ = +∞`). -/
def T_disc (L : LevelSetFlowData N) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | 0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
    L.MplusSlice t = L.MminusSlice t}

/-- Unconditional inclusion `M^+ ⊆ M = {t ≥ 0, u = 0}` from continuity of `u`. -/
theorem Mplus_subset_M (L : LevelSetFlowData N) : L.Mplus ⊆ L.M := by
  rintro p ⟨hp_nn, hp_fr⟩
  have hcl : IsClosed {q : HalfSpace N | 0 ≤ L.u q.1} :=
    isClosed_le continuous_const (L.hu_cont.comp continuous_subtypeVal)
  have hge : 0 ≤ L.u p := by
    have : (⟨p, hp_nn⟩ : HalfSpace N) ∈ {q : HalfSpace N | 0 ≤ L.u q.1} := by
      rw [← hcl.closure_eq]; exact hp_fr.1
    exact this
  refine ⟨hp_nn, le_antisymm ?_ hge⟩
  by_contra hpos; push Not at hpos
  have hopen : IsOpen {q : HalfSpace N | 0 < L.u q.1} :=
    isOpen_lt continuous_const (L.hu_cont.comp continuous_subtypeVal)
  exact hp_fr.2 (mem_interior.mpr ⟨_, fun q hq => show (0 : ℝ) ≤ L.u q.1 from le_of_lt hq, hopen, hpos⟩)

/-- Unconditional inclusion `M^- ⊆ M = {t ≥ 0, u = 0}` from continuity of `u`. -/
theorem Mminus_subset_M (L : LevelSetFlowData N) : L.Mminus ⊆ L.M := by
  rintro p ⟨hp_nn, hp_fr⟩
  have hcl : IsClosed {q : HalfSpace N | L.u q.1 ≤ 0} :=
    isClosed_le (L.hu_cont.comp continuous_subtypeVal) continuous_const
  have hle : L.u p ≤ 0 := by
    have : (⟨p, hp_nn⟩ : HalfSpace N) ∈ {q : HalfSpace N | L.u q.1 ≤ 0} := by
      rw [← hcl.closure_eq]; exact hp_fr.1
    exact this
  refine ⟨hp_nn, le_antisymm hle ?_⟩
  by_contra hneg; push Not at hneg
  have hopen : IsOpen {q : HalfSpace N | L.u q.1 < 0} :=
    isOpen_lt (L.hu_cont.comp continuous_subtypeVal) continuous_const
  exact hp_fr.2 (mem_interior.mpr ⟨_, fun q hq => show L.u q.1 ≤ 0 from le_of_lt hq, hopen, hneg⟩)

/-- Unconditional closedness of `M^+ = ∂_{N × [0, ∞)} K^+` in `N × ℝ`. -/
theorem isClosed_Mplus (L : LevelSetFlowData N) : IsClosed L.Mplus := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  by_cases hp_nn : 0 ≤ p.2
  · have hnot : (⟨p, hp_nn⟩ : HalfSpace N) ∈ (frontier {q : HalfSpace N | 0 ≤ L.u q.1})ᶜ :=
      fun hfr => hp ⟨hp_nn, hfr⟩
    have hopenH : IsOpen (frontier {q : HalfSpace N | 0 ≤ L.u q.1})ᶜ := isClosed_frontier.isOpen_compl
    rw [isOpen_induced_iff] at hopenH
    obtain ⟨U, hU_open, hU_pre⟩ := hopenH
    refine ⟨U, fun q hqU hqM => ?_, hU_open, ?_⟩
    · rcases hqM with ⟨hq_nn, hq_fr⟩
      have : (⟨q, hq_nn⟩ : HalfSpace N) ∈ (frontier {q : HalfSpace N | 0 ≤ L.u q.1})ᶜ :=
        hU_pre ▸ hqU
      exact this hq_fr
    · change (⟨p, hp_nn⟩ : HalfSpace N) ∈ Subtype.val ⁻¹' U
      rwa [hU_pre]
  · refine ⟨{q : N × ℝ | q.2 < 0}, fun q hq hqM => ?_, isOpen_lt continuous_snd continuous_const,
      lt_of_not_ge hp_nn⟩
    rcases hqM with ⟨hq_nn, _⟩
    exact not_lt_of_ge hq_nn hq

/-- Unconditional closedness of `M^- = ∂_{N × [0, ∞)} K^-` in `N × ℝ`. -/
theorem isClosed_Mminus (L : LevelSetFlowData N) : IsClosed L.Mminus := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  by_cases hp_nn : 0 ≤ p.2
  · have hnot : (⟨p, hp_nn⟩ : HalfSpace N) ∈ (frontier {q : HalfSpace N | L.u q.1 ≤ 0})ᶜ :=
      fun hfr => hp ⟨hp_nn, hfr⟩
    have hopenH : IsOpen (frontier {q : HalfSpace N | L.u q.1 ≤ 0})ᶜ := isClosed_frontier.isOpen_compl
    rw [isOpen_induced_iff] at hopenH
    obtain ⟨U, hU_open, hU_pre⟩ := hopenH
    refine ⟨U, fun q hqU hqM => ?_, hU_open, ?_⟩
    · rcases hqM with ⟨hq_nn, hq_fr⟩
      have : (⟨q, hq_nn⟩ : HalfSpace N) ∈ (frontier {q : HalfSpace N | L.u q.1 ≤ 0})ᶜ :=
        hU_pre ▸ hqU
      exact this hq_fr
    · change (⟨p, hp_nn⟩ : HalfSpace N) ∈ Subtype.val ⁻¹' U
      rwa [hU_pre]
  · refine ⟨{q : N × ℝ | q.2 < 0}, fun q hq hqM => ?_, isOpen_lt continuous_snd continuous_const,
      lt_of_not_ge hp_nn⟩
    rcases hqM with ⟨hq_nn, _⟩
    exact not_lt_of_ge hq_nn hq

/-- Unconditional closedness of each time-slice `M^+_t` in `N`. -/
theorem isClosed_MplusSlice (L : LevelSetFlowData N) (t : ℝ) : IsClosed (L.MplusSlice t) :=
  L.isClosed_Mplus.preimage (continuous_id.prodMk continuous_const)

/-- Unconditional closedness of each time-slice `M^-_t` in `N`. -/
theorem isClosed_MminusSlice (L : LevelSetFlowData N) (t : ℝ) : IsClosed (L.MminusSlice t) :=
  L.isClosed_Mminus.preimage (continuous_id.prodMk continuous_const)

/-- Unconditional spatial-boundary inclusion `∂_N (K^+_t) ⊆ M^+_t` for every `t ≥ 0`. -/
theorem frontier_KplusSlice_subset_MplusSlice (L : LevelSetFlowData N) {t : ℝ} (ht : 0 ≤ t) :
    frontier (L.KplusSlice t) ⊆ L.MplusSlice t := by
  intro x hx
  have hKp_eq : L.KplusSlice t = {y : N | 0 ≤ L.u (y, t)} := by
    ext y; simp [LevelSetFlowData.KplusSlice, LevelSetFlowData.Kplus, ht]
  have hKp_closed : IsClosed (L.KplusSlice t) := by
    rw [hKp_eq]; exact isClosed_le continuous_const (L.hu_cont.comp (continuous_id.prodMk continuous_const))
  have hxKp : x ∈ L.KplusSlice t := by rw [← hKp_closed.closure_eq]; exact hx.1
  refine ⟨ht, subset_closure (show (0 : ℝ) ≤ L.u (x, t) from hxKp.2), ?_⟩
  intro hint
  rw [mem_interior] at hint
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := hint
  let ι : N → HalfSpace N := fun y => ⟨(y, t), ht⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hU_open : IsOpen (ι ⁻¹' V) := hV_open.preimage hι_cont
  have hU_sub : ι ⁻¹' V ⊆ L.KplusSlice t := fun y hy => ⟨ht, hV_sub hy⟩
  exact hx.2 (mem_interior.mpr ⟨ι ⁻¹' V, hU_sub, hU_open, hxV⟩)

/-- Unconditional spatial-boundary inclusion `∂_N (K^-_t) ⊆ M^-_t` for every `t ≥ 0`. -/
theorem frontier_KminusSlice_subset_MminusSlice (L : LevelSetFlowData N) {t : ℝ} (ht : 0 ≤ t) :
    frontier (L.KminusSlice t) ⊆ L.MminusSlice t := by
  intro x hx
  have hKm_eq : L.KminusSlice t = {y : N | L.u (y, t) ≤ 0} := by
    ext y; simp [LevelSetFlowData.KminusSlice, LevelSetFlowData.Kminus, ht]
  have hKm_closed : IsClosed (L.KminusSlice t) := by
    rw [hKm_eq]; exact isClosed_le (L.hu_cont.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hxKm : x ∈ L.KminusSlice t := by rw [← hKm_closed.closure_eq]; exact hx.1
  refine ⟨ht, subset_closure (show L.u (x, t) ≤ 0 from hxKm.2), ?_⟩
  intro hint
  rw [mem_interior] at hint
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := hint
  let ι : N → HalfSpace N := fun y => ⟨(y, t), ht⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hU_open : IsOpen (ι ⁻¹' V) := hV_open.preimage hι_cont
  have hU_sub : ι ⁻¹' V ⊆ L.KminusSlice t := fun y hy => ⟨ht, hV_sub hy⟩
  exact hx.2 (mem_interior.mpr ⟨ι ⁻¹' V, hU_sub, hU_open, hxV⟩)

end LevelSetFlowData

/-! ## 5. Nested Normal Foliation & Generic-Time Sets (`§4`) -/

/-- Smooth nested normal foliation `{Σ_s}_{s ∈ [-ε₀, ε₀]}` encoded via its single continuous
viscosity level-set solution `u : N × ℝ → ℝ` (`eq:foliation-u`): for every `s ∈ [-ε₀, ε₀]`,
`K^+(s) = {u ≥ -s}`, `K^-(s) = {u ≤ -s}`, `M(Σ_s) = {u = -s}`. -/
structure NormalFoliationData (N : Type*) [MetricSpace N] where
  u : N × ℝ → ℝ
  hu_cont : Continuous u
  ε₀ : ℝ
  hε₀_pos : 0 < ε₀

namespace NormalFoliationData

variable {N : Type*} [MetricSpace N]

/-- The level-set flow of slice `Σ_s` is `u_s(x, t) := u(x, t) + s` (so `{u_s = 0} = {u = -s}`). -/
def sliceFlow (F : NormalFoliationData N) (s : ℝ) : LevelSetFlowData N where
  u := fun p => F.u p + s
  hu_cont := F.hu_cont.add continuous_const

end NormalFoliationData

/-- Generic-time horizon `T_gen : ℝ≥0∞` for a level-set flow `L` with a generic-tangent-flow
predicate `IsGenericTangent : N × ℝ → Prop` (meaning every backward tangent flow of `B^+` at
`(x, t)` is a multiplicity-one plane, round shrinking sphere, or round shrinking cylinder):
`T_gen := sup {T > 0 : M_{[0, T]} = M^-_{[0, T]} = M^+_{[0, T]} ∧ ∀ (x, t) ∈ M_{(0, T]}, IsGenericTangent (x, t)}`. -/
def T_gen {N : Type*} [MetricSpace N] (L : LevelSetFlowData N)
    (IsGenericTangent : N × ℝ → Prop) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | 0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ T →
    L.MSlice t = L.MminusSlice t ∧ L.MSlice t = L.MplusSlice t ∧
    (0 < t → ∀ x ∈ L.MSlice t, IsGenericTangent (x, t))}

/-- Finite-horizon generic set `G_T := {S ∈ S_sep | T_gen(S) > T}` (`Theorem 1.2(2)`). -/
def genericSetHorizon {S_sep : Type*} (Tgen : S_sep → ℝ≥0∞) (T : ℝ) : Set S_sep :=
  {S_surf : S_sep | ENNReal.ofReal T < Tgen S_surf}

/-- Global generic set `G_∞ := ⋂_{k=1}^∞ G_k` (`Theorem 1.2(2)`). -/
def genericSetGlobal {S_sep : Type*} (Tgen : S_sep → ℝ≥0∞) : Set S_sep :=
  ⋂ k : ℕ, genericSetHorizon Tgen ((k : ℝ) + 1)

/-! ## 6. Typed External Literature & Companion Paper Inputs (Zero Custom `axiom`s) -/

/-- **Brendle's Classification of Embedded Genus-0 Self-Shrinkers (`[Bre16, Theorem 2]`):**
Every smooth connected properly embedded self-shrinker `S ⊂ ℝ³` of genus `0` is a flat plane,
round sphere, or round cylinder (hence generic).
Source: S. Brendle, *Embedded self-similar shrinkers of genus 0*, Ann. of Math. (2) **183**
(2016), no. 2, 715–728, Theorem 2. -/
structure BrendleGenusZeroInput (Shrinker : Type*) where
  isSmoothEmbedded : Shrinker → Prop
  isConnected : Shrinker → Prop
  genus : Shrinker → ℕ
  isGenericShrinker : Shrinker → Prop
  brendle_thm2 : ∀ S : Shrinker,
    isSmoothEmbedded S → isConnected S → genus S = 0 → isGenericShrinker S

/-- **Choi–Haslhofer–Hershkovits & Bernstein–Wang Universal Entropy Gap (`[CHH22, Cor. 1.4]`,
`[BW17, Cor. 1.2]`, `[CCMS24b, Thm. 3.2]`):**
There exists a universal constant `Υ > λ₁ = √(2π / e)` such that every smooth connected
properly embedded multiplicity-one self-shrinker `S ⊂ ℝ³` with Gaussian density `< Υ` is a
flat plane, round shrinking sphere, or round shrinking cylinder. -/
structure CHH22EntropyGapInput (Shrinker : Type*) where
  Upsilon : ℝ
  hUpsilon_gt : lambda1Cylinder < Upsilon
  isSmoothMultOneShrinker : Shrinker → Prop
  isGenericShrinker : Shrinker → Prop
  entropy : Shrinker → ℝ
  generic_of_entropy_lt : ∀ S : Shrinker,
    isSmoothMultOneShrinker S → entropy S < Upsilon → isGenericShrinker S
  generic_entropy_le : ∀ S : Shrinker,
    isSmoothMultOneShrinker S → isGenericShrinker S → entropy S ≤ lambda1Cylinder

/-- **Chodosh–Choi–Mantoulidis–Schulze Euclidean One-Sided Ancient Density Drop
(`[CCMS24b, Proposition 4.1]`):**
Given a genus ceiling `g ≥ 1` and density ceiling `Λ₀ < ∞`, there exists `η₀ > 0` such that
for any smooth connected non-generic self-shrinker `Σ_*` with `genus(Σ_*) ≤ g` and
`F(Σ_*) ≤ Λ₀`, and any ancient cyclic unit-regular integral Brakke flow `B̃` in `ℝ³` with
`λ(B̃) ≤ F(Σ_*)` lying on one side of `M_{Σ_*}` on `τ < 0`, at every `X̃ ≠ (0, 0)` we have
`Θ_{B̃}(X̃) ≤ F(Σ_*) - η₀`.
Source: O. Chodosh, K. Choi, C. Mantoulidis, F. Schulze, *Revisiting generic mean curvature
flow in ℝ³*, arXiv:2409.01463v3 (2025), Proposition 4.1. -/
structure CCMS24bDensityDropInput (Shrinker AncientFlow : Type*) where
  genus : Shrinker → ℕ
  F_val : Shrinker → ℝ
  isNonGeneric : Shrinker → Prop
  entropy : AncientFlow → ℝ
  densityAt : AncientFlow → E3 × ℝ → ℝ
  isOneSidedOf : AncientFlow → Shrinker → Prop
  eta0 : ℕ → ℝ → ℝ
  heta0_pos : ∀ (g : ℕ) (Λ₀ : ℝ), 0 < eta0 g Λ₀
  prop41_density_drop : ∀ (g : ℕ) (Λ₀ : ℝ) (S_star : Shrinker) (Btilde : AncientFlow)
    (Xtilde : E3 × ℝ),
    isNonGeneric S_star →
    genus S_star ≤ max 1 g →
    F_val S_star ≤ Λ₀ →
    entropy Btilde ≤ F_val S_star →
    isOneSidedOf Btilde S_star →
    Xtilde ≠ (0, 0) →
    densityAt Btilde Xtilde ≤ F_val S_star - eta0 g Λ₀

/-- **Hershkovits–White Localized Avoidance Principle (`[HW20, Theorem A2]`):**
On a Riemannian manifold, if two closed weak set flows `K₁, K₂` are disjoint on a precompact
domain `V̄` at initial time `T₀` and disjoint on the boundary `∂V × [T₀, t_*]`, then they
remain disjoint on `V̄ × [T₀, t_*]`.
Source: O. Hershkovits and B. White, *Nonfattening of mean curvature flow at singularities
of mean convex type*, Comm. Pure Appl. Math. **73** (2020), no. 3, 558–580, Theorem A2. -/
structure HW20LocalizedAvoidanceInput (N : Type*) [MetricSpace N] where
  IsWeakSetFlow : Set (N × ℝ) → Prop
  hw20_thmA2 : ∀ (K₁ K₂ : Set (N × ℝ)) (V : Set N) (T₀ tStar : ℝ),
    IsWeakSetFlow K₁ → IsWeakSetFlow K₂ → IsOpen V → T₀ ≤ tStar →
    (∀ x ∈ closure V, ¬ ((x, T₀) ∈ K₁ ∧ (x, T₀) ∈ K₂)) →
    (∀ t ∈ Set.Icc T₀ tStar, ∀ x ∈ frontier V, ¬ ((x, t) ∈ K₁ ∧ (x, t) ∈ K₂)) →
    ∀ t ∈ Set.Icc T₀ tStar, ∀ x ∈ closure V, ¬ ((x, t) ∈ K₁ ∧ (x, t) ∈ K₂)

end CurvedMCFGeneric

end
