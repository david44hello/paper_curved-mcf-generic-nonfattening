module

public import CurvedMCFGeneric.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Curved Geodesic-Sphere Barriers & Canonical `C^2` Cutoff (Companion `[CompI]` Pillars)

Minimal self-contained reuse of the two unconditional companion (`CurvedMCFMult1`,
Apache-2.0, Dave Goel 2026) pillars directly invoked in this formalization:
1. `canonicalCutoff : RadialCutoffData` — concrete quintic Hermite `C^2` cutoff profile
   with `φ ≡ 1` on `(-∞, 1/2]`, `φ ≡ 0` on `[3/4, ∞)`, `|φ'| ≤ 10`, `|φ''| ≤ 200`.
2. `lem28_empty_ball` (Lemma 2.8(1) = `[CompI]` Lemma 7.1(1)) — empty-ball barrier.
3. `lem28_finite_propagation` & `lem28_compact_slab` (Lemma 2.8(2) = `[CompI]` Lemma 7.1(2)).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFGeneric

open Real Set

/-! ## 1. Concrete `C^2` Radial Cutoff (`canonicalCutoff`) -/

/-- Quintic Hermite transition polynomial `1 - 10 u^3 + 15 u^4 - 6 u^5` on `[0, 1]`. -/
def hermitePoly (u : ℝ) : ℝ := 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5
/-- First derivative of `hermitePoly`. -/
def hermitePoly' (u : ℝ) : ℝ := -30 * u ^ 2 * (1 - u) ^ 2
/-- Second derivative of `hermitePoly`. -/
def hermitePoly'' (u : ℝ) : ℝ := -60 * u * (1 - u) * (1 - 2 * u)

/-- Explicit `C^2` cutoff profile equal to `1` on `(-∞, 1/2]` and `0` on `[3/4, ∞)`. -/
def canonPhi (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 1
  else if 3 / 4 ≤ s then 0
  else hermitePoly (4 * (s - 1 / 2))

/-- First derivative of `canonPhi`. -/
def canonPhi' (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0
  else if 3 / 4 ≤ s then 0
  else 4 * hermitePoly' (4 * (s - 1 / 2))

/-- Second derivative of `canonPhi`. -/
def canonPhi'' (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0
  else if 3 / 4 ≤ s then 0
  else 16 * hermitePoly'' (4 * (s - 1 / 2))

private lemma hasDerivAt_hermitePoly (u : ℝ) :
    HasDerivAt hermitePoly (hermitePoly' u) u := by
  have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
  have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
  have hp5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by simpa using hasDerivAt_pow 5 u
  have h := (((hasDerivAt_const u (1 : ℝ)).sub (hp3.const_mul 10)).add
      (hp4.const_mul 15)).sub (hp5.const_mul 6)
  have hval : ((0 - 10 * (3 * u ^ 2)) + 15 * (4 * u ^ 3) - 6 * (5 * u ^ 4)) = hermitePoly' u := by
    unfold hermitePoly'; ring
  rwa [hval] at h

private lemma hasDerivAt_hermitePoly' (u : ℝ) :
    HasDerivAt hermitePoly' (hermitePoly'' u) u := by
  have ha : HasDerivAt (fun x : ℝ => -30 * x ^ 2) (-30 * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (-30 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - u) ^ (2 - 1) * (0 - 1)) u :=
    hlin.pow 2
  have h := ha.mul hb
  have hval : (-30 * (2 * u)) * (1 - u) ^ 2 + (-30 * u ^ 2) * (2 * (1 - u) ^ (2 - 1) * (0 - 1)) =
      hermitePoly'' u := by
    unfold hermitePoly''; ring
  rwa [hval] at h

private lemma hermitePoly_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ hermitePoly u ∧ hermitePoly u ≤ 1 := by
  unfold hermitePoly
  have h0 : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith [sq_nonneg u])
  have h1 : 0 ≤ u ^ 3 * (10 - 15 * u + 6 * u ^ 2) :=
    mul_nonneg (pow_nonneg hu0 3) (by nlinarith [sq_nonneg (u - 5 / 4)])
  constructor <;> linarith [show 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 =
      (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) by ring,
    show 1 - (1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5) =
      u ^ 3 * (10 - 15 * u + 6 * u ^ 2) by ring]

private lemma hermitePoly'_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |hermitePoly' u| ≤ 5 / 2 := by
  unfold hermitePoly'
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (u * (1 - u))])]
  have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hprod0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma hermitePoly''_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |hermitePoly'' u| ≤ 12 := by
  unfold hermitePoly''
  set t := |1 - 2 * u|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 := by dsimp [t]; rw [abs_le]; constructor <;> linarith
  have hu_eq : 4 * (u * (1 - u)) = 1 - t ^ 2 := by
    dsimp [t]; rw [sq_abs]; ring
  have hcub : t * (1 - t ^ 2) ≤ 1 / 2 := by
    have h1 : 0 ≤ (t - 1 / 2) ^ 2 * (t + 1) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ (1 - t) / 4 := by linarith
    have hid : 1 / 2 - t * (1 - t ^ 2) = (t - 1 / 2) ^ 2 * (t + 1) + (1 - t) / 4 := by ring
    linarith
  have h1 : |-60 * u * (1 - u) * (1 - 2 * u)| = 15 * (t * (1 - t ^ 2)) := by
    have hrew : -60 * u * (1 - u) * (1 - 2 * u) = (-15) * (4 * (u * (1 - u))) * (1 - 2 * u) := by
      ring
    rw [hrew, hu_eq, abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-15 : ℝ) ≤ 0),
      abs_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2)]
    dsimp [t]; ring
  rw [h1]; linarith

private lemma hasDerivAt_lin4 (s : ℝ) :
    HasDerivAt (fun x : ℝ => 4 * (x - 1 / 2)) 4 s := by
  have h : HasDerivAt (fun x : ℝ => 4 * (x - 1 / 2)) (4 * (1 - 0)) s :=
    ((hasDerivAt_id s).sub (hasDerivAt_const s (1 / 2 : ℝ))).const_mul 4
  simpa using h

lemma canonPhi_of_le {s : ℝ} (h : s ≤ 1 / 2) : canonPhi s = 1 := by
  unfold canonPhi; split_ifs <;> linarith

lemma canonPhi_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : canonPhi s = 0 := by
  unfold canonPhi; split_ifs <;> linarith

lemma canonPhi_of_mid {s : ℝ} (h1 : ¬ s ≤ 1 / 2) (h2 : ¬ 3 / 4 ≤ s) :
    canonPhi s = hermitePoly (4 * (s - 1 / 2)) := by
  unfold canonPhi; split_ifs <;> first | rfl | contradiction

lemma canonPhi'_of_le {s : ℝ} (h : s ≤ 1 / 2) : canonPhi' s = 0 := by
  unfold canonPhi'; split_ifs <;> linarith

lemma canonPhi'_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : canonPhi' s = 0 := by
  unfold canonPhi'; split_ifs <;> linarith

lemma canonPhi'_of_mid {s : ℝ} (h1 : ¬ s ≤ 1 / 2) (h2 : ¬ 3 / 4 ≤ s) :
    canonPhi' s = 4 * hermitePoly' (4 * (s - 1 / 2)) := by
  unfold canonPhi'; split_ifs <;> first | rfl | contradiction

lemma canonPhi''_of_le {s : ℝ} (h : s ≤ 1 / 2) : canonPhi'' s = 0 := by
  unfold canonPhi''; split_ifs <;> linarith

lemma canonPhi''_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : canonPhi'' s = 0 := by
  unfold canonPhi''; split_ifs <;> linarith

lemma canonPhi''_of_mid {s : ℝ} (h1 : ¬ s ≤ 1 / 2) (h2 : ¬ 3 / 4 ≤ s) :
    canonPhi'' s = 16 * hermitePoly'' (4 * (s - 1 / 2)) := by
  unfold canonPhi''; split_ifs <;> first | rfl | contradiction

lemma hasDerivAt_canonPhi (s : ℝ) : HasDerivAt canonPhi (canonPhi' s) s := by
  by_cases h1 : s < 1 / 2
  · have hev : canonPhi =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds h1] with x hx
      exact canonPhi_of_le (le_of_lt hx)
    rw [canonPhi'_of_le (le_of_lt h1)]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 3 / 4 < s
    · have hev : canonPhi =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h2] with x hx
        exact canonPhi_of_ge (le_of_lt hx)
      rw [canonPhi'_of_ge (le_of_lt h2)]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h3 : s = 1 / 2
      · subst h3
        rw [canonPhi'_of_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
        have hcomp : HasDerivAt (fun x : ℝ => hermitePoly (4 * (x - 1 / 2))) 0 (1 / 2) := by
          have h0 := HasDerivAt.comp (1 / 2 : ℝ) (hasDerivAt_hermitePoly (4 * (1 / 2 - 1 / 2)))
            (hasDerivAt_lin4 (1 / 2))
          have hdz : hermitePoly' (4 * ((1 : ℝ) / 2 - 1 / 2)) * 4 = 0 := by
            unfold hermitePoly'; norm_num
          rwa [hdz] at h0
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        rw [Metric.tendsto_nhds] at hslope ⊢
        intro ε hε
        filter_upwards [hslope ε hε,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
          with t ht htb
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
        by_cases ht0 : t ≤ 0
        · rw [canonPhi_of_le (by linarith), canonPhi_of_le le_rfl, sub_self, smul_zero, dist_self]
          exact hε
        · push Not at ht0
          have hx1 : ¬ (1 / 2 + t ≤ 1 / 2) := by linarith
          have hx2 : ¬ (3 / 4 ≤ 1 / 2 + t) := by
            have : t < 1 / 4 := (abs_lt.mp htb).2; linarith
          have hc1 : canonPhi (1 / 2 + t) = hermitePoly (4 * ((1 / 2 + t) - 1 / 2)) :=
            canonPhi_of_mid hx1 hx2
          have hc2 : canonPhi (1 / 2) = hermitePoly (4 * ((1 / 2 : ℝ) - 1 / 2)) := by
            rw [canonPhi_of_le le_rfl]; unfold hermitePoly; norm_num
          rw [hc1, hc2]
          exact ht
      · by_cases h4 : s = 3 / 4
        · subst h4
          rw [canonPhi'_of_ge le_rfl, hasDerivAt_iff_tendsto_slope_zero]
          have hcomp : HasDerivAt (fun x : ℝ => hermitePoly (4 * (x - 1 / 2))) 0 (3 / 4) := by
            have h0 := HasDerivAt.comp (3 / 4 : ℝ) (hasDerivAt_hermitePoly (4 * (3 / 4 - 1 / 2)))
              (hasDerivAt_lin4 (3 / 4))
            have hdz : hermitePoly' (4 * ((3 : ℝ) / 4 - 1 / 2)) * 4 = 0 := by
              unfold hermitePoly'; norm_num
            rwa [hdz] at h0
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
          rw [Metric.tendsto_nhds] at hslope ⊢
          intro ε hε
          filter_upwards [hslope ε hε,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
            with t ht htb
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
          by_cases ht0 : 0 ≤ t
          · rw [canonPhi_of_ge (by linarith), canonPhi_of_ge le_rfl, sub_self, smul_zero, dist_self]
            exact hε
          · push Not at ht0
            have hx1 : ¬ (3 / 4 + t ≤ 1 / 2) := by
              have : -(1 / 4 : ℝ) < t := (abs_lt.mp htb).1; linarith
            have hx2 : ¬ (3 / 4 ≤ 3 / 4 + t) := by linarith
            have hc1 : canonPhi (3 / 4 + t) = hermitePoly (4 * ((3 / 4 + t) - 1 / 2)) :=
              canonPhi_of_mid hx1 hx2
            have hc2 : canonPhi (3 / 4) = hermitePoly (4 * ((3 / 4 : ℝ) - 1 / 2)) := by
              rw [canonPhi_of_ge le_rfl]; unfold hermitePoly; norm_num
            rw [hc1, hc2]
            exact ht
        · have hs1 : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp h2) h4
          have hev : canonPhi =ᶠ[nhds s] fun x => hermitePoly (4 * (x - 1 / 2)) := by
            filter_upwards [Ioo_mem_nhds hs1 hs2] with x hx
            exact canonPhi_of_mid (not_le.mpr hx.1) (not_le.mpr hx.2)
          have hcomp := HasDerivAt.comp s (hasDerivAt_hermitePoly (4 * (s - 1 / 2)))
            (hasDerivAt_lin4 s)
          have hval : canonPhi' s = hermitePoly' (4 * (s - 1 / 2)) * 4 := by
            rw [canonPhi'_of_mid (not_le.mpr hs1) (not_le.mpr hs2)]; ring
          rw [hval]
          exact hcomp.congr_of_eventuallyEq hev

lemma hasDerivAt_canonPhi' (s : ℝ) : HasDerivAt canonPhi' (canonPhi'' s) s := by
  by_cases h1 : s < 1 / 2
  · have hev : canonPhi' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h1] with x hx
      exact canonPhi'_of_le (le_of_lt hx)
    rw [canonPhi''_of_le (le_of_lt h1)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 3 / 4 < s
    · have hev : canonPhi' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h2] with x hx
        exact canonPhi'_of_ge (le_of_lt hx)
      rw [canonPhi''_of_ge (le_of_lt h2)]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h3 : s = 1 / 2
      · subst h3
        rw [canonPhi''_of_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
        have hcomp : HasDerivAt (fun x : ℝ => 4 * hermitePoly' (4 * (x - 1 / 2))) 0 (1 / 2) := by
          have h0 := (HasDerivAt.comp (1 / 2 : ℝ) (hasDerivAt_hermitePoly' (4 * (1 / 2 - 1 / 2)))
            (hasDerivAt_lin4 (1 / 2))).const_mul 4
          have hdz : 4 * (hermitePoly'' (4 * ((1 : ℝ) / 2 - 1 / 2)) * 4) = 0 := by
            unfold hermitePoly''; norm_num
          rwa [hdz] at h0
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        rw [Metric.tendsto_nhds] at hslope ⊢
        intro ε hε
        filter_upwards [hslope ε hε,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
          with t ht htb
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
        by_cases ht0 : t ≤ 0
        · rw [canonPhi'_of_le (by linarith), canonPhi'_of_le le_rfl, sub_self, smul_zero, dist_self]
          exact hε
        · push Not at ht0
          have hx1 : ¬ (1 / 2 + t ≤ 1 / 2) := by linarith
          have hx2 : ¬ (3 / 4 ≤ 1 / 2 + t) := by
            have : t < 1 / 4 := (abs_lt.mp htb).2; linarith
          have hc1 : canonPhi' (1 / 2 + t) = 4 * hermitePoly' (4 * ((1 / 2 + t) - 1 / 2)) :=
            canonPhi'_of_mid hx1 hx2
          have hc2 : canonPhi' (1 / 2) = 4 * hermitePoly' (4 * ((1 / 2 : ℝ) - 1 / 2)) := by
            rw [canonPhi'_of_le le_rfl]; unfold hermitePoly'; norm_num
          rw [hc1, hc2]
          exact ht
      · by_cases h4 : s = 3 / 4
        · subst h4
          rw [canonPhi''_of_ge le_rfl, hasDerivAt_iff_tendsto_slope_zero]
          have hcomp : HasDerivAt (fun x : ℝ => 4 * hermitePoly' (4 * (x - 1 / 2))) 0 (3 / 4) := by
            have h0 := (HasDerivAt.comp (3 / 4 : ℝ) (hasDerivAt_hermitePoly' (4 * (3 / 4 - 1 / 2)))
              (hasDerivAt_lin4 (3 / 4))).const_mul 4
            have hdz : 4 * (hermitePoly'' (4 * ((3 : ℝ) / 4 - 1 / 2)) * 4) = 0 := by
              unfold hermitePoly''; norm_num
            rwa [hdz] at h0
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
          rw [Metric.tendsto_nhds] at hslope ⊢
          intro ε hε
          filter_upwards [hslope ε hε,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
            with t ht htb
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
          by_cases ht0 : 0 ≤ t
          · rw [canonPhi'_of_ge (by linarith), canonPhi'_of_ge le_rfl, sub_self, smul_zero, dist_self]
            exact hε
          · push Not at ht0
            have hx1 : ¬ (3 / 4 + t ≤ 1 / 2) := by
              have : -(1 / 4 : ℝ) < t := (abs_lt.mp htb).1; linarith
            have hx2 : ¬ (3 / 4 ≤ 3 / 4 + t) := by linarith
            have hc1 : canonPhi' (3 / 4 + t) = 4 * hermitePoly' (4 * ((3 / 4 + t) - 1 / 2)) :=
              canonPhi'_of_mid hx1 hx2
            have hc2 : canonPhi' (3 / 4) = 4 * hermitePoly' (4 * ((3 / 4 : ℝ) - 1 / 2)) := by
              rw [canonPhi'_of_ge le_rfl]; unfold hermitePoly'; norm_num
            rw [hc1, hc2]
            exact ht
        · have hs1 : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp h2) h4
          have hev : canonPhi' =ᶠ[nhds s] fun x => 4 * hermitePoly' (4 * (x - 1 / 2)) := by
            filter_upwards [Ioo_mem_nhds hs1 hs2] with x hx
            exact canonPhi'_of_mid (not_le.mpr hx.1) (not_le.mpr hx.2)
          have hcomp := (HasDerivAt.comp s (hasDerivAt_hermitePoly' (4 * (s - 1 / 2)))
            (hasDerivAt_lin4 s)).const_mul 4
          have hval : canonPhi'' s = 4 * (hermitePoly'' (4 * (s - 1 / 2)) * 4) := by
            rw [canonPhi''_of_mid (not_le.mpr hs1) (not_le.mpr hs2)]; ring
          rw [hval]
          exact hcomp.congr_of_eventuallyEq hev

/-- Explicit `C^2` radial cutoff witness (`canonicalCutoff : RadialCutoffData`). -/
def canonicalCutoff : RadialCutoffData where
  φ := canonPhi
  φ' := canonPhi'
  φ'' := canonPhi''
  hasDeriv₁ := hasDerivAt_canonPhi
  hasDeriv₂ := hasDerivAt_canonPhi'
  eq_one := fun _ hs => canonPhi_of_le hs
  eq_zero := fun _ hs => canonPhi_of_ge hs
  nonneg := fun s => by
    unfold canonPhi
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact (hermitePoly_bounds (by linarith) (by linarith)).1
  le_one := fun s => by
    unfold canonPhi
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact (hermitePoly_bounds (by linarith) (by linarith)).2
  antitone := by
    intro a b hab
    have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt canonPhi (canonPhi' s) s :=
      fun s _ => hasDerivAt_canonPhi s
    have hcont : ContinuousOn canonPhi' (Set.uIcc a b) :=
      fun s _ => (hasDerivAt_canonPhi' s).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hnonpos : ∫ s in a..b, canonPhi' s ≤ 0 := by
      have h0 : ∫ s in a..b, (0 : ℝ) = 0 := by simp
      rw [← h0]
      apply intervalIntegral.integral_mono_on hab hcont.intervalIntegrable intervalIntegrable_const
      intro s _
      unfold canonPhi'
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · unfold hermitePoly'
        nlinarith [sq_nonneg (4 * (s - 1 / 2) * (1 - 4 * (s - 1 / 2)))]
    linarith
  deriv₁_bound := fun s => by
    unfold canonPhi'
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hermitePoly'_abs_le (u := 4 * (s - 1 / 2)) (by linarith) (by linarith)]
  deriv₂_bound := fun s => by
    unfold canonPhi''
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith [hermitePoly''_abs_le (u := 4 * (s - 1 / 2)) (by linarith) (by linarith)]

/-! ## 2. Lemma 2.8 (`lem:barriers`) — Empty-Ball Barrier, Finite Propagation & Compact Slabs -/

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}

private lemma exists_first_contact_empty_ball (W : WeakSetFlowData G)
    (p : N) {t₁ t₂ R₀ : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ W.I)
    (hR₀_pos : 0 < R₀)
    (hEmpty : Disjoint (W.slice t₁) (Metric.closedBall p R₀))
    {t_hit : ℝ} (ht_hit : t_hit ∈ Set.Icc t₁ t₂) (_h41 : 4.1 * (t_hit - t₁) < R₀ ^ 2)
    (hNonempty : (W.slice t_hit ∩ Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * (t_hit - t₁)))).Nonempty) :
    ∃ t_star ∈ Set.Ioc t₁ t_hit, ∃ q : N,
      (q, t_star) ∈ W.M ∧
      dist p q ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)) ∧
      ∀ s ∈ Set.Ico t₁ t_star, ∀ x : N,
        dist p x ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁)) → (x, s) ∉ W.M := by
  let S : Set ℝ := {s ∈ Set.Icc t₁ t_hit |
    ∃ x : N, (x, s) ∈ W.M ∧ dist p x ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁))}
  have ht_hit_S : t_hit ∈ S := by
    rcases hNonempty with ⟨x, hxM, hxB⟩
    refine ⟨⟨ht_hit.1, le_rfl⟩, x, hxM, ?_⟩
    rw [Metric.mem_ball, dist_comm] at hxB
    exact le_of_lt hxB
  have hS_ne : S.Nonempty := ⟨t_hit, ht_hit_S⟩
  have hS_bdd : BddBelow S := ⟨t₁, fun s hs => hs.1.1⟩
  set t_star := sInf S
  have ht_star_ge : t₁ ≤ t_star := le_csInf hS_ne (fun s hs => hs.1.1)
  have ht_star_le : t_star ≤ t_hit := csInf_le hS_bdd ht_hit_S
  have ht_star_I : t_star ∈ W.I := hI ⟨ht_star_ge, le_trans ht_star_le ht_hit.2⟩
  have hseq : ∀ n : ℕ, ∃ s ∈ S, s < t_star + 1 / ((n : ℝ) + 1) := by
    intro n
    exact exists_lt_of_csInf_lt hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose s_seq hs_mem hs_lt using hseq
  choose x_seq hxM hxdist using (fun n => (hs_mem n).2)
  have hx_ball : ∀ n : ℕ, x_seq n ∈ Metric.closedBall p R₀ := by
    intro n
    rw [Metric.mem_closedBall, dist_comm]
    have hle : R₀ ^ 2 - 4.1 * (s_seq n - t₁) ≤ R₀ ^ 2 := by linarith [(hs_mem n).1.1]
    calc dist p (x_seq n)
        ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s_seq n - t₁)) := hxdist n
      _ ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt hle
      _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
  rcases (isCompact_closedBall p R₀).tendsto_subseq hx_ball with ⟨q, _, φ, hφ_mono, hφ_tendsto⟩
  have hs_tendsto : Filter.Tendsto (fun n => s_seq (φ n)) Filter.atTop (nhds t_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun n hn => ?_⟩
    have hge : t_star ≤ s_seq (φ n) := csInf_le hS_bdd (hs_mem (φ n))
    have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hφ_mono.id_le n)) 1)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hs_lt (φ n)]
  have hqM : (q, t_star) ∈ W.M := by
    apply W.hM_closed q t_star ht_star_I
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_tendsto hs_tendsto
    obtain ⟨N₁, hN₁⟩ := hφ_tendsto ε hε
    obtain ⟨N₂, hN₂⟩ := hs_tendsto ε hε
    refine ⟨(x_seq (φ (max N₁ N₂)), s_seq (φ (max N₁ N₂))), hxM _,
      hN₁ _ (le_max_left _ _), ?_⟩
    simpa [Real.dist_eq] using hN₂ _ (le_max_right _ _)
  have hqdist : dist p q ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)) := by
    have hl : Filter.Tendsto (fun n => dist p (x_seq (φ n))) Filter.atTop (nhds (dist p q)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hφ_tendsto
    have hr : Filter.Tendsto (fun n => Real.sqrt (R₀ ^ 2 - 4.1 * (s_seq (φ n) - t₁)))
        Filter.atTop (nhds (Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)))) := by
      have hc : Continuous (fun s : ℝ => Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁))) := by fun_prop
      exact hc.continuousAt.tendsto.comp hs_tendsto
    exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall (fun n => hxdist (φ n)))
  have ht_star_gt : t₁ < t_star := by
    rcases eq_or_lt_of_le ht_star_ge with heq | hlt
    · exfalso
      rw [← heq] at hqM hqdist
      have hsq : Real.sqrt (R₀ ^ 2 - 4.1 * (t₁ - t₁)) = R₀ := by
        simp [Real.sqrt_sq (le_of_lt hR₀_pos)]
      rw [hsq] at hqdist
      exact Set.disjoint_left.mp hEmpty hqM (by rw [Metric.mem_closedBall, dist_comm]; exact hqdist)
    · exact hlt
  refine ⟨t_star, ⟨ht_star_gt, ht_star_le⟩, q, hqM, hqdist, ?_⟩
  intro s hs x hx hxM'
  have hsS : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht_star_le⟩, x, hxM', hx⟩
  linarith [hs.2, csInf_le hS_bdd hsS]

/-- **Lemma 2.8(1) (`lem:barriers`):** Curved empty-ball barrier for any weak set flow. -/
theorem lem28_empty_ball (W : WeakSetFlowData G)
    (p : N) {t₁ t₂ R₀ : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ W.I)
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ G.r₀)
    (hEmpty : Disjoint (W.slice t₁) (Metric.closedBall p R₀)) :
    ∀ t ∈ Set.Icc t₁ t₂, 4.1 * (t - t₁) < R₀ ^ 2 →
      Disjoint (W.slice t) (Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * (t - t₁)))) := by
  intro t ht h41
  by_contra hnot
  rw [Set.not_disjoint_iff_nonempty_inter] at hnot
  obtain ⟨t_star, ⟨ht_gt, ht_le⟩, q, hqM, hqdist, hprev⟩ :=
    exists_first_contact_empty_ball W p hI hR₀_pos hEmpty ht h41 hnot
  have hR_star_sq_pos : 0 < R₀ ^ 2 - 4.1 * (t_star - t₁) := by linarith
  set R_star := Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁))
  have hR_star_pos : 0 < R_star := Real.sqrt_pos.mpr hR_star_sq_pos
  have hR_star_sq : R_star ^ 2 = R₀ ^ 2 - 4.1 * (t_star - t₁) :=
    Real.sq_sqrt (le_of_lt hR_star_sq_pos)
  have hR_star_lt_R₀ : R_star < R₀ := by
    have hsq : R_star ^ 2 < R₀ ^ 2 := by linarith
    nlinarith
  have hcenter : ∃ pCenter : N, 0 < dist pCenter q ∧
      (dist p pCenter = 0 ∧ dist pCenter q ≤ R_star ∨
       dist p pCenter = R_star / 5 ∧ dist pCenter q = R_star / 5) := by
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨p', _, _, hp', _⟩ :=
        W.exists_two_points_at_dist q (R_star / 5) (by linarith) (by linarith)
      exact ⟨p', by rw [dist_comm, hp']; linarith, Or.inr ⟨hp', by rw [dist_comm, hp']⟩⟩
    · exact ⟨p, dist_pos.mpr (Ne.symm hqp), Or.inl ⟨dist_self p, hqdist⟩⟩
  obtain ⟨pCenter, hrq_pos, hcases⟩ := hcenter
  set r_q := dist pCenter q
  have hrq_lt_R₀ : r_q < R₀ := by
    rcases hcases with ⟨_, hle⟩ | ⟨_, h2⟩
    · exact lt_of_le_of_lt hle hR_star_lt_R₀
    · linarith
  obtain ⟨δ₀, hδ₀_pos, hAvoid_fn⟩ := W.sphere_sweep_avoidance pCenter r_q R₀ hrq_pos hrq_lt_R₀ hR₀_le
  set δ := min δ₀ (min ((t_star - t₁) / 2)
    (min (r_q ^ 2 / 10) (min ((R_star / 20) ^ 2) ((R₀ ^ 2 - R_star ^ 2) / 100))))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₀_pos (lt_min (by linarith)
      (lt_min (by positivity) (lt_min (by positivity) (by linarith))))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_t : δ ≤ (t_star - t₁) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_rq : δ ≤ r_q ^ 2 / 10 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_R : δ ≤ (R_star / 20) ^ 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_gap : δ ≤ (R₀ ^ 2 - R_star ^ 2) / 100 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  set s₀ := t_star - δ
  set ρ_min := Real.sqrt (r_q ^ 2 + 3.90 * δ)
  set ρ_max := Real.sqrt (r_q ^ 2 + 4.08 * δ)
  have hρ_min_sq : ρ_min ^ 2 = r_q ^ 2 + 3.90 * δ := Real.sq_sqrt (by positivity)
  have hρ_max_sq : ρ_max ^ 2 = r_q ^ 2 + 4.08 * δ := Real.sq_sqrt (by positivity)
  have hρ_lt : ρ_min < ρ_max := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hρ_max_bound : ρ_max + dist p pCenter ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by
    rcases hcases with ⟨h0, hle⟩ | ⟨h1, h2⟩
    · rw [h0, add_zero]
      apply Real.sqrt_le_sqrt
      have hrq2 : r_q ^ 2 ≤ R_star ^ 2 := by nlinarith
      dsimp [s₀]; linarith
    · rw [h1]
      have hsq : ρ_max ^ 2 ≤ (R_star / 2) ^ 2 := by
        rw [hρ_max_sq, h2]; nlinarith [sq_nonneg R_star]
      have hρ_le_half : ρ_max ≤ R_star / 2 := le_of_sq_le_sq hsq (by linarith)
      have hR_le : R_star ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by
        apply Real.sqrt_le_sqrt; dsimp [s₀]; linarith
      linarith
  have hR_s0_le_R₀ : Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) ≤ R₀ := by
    have : R₀ ^ 2 - 4.1 * (s₀ - t₁) ≤ R₀ ^ 2 := by dsimp [s₀]; linarith
    calc Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁))
        ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt this
      _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
  have hρ_max_le_R₀ : ρ_max ≤ R₀ := by linarith [dist_nonneg (x := p) (y := pCenter)]
  have hρ_min_ge_rq : r_q ≤ ρ_min := by
    have hsq : r_q ^ 2 ≤ ρ_min ^ 2 := by rw [hρ_min_sq]; linarith
    have hnn : 0 ≤ ρ_min := Real.sqrt_nonneg _
    nlinarith
  have hAvoid := hAvoid_fn q s₀ δ ρ_min ρ_max
    hρ_min_ge_rq hρ_lt hρ_max_le_R₀ hδ_pos hδ_le_δ₀
    (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (by intro s hs; exact hI ⟨by dsimp [s₀] at hs; linarith [hs.1], by dsimp [s₀] at hs; linarith [hs.2, ht.2]⟩)
    (by
      intro x _ hx_le
      apply hprev s₀ ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩ x
      calc dist p x ≤ dist p pCenter + dist pCenter x := dist_triangle p pCenter x
        _ ≤ dist p pCenter + ρ_max := by linarith
        _ ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by linarith)
    (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (by rw [hρ_max_sq]; linarith)
  have hs0_add : s₀ + δ = t_star := by dsimp [s₀]; ring
  rw [hs0_add] at hAvoid
  exact hAvoid hqM

private lemma finite_prop_step (W : WeakSetFlowData G) {s₀ s₁ : ℝ} {K : Set N}
    (hI : Set.Icc s₀ s₁ ⊆ W.I) (hs_le : s₁ - s₀ ≤ G.r₀ ^ 2 / 6) (hInit : W.slice s₀ ⊆ K) :
    ∀ t ∈ Set.Icc s₀ s₁, ∀ x ∈ W.slice t, ∃ y ∈ K, dist x y ≤ G.r₀ := by
  intro t ht x hx
  by_contra hfar
  push Not at hfar
  have hEmpty : Disjoint (W.slice s₀) (Metric.closedBall x G.r₀) := by
    rw [Set.disjoint_left]
    intro y hyM hyB
    rw [Metric.mem_closedBall, dist_comm] at hyB
    exact absurd hyB (not_le.mpr (hfar y (hInit hyM)))
  have h41 : 4.1 * (t - s₀) < G.r₀ ^ 2 := by
    have : t - s₀ ≤ G.r₀ ^ 2 / 6 := by linarith [ht.2]
    nlinarith [sq_pos_of_pos G.hr₀_pos]
  have hDisj := lem28_empty_ball W x hI G.hr₀_pos le_rfl hEmpty t ht h41
  have hxB : x ∈ Metric.ball x (Real.sqrt (G.r₀ ^ 2 - 4.1 * (t - s₀))) := by
    rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith)
  exact Set.disjoint_left.mp hDisj hx hxB

/-- **Lemma 2.8(2) (`lem:barriers`):** Finite speed of propagation over `[0, T)`. -/
theorem lem28_finite_propagation (W : WeakSetFlowData G) {T : ℝ}
    (hI : W.I = Set.Ico 0 T) (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    ∀ x ∈ W.slice t, ∃ y ∈ W.slice 0,
      dist x y ≤ (1 + (Nat.ceil (6 * t / G.r₀ ^ 2) : ℝ)) * G.r₀ := by
  suffices hInd : ∀ k : ℕ, ∀ s ∈ Set.Ico 0 T, s ≤ (k : ℝ) * (G.r₀ ^ 2 / 6) →
      ∀ x ∈ W.slice s, ∃ y ∈ W.slice 0, dist x y ≤ (1 + (k : ℝ)) * G.r₀ by
    have hceil : 6 * t / G.r₀ ^ 2 ≤ (Nat.ceil (6 * t / G.r₀ ^ 2) : ℝ) := Nat.le_ceil _
    have hr2 : 0 < G.r₀ ^ 2 := sq_pos_of_pos G.hr₀_pos
    have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ G.r₀ ^ 2 / 6 by positivity)
    have hL : (6 * t / G.r₀ ^ 2) * (G.r₀ ^ 2 / 6) = t := by
      field_simp [ne_of_gt hr2, ne_of_gt G.hr₀_pos]
    exact hInd (Nat.ceil (6 * t / G.r₀ ^ 2)) t ht (by linarith)
  intro k
  induction k with
  | zero =>
    intro s hs hs0 x hx
    have hs_eq : s = 0 := le_antisymm (by simpa using hs0) hs.1
    subst hs_eq
    exact ⟨x, hx, by simp [le_of_lt G.hr₀_pos]⟩
  | succ k ih =>
    intro s hs hs_le x hx
    by_cases hprev : s ≤ (k : ℝ) * (G.r₀ ^ 2 / 6)
    · obtain ⟨y, hy, hdist⟩ := ih s hs hprev x hx
      refine ⟨y, hy, ?_⟩
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith [G.hr₀_pos]
    · push Not at hprev
      set s₀ := (k : ℝ) * (G.r₀ ^ 2 / 6)
      have hs₀_mem : s₀ ∈ Set.Ico 0 T := ⟨by dsimp [s₀]; positivity, lt_trans hprev hs.2⟩
      have hsub : Set.Icc s₀ s ⊆ W.I := by
        intro u hu; rw [hI]; exact ⟨le_trans hs₀_mem.1 hu.1, lt_of_le_of_lt hu.2 hs.2⟩
      have hstep_len : s - s₀ ≤ G.r₀ ^ 2 / 6 := by
        have hk1 : ((k + 1 : ℕ) : ℝ) * (G.r₀ ^ 2 / 6) = s₀ + G.r₀ ^ 2 / 6 := by
          dsimp [s₀]; push_cast; ring
        linarith
      obtain ⟨z, hz, hxz⟩ := finite_prop_step W hsub hstep_len (subset_refl _) s
        ⟨le_of_lt hprev, le_rfl⟩ x hx
      obtain ⟨y, hy, hzy⟩ := ih s₀ hs₀_mem le_rfl z hz
      refine ⟨y, hy, ?_⟩
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hk1 : (1 + ((k + 1 : ℕ) : ℝ)) * G.r₀ = G.r₀ + (1 + (k : ℝ)) * G.r₀ := by
        push_cast; ring
      linarith

/-- Corollary of Lemma 2.8(2): compact time-slabs for flows with compact initial slice `M_0`. -/
theorem lem28_compact_slab (W : WeakSetFlowData G) {T T' : ℝ}
    (hI : W.I = Set.Ico 0 T) (_hT'0 : 0 ≤ T') (hT' : T' < T)
    (hM0_compact : IsCompact (W.slice 0)) :
    IsCompact (W.M ∩ (Set.univ ×ˢ Set.Icc 0 T')) := by
  obtain ⟨x₀⟩ := ‹Nonempty N›
  obtain ⟨R_init, hR_init⟩ := hM0_compact.isBounded.subset_closedBall x₀
  set R_slab := R_init + (1 + (Nat.ceil (6 * T' / G.r₀ ^ 2) : ℝ)) * G.r₀
  have hSub : W.M ∩ (Set.univ ×ˢ Set.Icc 0 T') ⊆
      Metric.closedBall x₀ R_slab ×ˢ Set.Icc 0 T' := by
    intro q ⟨hqM, _, hqt⟩
    refine ⟨?_, hqt⟩
    have ht_mem : q.2 ∈ Set.Ico 0 T := ⟨hqt.1, lt_of_le_of_lt hqt.2 hT'⟩
    obtain ⟨y, hy0, hqy⟩ := lem28_finite_propagation W hI q.2 ht_mem q.1 hqM
    have hyB : dist y x₀ ≤ R_init := hR_init hy0
    have hceil_mono : (Nat.ceil (6 * q.2 / G.r₀ ^ 2) : ℝ) ≤
        (Nat.ceil (6 * T' / G.r₀ ^ 2) : ℝ) := by
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [hqt.2]) (sq_nonneg _))
    rw [Metric.mem_closedBall]
    calc dist q.1 x₀ ≤ dist q.1 y + dist y x₀ := dist_triangle q.1 y x₀
      _ ≤ (1 + (Nat.ceil (6 * q.2 / G.r₀ ^ 2) : ℝ)) * G.r₀ + R_init := by linarith
      _ ≤ R_slab := by dsimp [R_slab]; nlinarith [G.hr₀_pos]
  have hClosed : IsClosed (W.M ∩ (Set.univ ×ˢ Set.Icc 0 T')) := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    rw [Metric.mem_closure_iff] at hq
    have hqt : q.2 ∈ Set.Icc 0 T' := by
      have hcl : q.2 ∈ closure (Set.Icc 0 T') := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨r, ⟨_, _, hrt⟩, hqr⟩ := hq ε hε
        exact ⟨r.2, hrt, lt_of_le_of_lt (by rw [Prod.dist_eq] at hqr; exact le_max_right _ _) hqr⟩
      rwa [isClosed_Icc.closure_eq] at hcl
    refine ⟨W.hM_closed q.1 q.2 (by rw [hI]; exact ⟨hqt.1, lt_of_le_of_lt hqt.2 hT'⟩) ?_, trivial, hqt⟩
    intro ε hε
    obtain ⟨r, ⟨hrM, _, _⟩, hqr⟩ := hq ε hε
    rw [Prod.dist_eq] at hqr
    refine ⟨r, hrM, ?_, ?_⟩
    · rw [dist_comm]; exact lt_of_le_of_lt (le_max_left _ _) hqr
    · simpa [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt (le_max_right _ _) hqr
  exact ((isCompact_closedBall x₀ R_slab).prod isCompact_Icc).of_isClosed_subset hClosed hSub

end CurvedMCFGeneric

end
