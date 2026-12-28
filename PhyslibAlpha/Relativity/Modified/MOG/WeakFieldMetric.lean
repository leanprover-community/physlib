/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.Modified.MOG.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The weak-field static spherical MOG metric

The weak-field spherical MOG metric function, its asymptotics, regularity and coordinate metric.

## i. Overview

The weak-field metric is the static spherical metric with `f(r) = 1 + 2 Φ(r)` for the MOG
potential `Φ`. It reduces to the weak-field Schwarzschild profile at `α = 0` or `μ = 0`, tends
to `1` at spatial infinity for nonnegative `μ`, and is packaged as a coordinate metric on its
regular chart.

## ii. Key results

- `MOGTheory.weakFieldMetricFn`, `MOGTheory.weakFieldMetric` : the metric function and its
  static spherical packaging.
- `MOGTheory.weakFieldMetricFn_tendsto_one`, `MOGTheory.weakFieldMetricFn_eventually_pos` :
  asymptotic flatness and eventual positivity.
- `MOGTheory.weakFieldCoordinateMetric` : the metric as a coordinate metric.

## iii. Table of contents

- A. The weak-field static spherical metric

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open Dimension SpaceTime Metrics.Spherical
open scoped SpaceTime


/-!

## A. The weak-field static spherical metric

The weak-field metric of a static source of mass `M` in MOG follows from the Newtonian gauge
potential `g_{tt} = -(1 + 2 Φ(r))`, with `g_{rr} = (1 + 2 Φ(r))⁻¹` and the standard sphere
`r² dΩ²`. Because the MOG potential shifts the short-distance Newtonian `-GM/r` by the Yukawa
correction, the resulting `StaticSphericalMetric` reduces to the weak-field Schwarzschild
profile at `α = 0` or `μ = 0` and is asymptotically flat for nonnegative inverse range `μ`.

-/

/-- The weak-field static spherical metric function `1 + 2 Φ(r)` induced by the MOG potential. -/
noncomputable def MOGTheory.weakFieldMetricFn (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) : ℝ → ℝ :=
  fun r => 1 + 2 * T.potential G M r

/-- The weak-field MOG metric function is `1 + 2 Φ` in terms of the MOG potential. -/
lemma MOGTheory.weakFieldMetricFn_eq_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) : T.weakFieldMetricFn G M r = 1 + 2 * T.potential G M r := rfl

/-- The weak-field static spherical metric of MOG as a `StaticSphericalMetric`. -/
noncomputable def MOGTheory.weakFieldMetric (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) : Metrics.Spherical.StaticSphericalMetric :=
  ⟨T.weakFieldMetricFn G M⟩

/-- The radial metric function of the weak-field MOG metric is `1 + 2 Φ`. -/
@[simp]
lemma MOGTheory.weakFieldMetric_metricFn (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) : (T.weakFieldMetric G M).metricFn = T.weakFieldMetricFn G M := rfl

/-- The weak-field metric function is `1 - 2 (G M / r) (1 + α (1 - e^{-μr}))` in terms of the
enhancement factor. -/
lemma MOGTheory.weakFieldMetricFn_eq (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) :
    T.weakFieldMetricFn G M r =
      1 - 2 * ((G.val * M) / r) * T.yukawaEnhancementFactor r := by
  simp only [MOGTheory.weakFieldMetricFn_eq_potential, MOGTheory.potential]
  ring

/-- At `α = 0`, the weak-field MOG metric function reduces to the weak-field Schwarzschild
profile `1 - 2 G M / r`. -/
lemma MOGTheory.weakFieldMetricFn_alpha_zero (G : GravitationalConstant)
    (μ : WithDim L𝓭⁻¹ ℝ) (M r : ℝ) :
    (⟨⟨0⟩, μ⟩ : MOGTheory).weakFieldMetricFn G M r = 1 - 2 * (G.val * M) / r := by
  simp only [MOGTheory.weakFieldMetricFn_eq_potential, MOGTheory.potential,
    MOGTheory.yukawaEnhancementFactor, zero_mul]
  ring

/-- At `μ = 0`, the weak-field MOG metric function reduces to the weak-field Schwarzschild
profile `1 - 2 G M / r`. -/
lemma MOGTheory.weakFieldMetricFn_mu_zero (G : GravitationalConstant)
    (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) (M r : ℝ) :
    (⟨α, ⟨0⟩⟩ : MOGTheory).weakFieldMetricFn G M r = 1 - 2 * (G.val * M) / r := by
  simp only [MOGTheory.weakFieldMetricFn_eq_potential, MOGTheory.potential,
    MOGTheory.yukawaEnhancementFactor, zero_mul, neg_zero, Real.exp_zero]
  ring

/-- For nonnegative inverse range `μ`, the weak-field MOG metric function tends to `1` at spatial
infinity, so the metric is asymptotically flat. -/
lemma MOGTheory.weakFieldMetricFn_tendsto_one (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (hμ : 0 ≤ T.μ.val) :
    Filter.Tendsto (fun r : ℝ => T.weakFieldMetricFn G M r) Filter.atTop (nhds 1) := by
  have hpot := T.potential_tendsto_atTop G M hμ
  have h2 : Filter.Tendsto (fun r : ℝ => 2 * T.potential G M r)
      Filter.atTop (nhds (2 * 0)) := tendsto_const_nhds.mul hpot
  have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have h := hconst.add h2
  simpa only [MOGTheory.weakFieldMetricFn_eq_potential, mul_zero, add_zero] using h

/-- For nonnegative inverse range `μ`, the weak-field MOG metric function is eventually positive,
so the weak-field chart is regular at sufficiently large radius away from the polar axis. -/
lemma MOGTheory.weakFieldMetricFn_eventually_pos (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (hμ : 0 ≤ T.μ.val) :
    ∀ᶠ r in Filter.atTop, 0 < T.weakFieldMetricFn G M r := by
  have hlim := T.weakFieldMetricFn_tendsto_one G M hμ
  have hgt : ∀ᶠ r in Filter.atTop, (1 / 2 : ℝ) < T.weakFieldMetricFn G M r :=
    hlim.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (1 / 2)))
  filter_upwards [hgt] with r hr
  linarith

/-- The weak-field MOG metric packaged as a coordinate metric on its regular chart. -/
noncomputable def MOGTheory.weakFieldCoordinateMetric (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) :
    GeneralRelativity.CoordinateMetric 3 :=
  Metrics.Spherical.toCoordinateMetric (T.weakFieldMetric G M)

end MOG

end GeneralRelativity.Modified
