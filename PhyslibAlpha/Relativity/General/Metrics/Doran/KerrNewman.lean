/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Doran.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kerr–Newman spacetime in Doran coordinates

The rotating charged Kerr–Newman metric in Doran free-fall coordinates, the rotating
analogue of Painlevé–Gullstrand coordinates, packaged as a `CoordinateMetric 3`.

## i. Overview

Doran coordinates replace the Boyer–Lindquist time and azimuth by a free-fall time and
azimuth, so the metric remains regular at the horizons and has a rational inverse even
though it is not a rank-one Kerr–Schild deformation. In coordinates `(t, r, θ, φ)` the
line element is

`ds² = dt² - (Σ/R²) [dr + (R√μ / Σ) (dt - a sin²θ dφ)]² - Σ dθ² - R² sin²θ dφ²`,

where `μ = 2 M r - Q²`, `Σ = r² + a² cos²θ` and `R² = r² + a²`. The `r` coordinate is
the Boyer–Lindquist radial coordinate from `Metrics/BoyerLindquist/Basic.lean`, the
horizon `Δ = R² - μ = 0` is a regular surface, and the inverse components are simple
rational functions with square roots. The axial radius and free-fall velocity are in
`Metrics/Doran/Basic.lean`.

This chart gives a concrete alternative to Kerr–Schild coordinates for the rotating
Kerr–Newman solution, as suggested by the discussion of the rational Boyer–Lindquist
Christoffel symbols in `Metrics/BoyerLindquist/KerrNewman.lean`. The mass `M`, charge
`Q` and spin `a` follow the shared geometric-unit convention of `Metrics/Basic.lean`,
with the speed of light set to one.

## ii. Key results

- `Metrics.Doran.gComp`, `Metrics.Doran.ginvComp` : the covariant and contravariant
  Doran components.
- `Metrics.Doran.gComp_symm`, `Metrics.Doran.sum_gComp_mul_ginvComp` : component
  symmetry and the Kronecker-delta contraction on `Metrics.Doran.regular`.
- `Metrics.Doran.doranMetric` : the Doran Kerr–Newman metric as a `CoordinateMetric 3`,
  with `Metrics.Doran.doranMetric_domain`, `Metrics.Doran.doranMetric_gComp` and
  `Metrics.Doran.doranMetric_ginvComp`.

## iii. Table of contents

- A. Covariant and contravariant components
- B. The coordinate metric

## iv. References

* C. Doran, *New form of the Kerr solution* (2000), Phys. Rev. D 61, 067503, Sec. 2
  (https://arxiv.org/pdf/gr-qc/9910099#page=2). [ref: doran_2000_kerr]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 3,
  Kerr–Schild coordinates (https://arxiv.org/pdf/1410.6626#page=16).
  [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Doran

open SpaceTime
open Metrics.BoyerLindquist

/-!

## A. Covariant and contravariant components

The covariant components follow from the Doran line element. The inverse components
are simple quotients; in particular `g^{tt} = 1` and `g^{tφ} = 0`.

-/

/-- The covariant Doran Kerr–Newman components `g_{μν}`. -/
noncomputable def gComp (M Q a : ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  match μ, ν with
  | Sum.inl _, Sum.inl _ => 1 - kerrNewmanMu M Q x / kerrNewmanSigma a x
  | Sum.inl _, Sum.inr 0 => -beta M Q a x
  | Sum.inr 0, Sum.inl _ => -beta M Q a x
  | Sum.inl _, Sum.inr 2 =>
      kerrNewmanMu M Q x * a * Real.sin (polar x) ^ 2 / kerrNewmanSigma a x
  | Sum.inr 2, Sum.inl _ =>
      kerrNewmanMu M Q x * a * Real.sin (polar x) ^ 2 / kerrNewmanSigma a x
  | Sum.inr 0, Sum.inr 0 => -kerrNewmanSigma a x / axialRadiusSq a x
  | Sum.inr 0, Sum.inr 2 => beta M Q a x * a * Real.sin (polar x) ^ 2
  | Sum.inr 2, Sum.inr 0 => beta M Q a x * a * Real.sin (polar x) ^ 2
  | Sum.inr 1, Sum.inr 1 => -kerrNewmanSigma a x
  | Sum.inr 2, Sum.inr 2 =>
      -axialRadiusSq a x * Real.sin (polar x) ^ 2 -
        kerrNewmanMu M Q x * a ^ 2 * Real.sin (polar x) ^ 4 / kerrNewmanSigma a x
  | _, _ => 0

/-- The contravariant Doran Kerr–Newman components `g^{μν}`. -/
noncomputable def ginvComp (M Q a : ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  match μ, ν with
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr 0 =>
      -radiusRoot a x * Real.sqrt (kerrNewmanMu M Q x) / kerrNewmanSigma a x
  | Sum.inr 0, Sum.inl _ =>
      -radiusRoot a x * Real.sqrt (kerrNewmanMu M Q x) / kerrNewmanSigma a x
  | Sum.inr 0, Sum.inr 0 => -kerrNewmanDelta M Q a x / kerrNewmanSigma a x
  | Sum.inr 0, Sum.inr 2 => -a * beta M Q a x / kerrNewmanSigma a x
  | Sum.inr 2, Sum.inr 0 => -a * beta M Q a x / kerrNewmanSigma a x
  | Sum.inr 1, Sum.inr 1 => -1 / kerrNewmanSigma a x
  | Sum.inr 2, Sum.inr 2 => -(1 / (axialRadiusSq a x * Real.sin (polar x) ^ 2))
  | _, _ => 0

/-- The covariant Doran components are symmetric. -/
lemma gComp_symm (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp M Q a x μ ν = gComp M Q a x ν μ := by
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;> rfl

/-- On the regular chart the diagonal Doran components and inverse contract to one. -/
lemma sum_gComp_mul_ginvComp_diag (M Q a : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular M Q a) (μ : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp M Q a x μ ρ * ginvComp M Q a x ρ μ) = 1 := by
  have hr : 0 < radius x := hx.1
  have hmu : 0 < kerrNewmanMu M Q x := hx.2.1
  have hs : Real.sin (polar x) ≠ 0 := hx.2.2.1
  have hSig : kerrNewmanSigma a x ≠ 0 := ne_of_gt (kerrNewmanSigma_pos a x hr)
  have hR2 : 0 < axialRadiusSq a x := hx.2.2.2
  have hR2ne : axialRadiusSq a x ≠ 0 := ne_of_gt hR2
  have hsqrtR : Real.sqrt (axialRadiusSq a x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hR2)
  have hsqrtmu : Real.sqrt (kerrNewmanMu M Q x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmu)
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rcases μ with i | i <;> fin_cases i
  all_goals
    simp [gComp, ginvComp, beta, radiusRoot]
  all_goals field_simp [hSig, hR2ne, hsqrtR, hsqrtmu, hs]
  all_goals
    simp only [Real.sq_sqrt (le_of_lt hmu), Real.sq_sqrt hR2.le]
  all_goals
    simp only [kerrNewmanSigma_eq, kerrNewmanMu_eq, kerrNewmanDelta_eq, axialRadiusSq_eq,
      radius_eq, polar_eq, Real.sin_sq]
  all_goals ring

/-- On the regular chart the off-diagonal Doran components and inverse contract to zero. -/
lemma sum_gComp_mul_ginvComp_off (M Q a : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular M Q a) {μ ν : Fin 1 ⊕ Fin 3} (hμν : μ ≠ ν) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp M Q a x μ ρ * ginvComp M Q a x ρ ν) = 0 := by
  have hr : 0 < radius x := hx.1
  have hmu : 0 < kerrNewmanMu M Q x := hx.2.1
  have hs : Real.sin (polar x) ≠ 0 := hx.2.2.1
  have hSig : kerrNewmanSigma a x ≠ 0 := ne_of_gt (kerrNewmanSigma_pos a x hr)
  have hR2 : 0 < axialRadiusSq a x := hx.2.2.2
  have hR2ne : axialRadiusSq a x ≠ 0 := ne_of_gt hR2
  have hsqrtR : Real.sqrt (axialRadiusSq a x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hR2)
  have hsqrtmu : Real.sqrt (kerrNewmanMu M Q x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmu)
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j
  all_goals
    try
      exfalso
      exact hμν rfl
  all_goals
    simp [gComp, ginvComp, beta, radiusRoot]
  all_goals field_simp [hSig, hR2ne, hsqrtR, hsqrtmu, hs]
  all_goals
    try simp only [Real.sq_sqrt (le_of_lt hmu), Real.sq_sqrt hR2.le]
  all_goals
    simp only [kerrNewmanSigma_eq, kerrNewmanMu_eq, kerrNewmanDelta_eq, axialRadiusSq_eq,
      radius_eq, polar_eq, Real.sin_sq]
  all_goals ring

/-- On the regular chart the Doran components and inverse contract to the Kronecker delta. -/
lemma sum_gComp_mul_ginvComp (M Q a : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular M Q a) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp M Q a x μ ρ * ginvComp M Q a x ρ ν) =
      if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    simpa using sum_gComp_mul_ginvComp_diag M Q a x hx μ
  · simpa [h] using sum_gComp_mul_ginvComp_off M Q a x hx h

/-!

## B. The coordinate metric

The component functions are symmetric and contract to the Kronecker delta on the
regular chart, so `CoordinateMetric.ofComponents` packages them as a `CoordinateMetric 3`.

-/

/-- The Kerr–Newman metric in Doran coordinates as a `CoordinateMetric 3`. -/
noncomputable def doranMetric (M Q a : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (gComp M Q a) (ginvComp M Q a) (regular M Q a)
    (gComp_symm M Q a) (sum_gComp_mul_ginvComp M Q a)

/-- The regular chart of the Doran metric is `regular M Q a`. -/
@[simp]
lemma doranMetric_domain (M Q a : ℝ) :
    (doranMetric M Q a).domain = regular M Q a := rfl

/-- The covariant components of the Doran coordinate metric are `gComp`. -/
@[simp]
lemma doranMetric_gComp (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (doranMetric M Q a).gComp x μ ν = gComp M Q a x μ ν :=
  CoordinateMetric.ofComponents_gComp (g := gComp M Q a) (ginv := ginvComp M Q a)
    (domain := regular M Q a) (hg := gComp_symm M Q a) (hinv := sum_gComp_mul_ginvComp M Q a)
    x μ ν

/-- The contravariant components of the Doran coordinate metric are `ginvComp`. -/
@[simp]
lemma doranMetric_ginvComp (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (doranMetric M Q a).ginvComp x μ ν = ginvComp M Q a x μ ν :=
  CoordinateMetric.ofComponents_ginvComp (g := gComp M Q a) (ginv := ginvComp M Q a)
    (domain := regular M Q a) (hg := gComp_symm M Q a) (hinv := sum_gComp_mul_ginvComp M Q a)
    x μ ν

end Metrics.Doran

end GeneralRelativity
