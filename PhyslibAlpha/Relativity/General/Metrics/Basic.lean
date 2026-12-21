/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The common layer of the metric charts

The lemmas that two or more metric charts share, so that no chart folder repeats them.

## i. Overview

The charts of `Metrics/` are static diagonal line elements, so several of them share the same
one-variable computations even when their coordinate scales differ. This module collects those
computations once, for every chart that needs them: a lemma belongs here as soon as a second chart
shares it, and a chart folder keeps only what is genuinely its own, such as the scales of its
coordinates, the closed forms of its nonvanishing symbols, and the closed-form table with its case
analysis over the index triple.

Two families live here. The first are the profiles of the time-time and radial components `-f(ξ)`
and `f(ξ)⁻¹`, namely `f'/(2f)`, `-f'/(2f)` and `f f'/2`, with their derivatives: whatever the chart,
the connection carries `Γ^t_{tξ} = f'/(2f)`, `Γ^ξ_{tt} = f f'/2` and `Γ^ξ_{ξξ} = -f'/(2f)`, and the
symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}` share a profile up to sign, so one lemma covers both.

The second are the profiles of the angular scales. `-r f(r)` is the `Γ^r_{θθ}` of any chart whose
polar scale is `r²`, and `-sin θ cos θ` and `cos θ / sin θ` are the `Γ^φ_{φθ}` of any chart whose
azimuthal scale is `r² sin²θ`. The coordinate-projection calculus supplies the derivative of a
squared coordinate profile and the `C²` composition of a profile with a coordinate, so a chart
that differentiates polynomial scales or checks `C²` regularity reads them from here.

## ii. Key results

- `GeneralRelativity.Metrics.deriv_derivFn_div_two_mul` : the derivative of `f'/(2f)`, the profile
  of the symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}`.
- `GeneralRelativity.Metrics.deriv_metricFn_mul_derivFn_div_two` : the derivative of `f f'/2`, the
  profile of the symbol `Γ^ξ_{tt}`.
- `GeneralRelativity.Metrics.deriv_neg_derivFn_div_two_mul` : the derivative of `-f'/(2f)`, the sign
  twin of the first profile, which the chart branches use for `Γ^ξ_{ξξ}`.
- `GeneralRelativity.Metrics.deriv_neg_mul_metricFn` : the derivative of the polar profile `-r f(r)`
  of a chart whose angular scale is `r²`.
- `GeneralRelativity.Metrics.deriv_neg_sin_mul_cos`, `deriv_cot` : the derivatives of the
  polar profiles `-sin θ cos θ` and `cot θ` of a chart whose angular scale is `r² sin²θ`.
- `GeneralRelativity.Metrics.deriv_cosh_sq_coord`, `deriv_sin_sq_coord` : the derivatives of the
  coordinate profiles `cosh²` and `sin²` shared by every chart with those radial and polar slots.
- `GeneralRelativity.Metrics.deriv_sq_coord` : the derivative of a squared coordinate profile
  `y ν ^ 2` along any chart direction.
- `GeneralRelativity.Metrics.contDiffAt_two_comp_coord` : a `C²` profile read through a coordinate
  is `C²`.
- `GeneralRelativity.Metrics.deriv_sinh_sq_coord`, `deriv_sin_sq_coord` : the derivatives of the
  coordinate profiles `sinh²` and `sin²` shared by every chart with those radial and polar
  slots.
- `GeneralRelativity.Metrics.contDiffAt_two_comp_coord` : a `C²` profile read through a
  coordinate is `C²`.
- `GeneralRelativity.Metrics.StaticDiagonal` : the diagonal entries of a static diagonal chart and
their reciprocals on its regular chart, with the components `StaticDiagonal.gComp` and
`StaticDiagonal.ginvComp`, the Kronecker-delta contraction and `StaticDiagonal.toCoordinateMetric`
that every such chart shares.

## iii. Table of contents

- A. Derivatives of the profile combinations
- B. The components of a static diagonal chart

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

open scoped SpaceTime

/-!

## A. Derivatives of the profile combinations

Each combination is differentiated with the quotient or product rule of one-variable calculus, which
is why the results can be stated without reference to a chart.

-/

/-- The derivative of the profile combination `f'/(2f)` carried by the symbols `Γ^t_{tξ}` and
`Γ^ξ_{ξξ}` of a static diagonal chart, as a one-variable `HasDerivAt`, which is the form
`SpaceTime.deriv_comp_coord` consumes. -/
lemma hasDerivAt_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    HasDerivAt (fun u : ℝ => deriv f u / (2 * f u))
      ((deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2) s :=
  hf'.hasDerivAt.div (hf.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hf0)

/-- The `deriv` form of `hasDerivAt_derivFn_div_two_mul`. -/
lemma deriv_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    deriv (fun u : ℝ => deriv f u / (2 * f u)) s =
      (deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 :=
  (hasDerivAt_derivFn_div_two_mul f s hf hf' hf0).deriv

/-- The derivative of the profile combination `-f'/(2f)` carried by the symbol `Γ^ξ_{ξξ}` of a
static diagonal chart, as a one-variable `HasDerivAt`, the sign twin of
`hasDerivAt_derivFn_div_two_mul`. -/
lemma hasDerivAt_neg_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    HasDerivAt (fun u : ℝ => -(deriv f u) / (2 * f u))
      ((-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2) s := by
  have hfun : (fun u : ℝ => -(deriv f u) / (2 * f u)) =
      fun u : ℝ => -1 * (deriv f u / (2 * f u)) := by
    funext u
    ring
  rw [hfun]
  have hval : -1 * ((deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) /
      (2 * f s) ^ 2) =
      (-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 := by
    ring
  simpa [hval] using (hasDerivAt_derivFn_div_two_mul f s hf hf' hf0).const_mul (-1)

/-- The `deriv` form of `hasDerivAt_neg_derivFn_div_two_mul`. -/
lemma deriv_neg_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    deriv (fun u : ℝ => -(deriv f u) / (2 * f u)) s =
      (-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 :=
  (hasDerivAt_neg_derivFn_div_two_mul f s hf hf' hf0).deriv

/-- The derivative of the profile combination `f f'/2` carried by the symbol `Γ^ξ_{tt}` of a static
diagonal chart, as a one-variable `HasDerivAt`. -/
lemma hasDerivAt_metricFn_mul_derivFn_div_two (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) :
    HasDerivAt (fun u : ℝ => f u * deriv f u / 2)
      ((deriv f s * deriv f s + f s * deriv (deriv f) s) / 2) s :=
  (hf.hasDerivAt.mul hf'.hasDerivAt).div_const 2

/-- The `deriv` form of `hasDerivAt_metricFn_mul_derivFn_div_two`. -/
lemma deriv_metricFn_mul_derivFn_div_two (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) :
    deriv (fun u : ℝ => f u * deriv f u / 2) s =
      (deriv f s * deriv f s + f s * deriv (deriv f) s) / 2 :=
  (hasDerivAt_metricFn_mul_derivFn_div_two f s hf hf').deriv

/-- The derivative of the profile combination `-r f(r)`, carried by the symbol `Γ^r_{θθ}` of a
static diagonal chart whose polar scale is `r²`. -/
lemma deriv_neg_mul_metricFn (f : ℝ → ℝ) (r : ℝ) (hf : DifferentiableAt ℝ f r) :
    deriv (fun s : ℝ => -(s * f s)) r = -(f r + r * deriv f r) := by
  simp only [deriv.fun_neg', differentiableAt_fun_id, hf, deriv_fun_mul, deriv_id'', one_mul,
    neg_add_rev]

/-- The derivative of the polar profile combination `-sin θ cos θ`, carried by the symbol
`Γ^φ_{θφ}` of a static diagonal chart whose azimuthal scale is `r² sin²θ`. -/
lemma deriv_neg_sin_mul_cos (θ : ℝ) :
    deriv (fun s : ℝ => -(Real.sin s * Real.cos s)) θ = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
  simp only [deriv.fun_neg', Real.differentiableAt_sin, Real.differentiableAt_cos,
    deriv_fun_mul, Real.deriv_sin, Real.deriv_cos', mul_neg, neg_add_rev, neg_neg]
  ring

/-- The derivative of `cot θ`, carried by the symbols `Γ^φ_{φθ}` and `Γ^φ_{θφ}` of a static diagonal
chart whose azimuthal scale is `r² sin²θ`. -/
lemma deriv_cot (θ : ℝ) (h : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => Real.cos s / Real.sin s) θ = -((Real.sin θ ^ 2)⁻¹) := by
  simp only [Real.differentiableAt_cos, Real.differentiableAt_sin, ne_eq, h, not_false_eq_true,
    deriv_fun_div, Real.deriv_cos', neg_mul, Real.deriv_sin]
  field_simp [h]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The derivative of the squared coordinate profile `y ν ^ 2` along any chart direction. -/
lemma deriv_sq_coord (x : SpaceTime 3) (ν μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => y ν ^ 2) x =
      2 * x ν * (if μ = ν then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x ν) (x ν) := by
    have hd := hasDerivAt_pow 2 (x ν)
    convert hd using 1
    ring
  exact SpaceTime.deriv_comp_coord (fun s : ℝ => s ^ 2) _ ν x h μ

/-- The derivative of a profile of the radial coordinate `Sum.inr 0`. -/
lemma deriv_cosh_sq_coord (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (y (Sum.inr 0)) ^ 2) x =
      2 * Real.cosh (x (Sum.inr 0)) * Real.sinh (x (Sum.inr 0)) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.cosh s ^ 2)
      (2 * Real.cosh (x (Sum.inr 0)) * Real.sinh (x (Sum.inr 0))) (x (Sum.inr 0)) := by
    have hd := (Real.hasDerivAt_cosh (x (Sum.inr 0))).pow 2
    convert hd using 1
    ring
  exact SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s ^ 2) _ (Sum.inr 0) x h μ

/-- The derivative of a profile of the radial coordinate `Sum.inr 0`. -/
lemma deriv_sinh_sq_coord (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (y (Sum.inr 0)) ^ 2) x =
      2 * Real.sinh (x (Sum.inr 0)) * Real.cosh (x (Sum.inr 0)) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (x (Sum.inr 0)) * Real.cosh (x (Sum.inr 0))) (x (Sum.inr 0)) := by
    have hd := (Real.hasDerivAt_sinh (x (Sum.inr 0))).pow 2
    convert hd using 1
    ring
  exact SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2) _ (Sum.inr 0) x h μ

/-- The derivative of a profile of the polar coordinate `Sum.inr 1`. -/
lemma deriv_sin_sq_coord (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (y (Sum.inr 1)) ^ 2) x =
      2 * Real.sin (x (Sum.inr 1)) * Real.cos (x (Sum.inr 1)) *
        (if μ = Sum.inr 1 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x (Sum.inr 1)) * Real.cos (x (Sum.inr 1))) (x (Sum.inr 1)) := by
    have hd := (Real.hasDerivAt_sin (x (Sum.inr 1))).pow 2
    convert hd using 1
    ring
  exact SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h μ

/-- A `C²` profile read through one coordinate is `C²`. -/
lemma contDiffAt_two_comp_coord (f : ℝ → ℝ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3)
    (hc2 : ContDiffAt ℝ 2 f (x ν)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => f (y ν)) x :=
  hc2.comp x (SpaceTime.contDiffAt_coord ν 2 x)

/-!

## B. The components of a static diagonal chart

Every chart of `Metrics/` is diagonal in its coordinates, so its components, their symmetry, the
Kronecker-delta contraction with the inverse and the packaging as a `CoordinateMetric` are the same
construction whatever the chart; only the diagonal entries differ. They are collected here once, so
that a chart supplies its three entries and inherits everything else.

-/

/-- The component data of a static diagonal chart: the diagonal entries `g_{μμ}` of the covariant
metric and `g^{μμ}` of its inverse, the regular chart, and the reciprocity of the two diagonals
there. A chart builds this from its own scales and then reads its components off it. -/
structure StaticDiagonal where
  /-- The diagonal entries `g_{μμ}` of the covariant metric. -/
  diag : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ
  /-- The diagonal entries `g^{μμ}` of the inverse metric. -/
  diagInv : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ
  /-- The regular chart, on which the metric is nondegenerate. -/
  regular : Set (SpaceTime 3)
  /-- The regular chart is the set of points at which no diagonal entry vanishes. -/
  mem_regular : ∀ x, x ∈ regular ↔ ∀ i, diag x i ≠ 0
  /-- The two diagonals are reciprocal on the regular chart. -/
  inv : ∀ x ∈ regular, ∀ i, diag x i * diagInv x i = 1

namespace StaticDiagonal

variable (C : StaticDiagonal)

/-- The covariant component `g_{μν}` of a static diagonal chart. -/
noncomputable def gComp (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then C.diag x μ else 0

/-- The contravariant component `g^{μν}` of a static diagonal chart. -/
noncomputable def ginvComp (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then C.diagInv x μ else 0

/-- A diagonal entry of the covariant metric. -/
@[simp]
lemma gComp_diag (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) : C.gComp x μ μ = C.diag x μ := by
  simp [gComp]

/-- A diagonal entry of the inverse metric. -/
@[simp]
lemma ginvComp_diag (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) : C.ginvComp x μ μ = C.diagInv x μ := by
  simp [ginvComp]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) : C.gComp x μ ν = 0 := by
  simp [gComp, h]

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) : C.ginvComp x μ ν = 0 := by
  simp [ginvComp, h]

/-- The components of a static diagonal chart are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : C.gComp x μ ν = C.gComp x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [gComp_off C x h, gComp_off C x (Ne.symm h)]

/-- On the regular chart a static diagonal chart and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (x : SpaceTime 3) (hx : x ∈ C.regular) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, C.gComp x μ ρ * C.ginvComp x ρ ν) = if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    have hif : (if μ = μ then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single μ]
    · simpa only [gComp_diag, ginvComp_diag] using C.inv x hx μ
    · intro b _ hb
      rw [gComp_off C x (fun hh => hb hh.symm), zero_mul]
    · intro hmem
      simp at hmem
  · have hif : (if μ = ν then (1 : ℝ) else 0) = 0 := by simp [h]
    rw [hif, Finset.sum_eq_zero]
    intro ρ _
    by_cases h1 : μ = ρ
    · subst h1
      rw [ginvComp_off C x h, mul_zero]
    · rw [gComp_off C x h1, zero_mul]

/-- The chart of regular points of a static diagonal chart is open: regularity persists on a
neighbourhood, as soon as the diagonal entries are continuous there. -/
lemma eventually_regular {x : SpaceTime 3} (hx : x ∈ C.regular)
    (h : ∀ i, ContinuousAt (fun y : SpaceTime 3 => C.diag y i) x) :
    ∀ᶠ y in nhds x, y ∈ C.regular := by
  simp only [C.mem_regular] at hx ⊢
  rw [Filter.eventually_all]
  exact fun i => (h i).eventually_ne (hx i)

/-- A static diagonal chart as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents C.gComp C.ginvComp C.regular
    (fun x μ ν => C.gComp_symm x μ ν) (fun x hx μ ν => C.sum_gComp_mul_ginvComp x hx μ ν)

/-- The regular chart of the packaged coordinate metric is `C.regular`. -/
@[simp]
lemma toCoordinateMetric_domain : C.toCoordinateMetric.domain = C.regular := rfl

/-- The covariant components of the packaged coordinate metric are `C.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    C.toCoordinateMetric.gComp x μ ν = C.gComp x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `C.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    C.toCoordinateMetric.ginvComp x μ ν = C.ginvComp x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

end StaticDiagonal

end Metrics

end GeneralRelativity
