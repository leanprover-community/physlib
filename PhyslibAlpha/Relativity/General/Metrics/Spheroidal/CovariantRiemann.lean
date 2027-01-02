/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.RiemannCurv

/-!

# Covariant Riemann components of the static spheroidal chart

The twelve covariant Riemann components of the static spheroidal metric whose index pattern
repeats, lowered from the mixed components of `Spheroidal/RiemannCurv.lean`.

## i. Overview

The Riemann tensor of a static spheroidal metric is block diagonal: the components `R^ρ_{σμν}`
with `σ`, `μ` and `ν` not matching the first index vanish, and the twelve that remain are
`R^ρ_{σρσ}` for the ordered pairs `ρ ≠ σ` of directions. The Kretschmann scalar contracts the
covariant components `R_{ρσμν}`, and by `SpheroidalMetric.covariantRiemann_apply` each of them is
the mixed component lowered with the diagonal metric entry `g_{ρρ}`.

The components of the three pairs that contain `t` have the metric entry cancelled against the
curvature expression, the six spatial ones are recorded in the normal form of `ring_nf`, and the
two angular pairs contribute the single further component `R_{ξφηφ}`; the Kretschmann scalar of the
chart is read off them by substitution.

The remaining components pair the time direction with two different spatial scales, and they
vanish. Section B records the mixed components `R^t_{σμν}` with three spatial indices and section C
their covariant forms; section D records the mixed components with two lower time indices and
section E their covariant forms. Section F closes the components that pair the time direction with
a spatial pair sharing one of its indices, and section G their covariant forms; section H does the
same for a disjoint spatial pair, and section I their covariant forms. Section J closes the last
component, which pairs two spatial index pairs sharing the radial direction, and section K its
covariant form; section L closes the last one, which pairs the two spatial index pairs through the
angular direction, and section M its covariant form.

## ii. Key results

- `SpheroidalMetric.covariantRiemann_txitxi` : the component `R_{tξtξ}` is `f f''`.
- `SpheroidalMetric.covariantRiemann_xietaxieta` : the component `R_{ξηξη}`.
- `SpheroidalMetric.covariantRiemann_etaphietaphi` : the component `R_{ηφηφ}`.

## iii. Table of contents

- A. The lowered components
  - A.1. The components of the pair `(t, ξ)`
  - A.2. The components of the pair `(t, η)`
  - A.3. The components of the pair `(t, φ)`
  - A.4. The components of the pair `(ξ, η)`
  - A.5. The components of the pair `(ξ, φ)`
  - A.6. The components of the pair `(η, φ)`
  - A.7. The components of the pairs `(ξ, φ)` and `(η, φ)`
- B. The mixed components with a lower time index
- C. The covariant components with a lower time index
- D. The mixed components with two lower time indices
- E. The covariant components with two lower time indices
- F. The mixed components with a lower time index and two distinct spatial indices
- G. The covariant components of section F
- H. The mixed components with a lower time index and a disjoint spatial pair
- I. The covariant components of section H
- J. The mixed component pairing two spatial pairs that share an index
- K. The covariant component of section J
- L. The mixed component pairing two spatial pairs with the angular direction
- M. The covariant component of section L

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 14 (Sec. 14.6).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The lowered components

Each component is `g_{ρρ} R^ρ_{σρσ}`, with `g_{ρρ}` the diagonal metric entry of the repeated
index. The pairs containing `t` have `g_{ρρ}` cancelled against the curvature, using that the
scales of the regular chart do not vanish; the six spatial pairs keep the normal form of
`ring_nf` in terms of `f`, `scale` and `axialScale`.

-/

/-!

### A.1. The components of the pair `(t, ξ)`

-/

/-- The covariant component `R_{tξtξ}`. -/
lemma covariantRiemann_txitxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [covariantRiemann_apply S x, gComp_tt S x 0, riemann_txitxi S x hx hcont hd hf hf']
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-- The covariant component `R_{ξtξt}`. -/
lemma covariantRiemann_xitxit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
      deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [covariantRiemann_apply S x, gComp_xixi S x, riemann_xitxit S x hx hcont hd hf hf']
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-!

### A.2. The components of the pair `(t, η)`

-/

/-- The covariant component `R_{tηtη}`. -/
lemma covariantRiemann_tetateta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) / 2 := by
  rw [covariantRiemann_apply S x, gComp_tt S x 0, riemann_tetateta S x hx hcont hd hf]
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-- The covariant component `R_{ηtηt}`. -/
lemma covariantRiemann_etatetat (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) / 2 := by
  rw [covariantRiemann_apply S x, gComp_etaeta S x, riemann_etatetat S x hx hcont hd hf]
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-!

### A.3. The components of the pair `(t, φ)`

-/

/-- The covariant component `R_{tφtφ}`. -/
lemma covariantRiemann_tphitphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2 := by
  rw [covariantRiemann_apply S x, gComp_tt S x 0, riemann_tphitphi S x hx hcont hd hf]
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-- The covariant component `R_{φtφt}`. -/
lemma covariantRiemann_phitphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.axialScale x * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) / (2 * Real.sinh (radialCoord x)) := by
  rw [covariantRiemann_apply S x, gComp_phiphi S x, riemann_phitphit S x hx hcont hd hf]
  field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2, sinh_ne_zero S hx, sin_ne_zero S hx]

/-!

### A.4. The components of the pair `(ξ, η)`

-/

/-- The covariant component `R_{ξηξη}`. -/
lemma covariantRiemann_xietaxieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      -(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2) - S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2
        * Real.cosh (radialCoord x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord
        x))⁻¹ * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale
        x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * S.a ^ 2 * deriv
        S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (1 / 2)
        - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh
        (radialCoord x) * Real.cosh (radialCoord x) := by
  rw [covariantRiemann_apply S x, gComp_xixi S x, riemann_xietaxieta S x hx hcont hd hf]
  ring_nf

/-- The covariant component `R_{ηξηξ}`. -/
lemma covariantRiemann_etaxietaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
      S.scale x * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * (S.scale x)⁻¹ *
        deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) + S.scale x *
        S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2
        - S.scale x ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 - S.scale x ^
        2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 := by
  rw [covariantRiemann_apply S x, gComp_etaeta S x, riemann_etaxietaxi S x hx hcont hd hf]
  ring_nf

/-!

### A.5. The components of the pair `(ξ, φ)`

-/

/-- The covariant component `R_{ξφξφ}`. -/
lemma covariantRiemann_xiphixiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      -(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) - S.metricFn (radialCoord x) *
        (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
        (polarAngle x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4
        * (S.axialScale x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * S.a
        ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord
        x) * Real.sin (polarAngle x) ^ 2 * (1 / 2) - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
        deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2 := by
  rw [covariantRiemann_apply S x, gComp_xixi S x, riemann_xiphixiphi S x hx hcont hd hf]
  ring_nf

/-- The covariant component `R_{φξφξ}`. -/
lemma covariantRiemann_phixiphixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
      S.axialScale x * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * Real.sin
        (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * deriv S.metricFn (radialCoord x) * (S.metricFn
        (radialCoord x))⁻¹ * (-1 / 2) + S.axialScale x * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 -
        S.axialScale x ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        (S.axialScale x)⁻¹ ^ 2 - S.axialScale x ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [covariantRiemann_apply S x, gComp_phiphi S x, riemann_phixiphixi S x hx hcont hd hf]
  ring_nf

/-!

### A.6. The components of the pair `(η, φ)`

-/

/-- The covariant component `R_{ηφηφ}`. -/
lemma covariantRiemann_etaphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.scale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * Real.sin
        (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 - S.scale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2
        * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * Real.cosh (radialCoord x) ^ 2 * S.metricFn
        (radialCoord x) + S.scale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle
        x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * (S.axialScale x)⁻¹ - S.scale x ^ 2 *
        S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 +
        S.scale x ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        (S.scale x)⁻¹ ^ 2 := by
  rw [covariantRiemann_apply S x, gComp_etaeta S x, riemann_etaphietaphi S x hx hcont hd hf]
  ring_nf

/-- The covariant component `R_{φηφη}`. -/
lemma covariantRiemann_phietaphieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
      S.axialScale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (S.scale x)⁻¹ - S.axialScale x * S.a ^ 4
        * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
        Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.axialScale x * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        (S.axialScale x)⁻¹ ^ 2 - S.axialScale x ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.cos (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 + S.axialScale x ^ 2 * S.a ^ 2 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [covariantRiemann_apply S x, gComp_phiphi S x, riemann_phietaphieta S x hx hcont hd hf]
  ring_nf



/-!

### A.7. The components of the pairs `(ξ, φ)` and `(η, φ)`

The last nonvanishing component pairs the two angular directions, so its two index pairs differ; it
is the only component of the chart that does not repeat its pair.

-/

/-- The covariant component `R_{ξφηφ}`. -/
lemma covariantRiemann_xiphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) =
      -(S.a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) / S.scale x) := by
  rw [covariantRiemann_apply S x, gComp_xixi S x, riemann_xiphietaphi S x hx hcont hd hf]
  simp only [axialScale]
  field_simp [hx.1, hx.2.1]
  simp only [scale]
  ring

/-!

## B. The mixed components with a lower time index

The profile enters the curvature only through the `(t, ξ)` block, so a component that pairs an
index of that block with an index pair spanning the two spatial scales vanishes. The six mixed
components `R^t_{σμν}` with spatial `σ`, `μ` and `ν` have this shape. In three of them the two
derivative terms are derivatives of Christoffel entries `Γ^t` with two spatial indices, which are
identically zero, and the products cancel pairwise. In the other three the two derivative terms
coincide and the products cancel by commutativity of multiplication.

-/

/-- The component `R^t_{ξηξ}` vanishes: its derivative terms are derivatives of `Γ^t_{ξξ}` and
`Γ^t_{ηξ}`, both identically zero. -/
lemma riemannComp_txietaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 1)
      (fun y => S.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0)
      (fun y => S.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)) x = 0 := by
    simp [christoffel]
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
    (eventual_christoffel_eq S x hx hcont hd _ _ _),
    SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{ξηη}` vanishes: its two derivative terms coincide and its products
cancel. -/
lemma riemannComp_txietaeta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [christoffel_eq S x hx hf]
  ring

/-- The component `R^t_{ξφξ}` vanishes: its two derivative terms coincide and its products
cancel. -/
lemma riemannComp_txiphixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
    (eventual_christoffel_eq S x hx hcont hd _ _ _),
    SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{ξφφ}` vanishes: its two derivative terms coincide and its products
cancel. -/
lemma riemannComp_txiphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [christoffel_eq S x hx hf]
  ring

/-- The component `R^t_{ηφη}` vanishes: its two derivative terms coincide and its products
cancel. -/
lemma riemannComp_tetapheta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
    (eventual_christoffel_eq S x hx hcont hd _ _ _),
    SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{ηφφ}` vanishes: its two derivative terms coincide and its products
cancel. -/
lemma riemannComp_tetaphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [christoffel_eq S x hx hf]
  ring

/-!

## C. The covariant components with a lower time index

The metric is diagonal, so lowering the first index of a mixed component multiplies it by `g^t_t`
(`covariantRiemann_apply`), and the six mixed components of section B give the six covariant
components `R_{tσμν}`.

-/

/-- The covariant component `R_{tξηξ}` vanishes. -/
lemma covariantRiemann_txietaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) = 0 := by
  rw [covariantRiemann_apply, riemannComp_txietaxi S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tξηη}` vanishes. -/
lemma covariantRiemann_txietaeta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply, riemannComp_txietaeta S x hx hf, mul_zero]

/-- The covariant component `R_{tξφξ}` vanishes. -/
lemma covariantRiemann_txiphixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) = 0 := by
  rw [covariantRiemann_apply, riemannComp_txiphixi S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tξφφ}` vanishes. -/
lemma covariantRiemann_txiphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_txiphiphi S x hx hf, mul_zero]

/-- The covariant component `R_{tηφη}` vanishes. -/
lemma covariantRiemann_tetapheta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tetapheta S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tηφφ}` vanishes. -/
lemma covariantRiemann_tetaphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tetaphiphi S x hx hf, mul_zero]

/-!

## D. The mixed components with two lower time indices

Two of the three lower indices are time indices and the first index is spatial, so the component
pairs the time direction with the two spatial scales. The derivative of `Γ^ρ_{tt}` along an angular
coordinate vanishes because the profile depends on `ξ` alone, the derivative of the symbol
`Γ^ρ_{tσ}` along `t` vanishes because no symbol depends on `t`, and every connection product
carries a symbol
of the `(t, ξ)` block with two equal lower indices, which is zero.

-/

/-- The component `R^ξ_{tηt}` vanishes: the angular derivative of `Γ^ξ_{tt}` vanishes, `Γ^ξ_{ηt}` is
identically zero, and the two products `Γ^ξ_{ηη}Γ^η_{tt}` and `Γ^ξ_{tt}Γ^t_{ηt}` carry a zero. -/
lemma riemannComp_xitetat (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [deriv_christoffel_xitt_any S x 0 hf hf' (eventual_metricFn_diff S hd) (Sum.inr 1)]
    simp
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^ξ_{tφt}` vanishes: the angular derivative of `Γ^ξ_{tt}` vanishes, `Γ^ξ_{φt}` is
identically zero, and the two products `Γ^ξ_{φφ}Γ^φ_{tt}` and `Γ^ξ_{tt}Γ^t_{φt}` carry a zero. -/
lemma riemannComp_xitphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [deriv_christoffel_xitt_any S x 0 hf hf' (eventual_metricFn_diff S hd) (Sum.inr 2)]
    simp
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^η_{tφt}` vanishes: `Γ^η_{tt}` and `Γ^η_{φt}` are identically zero, and the two
products `Γ^η_{φφ}Γ^φ_{tt}` and `Γ^η_{tη}Γ^η_{φt}` carry a zero. -/
lemma riemannComp_etatphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-!

## E. The covariant components with two lower time indices

Lowering the first index of the three mixed components of section D multiplies by the diagonal entry
`g_{ρρ}` of their spatial first index.

-/

/-- The covariant component `R_{ξtηt}` vanishes. -/
lemma covariantRiemann_xitetat (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) = 0 := by
  rw [covariantRiemann_apply, riemannComp_xitetat S x hx hcont hd hf hf', mul_zero]

/-- The covariant component `R_{ξtφt}` vanishes. -/
lemma covariantRiemann_xitphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) = 0 := by
  rw [covariantRiemann_apply, riemannComp_xitphit S x hx hcont hd hf hf', mul_zero]

/-- The covariant component `R_{ηtφt}` vanishes. -/
lemma covariantRiemann_etatphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) = 0 := by
  rw [covariantRiemann_apply, riemannComp_etatphit S x hx hcont hd hf, mul_zero]

/-!

## F. The mixed components with a lower time index and two distinct spatial indices

The three components `R^t_{ηξη}`, `R^t_{φξφ}` and `R^t_{φηφ}` pair the time direction with a spatial
pair that shares one of its indices. Both derivative terms are derivatives of symbols `Γ^t` whose
lower indices are two spatial directions, hence are identically zero, and every connection product
carries such a symbol as well.

-/

/-- The component `R^t_{ηξη}` vanishes: both derivative terms differentiate a vanishing symbol and
every product carries one. -/
lemma riemannComp_tetaxieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{φξφ}` vanishes: both derivative terms differentiate a vanishing symbol and
every product carries one. -/
lemma riemannComp_tphixiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{φηφ}` vanishes: both derivative terms differentiate a vanishing symbol and
every product carries one. -/
lemma riemannComp_tphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-!

## G. The covariant components of section F

-/

/-- The covariant component `R_{tηξη}` vanishes. -/
lemma covariantRiemann_tetaxieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tetaxieta S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tφξφ}` vanishes. -/
lemma covariantRiemann_tphixiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tphixiphi S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tφηφ}` vanishes. -/
lemma covariantRiemann_tphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tphietaphi S x hx hcont hd hf, mul_zero]

/-!

## H. The mixed components with a lower time index and a disjoint spatial pair

The three components `R^t_{ξηφ}`, `R^t_{ηξφ}` and `R^t_{φξη}` pair the time direction with a spatial
pair disjoint from it. As in section F, every derivative and every product sees a symbol `Γ^t` whose
lower indices are two spatial directions.

-/

/-- The component `R^t_{ξηφ}` vanishes: both derivative terms differentiate a vanishing symbol
and every product carries one. -/
lemma riemannComp_txietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{ηξφ}` vanishes: both derivative terms differentiate a vanishing symbol
and every product carries one. -/
lemma riemannComp_tetaxiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-- The component `R^t_{φξη}` vanishes: both derivative terms differentiate a vanishing symbol
and every product carries one. -/
lemma riemannComp_tphixieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-!

## I. The covariant components of section H

-/

/-- The covariant component `R_{tξηφ}` vanishes. -/
lemma covariantRiemann_txietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_txietaphi S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tηξφ}` vanishes. -/
lemma covariantRiemann_tetaxiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tetaxiphi S x hx hcont hd hf, mul_zero]

/-- The covariant component `R_{tφξη}` vanishes. -/
lemma covariantRiemann_tphixieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply, riemannComp_tphixieta S x hx hcont hd hf, mul_zero]

/-!

## J. The mixed component pairing two spatial pairs that share an index

The component `R^ξ_{ηξφ}` is the last of the mixed components: it pairs two spatial index pairs that
share the radial direction. Its derivative terms differentiate `Γ^ξ_{ηφ}` and `Γ^ξ_{ξη}`, both
identically zero, and its two products `Γ^ξ_{ξξ}Γ^ξ_{φη}` and `Γ^ξ_{φφ}Γ^φ_{ξη}` each carry a
vanishing factor.

-/

/-- The component `R^ξ_{ηξφ}` vanishes: both derivative terms differentiate a vanishing symbol and
every product carries one. -/
lemma riemannComp_xietaxiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-!

## K. The covariant component of section J

-/

/-- The covariant component `R_{ξηξφ}` vanishes. -/
lemma covariantRiemann_xietaxiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_xietaxiphi S x hx hcont hd hf, mul_zero]

/-!

## L. The mixed component pairing two spatial pairs with the angular direction

The component `R^ξ_{ηηφ}` pairs the two spatial index pairs through the angular direction. Its
second derivative term is the angular derivative of `Γ^ξ_{ηη}`, which is a function of `ξ` alone and
hence has vanishing angular derivative, its first derivative term differentiates the vanishing
symbol `Γ^ξ_{φη}`, and every connection product carries a vanishing factor.

-/

/-- The component `R^ξ_{ηηφ}` vanishes. -/
lemma riemannComp_xietaetaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [deriv_christoffel_xietaeta S x hx hcont hd (Sum.inr 2)]
    simp
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel]

/-!

## M. The covariant component of section L

-/

/-- The covariant component `R_{ξηηφ}` vanishes. -/
lemma covariantRiemann_xietaetaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply, riemannComp_xietaetaphi S x hx hcont hd hf, mul_zero]
