/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Tensor–Vector–Scalar gravity (TeVeS)

Causal structure and inverse geometry of Bekenstein's disformal physical metric.

## i. Overview

TeVeS couples matter to a physical (Jordan) metric `g̃` built disformally from an Einstein
metric `g`, a scalar field `φ`, and a unit timelike vector field `U`. In the upstream `+---`
signature, with rest-frame aether `U` of Minkowski norm `1`, the disformal metric is

`g̃ = e^{-2φ} (g - U ⊗ U) + e^{2φ} U ⊗ U`.

In an orthonormal frame where `g = η = diag(1, -1, -1, -1)` and `U = ∂_t`, this reduces to
`diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. This module encodes that configuration on
`SpaceTime 3` as a `CoordinateMetric 3`, proves that `T.metric` remains symmetric and Lorentzian
(`g̃_{00} > 0`, `g̃_{ii} < 0`) for every scalar field `φ : SpaceTime 3 → ℝ`, preserves the
conformal spatial metric `e^{-2φ} δ`, and admits an explicit two-sided inverse.

## ii. Key results

- `TeVeSMetric`, `TeVeSMetric.metric`, `TeVeSMetric.metricInv` : TeVeS disformal metric data,
  physical metric as a `CoordinateMetric 3`, and inverse in the aether rest frame.
- `TeVeSMetric.symm`, `TeVeSMetric.lorentzian`, `TeVeSMetric.spatial` : symmetry, preserved
  Lorentzian signature, and spatial conformal rescaling.
- `tevesActionDensity`, `tevesScalarResidual`, `IsTeVeSSolution` : the TeVeS action density,
  its scalar equation residual, and a point at which it and the shared
  `modifiedEinsteinResidual` hold.

## iii. Table of contents

- A. The TeVeS physical metric and its inverse
- B. Signature, spatial rescaling, and inverse
- C. The TeVeS action and field equations at a point

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open GeneralRelativity.Modified.Common

/-!
## A. The TeVeS physical metric and its inverse

In the aether rest frame, the disformal coupling reverses the scalar conformal exponent between the
timelike aether direction and the orthogonal spatial hypersurface.
-/

/-- Data determining the TeVeS disformal physical (Jordan) metric in an aether rest frame
for a scalar field `φ` on `SpaceTime 3`. -/
structure TeVeSMetric where
  /-- Scalar field `φ` on spacetime. -/
  φ : SpaceTime 3 → ℝ

/-- Covariant components of the TeVeS physical metric in the aether rest frame:
`g̃ = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def metricComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (2 * T.φ x) else -Real.exp (-2 * T.φ x)
  else 0

/-- Contravariant components of the inverse TeVeS physical metric:
`diag(e^{-2φ}, -e^{2φ}, -e^{2φ}, -e^{2φ})`. -/
noncomputable def metricInvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (-2 * T.φ x) else -Real.exp (2 * T.φ x)
  else 0

/-- The TeVeS physical (Jordan) metric in a frame where the unit timelike vector is `∂_t` and
the Einstein metric is `η`:
`g̃ = e^{-2φ}(g - U ⊗ U) + e^{2φ} U ⊗ U = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def TeVeSMetric.metric (T : TeVeSMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun x => metricComp T x) (fun x => metricInvComp T x)
    Set.univ
    (fun x μ ν => by
      simp only [metricComp]
      by_cases h : μ = ν
      · subst ν; simp
      · simp [h, Ne.symm h])
    (fun x _ μ ν => by
      by_cases hμν : μ = ν
      · subst ν
        rw [Finset.sum_eq_single μ]
        · by_cases hμ : μ = Sum.inl 0
          · have e1 : metricComp T x μ μ = Real.exp (2 * T.φ x) := by
              simp [metricComp, hμ]
            have e2 : metricInvComp T x μ μ = Real.exp (-2 * T.φ x) := by
              simp [metricInvComp, hμ]
            rw [e1, e2, ← Real.exp_add]
            have hzero : 2 * T.φ x + -2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
          · have e1 : metricComp T x μ μ = -Real.exp (-2 * T.φ x) := by
              simp [metricComp, hμ]
            have e2 : metricInvComp T x μ μ = -Real.exp (2 * T.φ x) := by
              simp [metricInvComp, hμ]
            rw [e1, e2, neg_mul_neg, ← Real.exp_add]
            have hzero : -2 * T.φ x + 2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
        · intro ρ _ hρ
          simp [metricComp, Ne.symm hρ]
        · intro h
          exact absurd (Finset.mem_univ μ) h
      · have hzero : ∀ ρ : Fin 1 ⊕ Fin 3,
            metricComp T x μ ρ * metricInvComp T x ρ ν = 0 := by
          intro ρ
          by_cases hμρ : μ = ρ
          · subst ρ
            simp [metricComp, metricInvComp, hμν]
          · simp [metricComp, metricInvComp, hμρ]
        rw [Finset.sum_congr rfl (fun ρ _ => hzero ρ), Finset.sum_const_zero]
        simp [hμν])

/-- The inverse TeVeS physical metric `g̃⁻¹` as a tensor field on `SpaceTime 3`. -/
noncomputable def TeVeSMetric.metricInv (T : TeVeSMetric) (x : SpaceTime 3) :
    ℝT[3, .up, .up] :=
  T.metric.ginv x

/-- Covariant components of the TeVeS physical metric are `metricComp`. -/
@[simp] lemma TeVeSMetric.metric_gComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = metricComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Contravariant components of the TeVeS inverse metric are `metricInvComp`. -/
@[simp] lemma TeVeSMetric.metric_ginvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.ginvComp x μ ν = metricInvComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Symmetry of the TeVeS physical metric components. -/
lemma TeVeSMetric.symm (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = T.metric.gComp x ν μ :=
  T.metric.gComp_symm x μ ν

/-!
## B. Signature, spatial rescaling, and inverse

Positivity of the real exponential guarantees preserved Lorentzian signature and exact invertibility
for every scalar field `T.φ`.
-/

/-- The TeVeS physical metric remains Lorentzian for every scalar field `T.φ`: one positive
temporal entry and three negative spatial entries. -/
lemma TeVeSMetric.lorentzian (T : TeVeSMetric) (x : SpaceTime 3) :
    0 < T.metric.gComp x (Sum.inl 0) (Sum.inl 0) ∧
      ∀ i : Fin 3, T.metric.gComp x (Sum.inr i) (Sum.inr i) < 0 := by
  have h1 : 0 < Real.exp (2 * T.φ x) := Real.exp_pos _
  have h2 : 0 < Real.exp (-(2 * T.φ x)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · simp [metricComp, h1]
  · intro i
    simp [metricComp, h2]

/-- The spatial block of the TeVeS physical metric is the conformal rescaling `-e^{-2φ} δ`. -/
lemma TeVeSMetric.spatial (T : TeVeSMetric) (x : SpaceTime 3) (i : Fin 3) :
    T.metric.gComp x (Sum.inr i) (Sum.inr i) = -Real.exp (-2 * T.φ x) := by
  simp [metricComp]

/-- `T.metric.gMatrix x * T.metric.ginvMatrix x = 1`. -/
lemma TeVeSMetric.inv_mul (T : TeVeSMetric) (x : SpaceTime 3) :
    T.metric.gMatrix x * T.metric.ginvMatrix x = 1 :=
  T.metric.gMatrix_mul_ginvMatrix (x := x) (by
    change x ∈ (Set.univ : Set (SpaceTime 3))
    trivial)

/-- `T.metric.gMatrix x * T.metric.ginvMatrix x = 1`. -/
lemma TeVeSMetric.mul_inv (T : TeVeSMetric) (x : SpaceTime 3) :
    T.metric.ginvMatrix x * T.metric.gMatrix x = 1 :=
  T.metric.ginvMatrix_mul_gMatrix (x := x) (by
    change x ∈ (Set.univ : Set (SpaceTime 3))
    trivial)

/-!
## C. The TeVeS action and field equations at a point

The TeVeS action couples the Einstein term to the aether-projected scalar gradient and a scalar
potential. Varying it gives a projected scalar equation and a modified Einstein equation whose
scalar and vector stress contributions are supplied as data, so the equations are stated as
residuals rather than derived. The modified Einstein residual is the shared
`modifiedEinsteinResidual` from `Modified/Common/EinsteinResidual`.
-/

/-- The TeVeS action density at a point:
`R / (16 π G) - (1/2) (g^{μν} - U^μ U^ν) ∂_μ φ ∂_ν φ - V`, with the projected kinetic term and the
scalar potential `V` supplied. The matter coupling to the disformal metric is not included. -/
noncomputable def tevesActionDensity (G R gradPhiSq V : ℝ) : ℝ :=
  R / (16 * Real.pi * G) - gradPhiSq / 2 - V

/-- The TeVeS scalar equation in one frame component: the aether-projected d'Alembertian of the
scalar equals the supplied source. -/
noncomputable def tevesScalarResidual (projBox source : ℝ) : ℝ :=
  projBox - source

/-- The scalar equation holds exactly when the projected d'Alembertian equals its source. -/
lemma tevesScalarResidual_eq_zero_iff (projBox source : ℝ) :
    tevesScalarResidual projBox source = 0 ↔ projBox = source := by
  rw [tevesScalarResidual, sub_eq_zero]

/-- A point at which the TeVeS field equations hold. -/
structure IsTeVeSSolution (G Ecouple T projBox source : ℝ) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : modifiedEinsteinResidual G Ecouple T = 0
  /-- The scalar equation holds. -/
  scalar_eq : tevesScalarResidual projBox source = 0

end TeVeS

end Modified

end GeneralRelativity
