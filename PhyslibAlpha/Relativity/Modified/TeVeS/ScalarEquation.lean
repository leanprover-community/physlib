/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
public import PhyslibAlpha.Relativity.Modified.Common.StandardMuAcceleration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The TeVeS scalar equation and point-mass field

The nonlinear weak-field scalar equation and its explicit spherical point-mass solution.

## i. Overview

In the quasi-static weak-field limit the TeVeS scalar equation has the Bekenstein–Milgrom form
`div (μ (|∇φ| / a₀) ∇φ) = 4 π G ρ`. The interpolating function and the divergence are supplied;
the residual and the standard-interpolant spherical field make the shared MOND interpolant
available to TeVeS.

## ii. Key results

- `tevesScalarResidual`, `tevesScalarResidual_eq_zero_iff`, `tevesScalarEquationResidual`,
  `tevesScalarEquationResidual_eq_zero_iff` : the scalar equation as a residual, the nonlinear
  TeVeS scalar equation, and their vanishing conditions.
- `tevesPointMassScalarField`, `tevesPointMassScalarField_relation`,
  `tevesPointMassScalarField_flux` : the spherical point-mass scalar field, the relation it
  solves, and its enclosed flux.
- `tevesScalarRelation`, `tevesNewtonianFieldLaw` : dimension-tagged scalar and Newtonian field
  laws.
- `tevesScalarRelation_isDimensionallyCorrect`,
  `tevesNewtonianFieldLaw_isDimensionallyCorrect` : invariance of both laws under changes of
  units.

## iii. Table of contents

- A. The nonlinear scalar equation and spherical point-mass field
- B. Dimensional correctness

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

open GeneralRelativity.Modified.Common

/-!
## A. The nonlinear scalar equation and spherical point-mass field

In the quasi-static weak-field limit the TeVeS scalar equation has the Bekenstein–Milgrom form
`div (μ (|∇φ| / a₀) ∇φ) = 4 π G ρ`. The interpolating function and the divergence are supplied;
the residual and the standard-interpolant spherical field make the shared MOND interpolant
available to TeVeS.
-/

/-- A scalar equation written as the difference `lhs - rhs` of its two sides. -/
noncomputable def tevesScalarResidual (lhs rhs : ℝ) : ℝ :=
  lhs - rhs

/-- The scalar equation holds exactly when its two sides are equal. -/
lemma tevesScalarResidual_eq_zero_iff (lhs rhs : ℝ) :
    tevesScalarResidual lhs rhs = 0 ↔ lhs = rhs := by
  rw [tevesScalarResidual, sub_eq_zero]

/-- The TeVeS scalar field equation `div (μ (|∇φ| / a₀) ∇φ) = 4 π G ρ` written as a residual, with
the interpolating-function divergence supplied. -/
noncomputable def tevesScalarEquationResidual
    (G : GravitationalConstant) (rho divMuGrad : ℝ) : ℝ :=
  tevesScalarResidual divMuGrad (4 * Real.pi * (G : ℝ) * rho)

/-- The TeVeS scalar equation holds exactly when the scalar divergence equals `4 π G ρ`. -/
lemma tevesScalarEquationResidual_eq_zero_iff
    (G : GravitationalConstant) (rho divMuGrad : ℝ) :
    tevesScalarEquationResidual G rho divMuGrad = 0 ↔
      divMuGrad = 4 * Real.pi * (G : ℝ) * rho := by
  rw [tevesScalarEquationResidual, tevesScalarResidual_eq_zero_iff]

/-- The spherical point-mass scalar field strength obtained from the standard interpolating
function: `standardMu (g / a₀) g = G M / r²`. -/
noncomputable def tevesPointMassScalarField
    (G : GravitationalConstant) (M a0 r : ℝ) : ℝ :=
  standardMuAcceleration a0 ((G : ℝ) * M / r ^ 2)

/-- Evaluation of the point-mass scalar field. -/
lemma tevesPointMassScalarField_eq (G : GravitationalConstant) (M a0 r : ℝ) :
    tevesPointMassScalarField G M a0 r =
      standardMuAcceleration a0 ((G : ℝ) * M / r ^ 2) := rfl

/-- The point-mass scalar field strength is nonnegative. -/
lemma tevesPointMassScalarField_nonneg (G : GravitationalConstant) (M a0 r : ℝ) :
    0 ≤ tevesPointMassScalarField G M a0 r :=
  standardMuAcceleration_nonneg _ _

/-- The spherical point-mass scalar field satisfies the standard-interpolant scalar equation
at every nonzero radius. -/
lemma tevesPointMassScalarField_relation {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    standardMu (tevesPointMassScalarField G M a0 r / a0) *
      tevesPointMassScalarField G M a0 r = (G : ℝ) * M / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  rw [tevesPointMassScalarField_eq]
  exact standardMuAcceleration_relation ha0 (div_nonneg hGM hr2.le)

/-- The enclosed spherical scalar flux `r² μ(g / a₀) g` of the point-mass field is constant
and equals `G M`. -/
lemma tevesPointMassScalarField_flux {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (tevesPointMassScalarField G M a0 r / a0) *
      tevesPointMassScalarField G M a0 r) = (G : ℝ) * M := by
  rw [tevesPointMassScalarField_relation ha0 hGM hr]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The point-mass scalar field is at least the Newtonian `G M / r²`. -/
lemma tevesPointMassScalarField_ge_newtonian {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) :
    (G : ℝ) * M / r ^ 2 ≤ tevesPointMassScalarField G M a0 r := by
  rw [tevesPointMassScalarField_eq]
  exact standardMuAcceleration_ge_newtonian ha0 (div_nonneg hGM (sq_nonneg r))

/-- Deep-MOND lower bound for the point-mass scalar field: `a₀ (G M / r²) ≤ g²`. -/
lemma tevesPointMassScalarField_deep_bound {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 ≤ a0) (hGM : 0 ≤ (G : ℝ) * M) :
    a0 * ((G : ℝ) * M / r ^ 2) ≤ tevesPointMassScalarField G M a0 r ^ 2 := by
  rw [tevesPointMassScalarField_eq]
  exact standardMuAcceleration_deep_bound ha0 (div_nonneg hGM (sq_nonneg r))

/-!

## B. Dimensional correctness

The scalar field relation and the Newtonian point-mass field law, stated on quantities carrying
their physical dimensions, are invariant under every change of units.

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The TeVeS scalar field relation `μ(g / a₀) g = g_N` on dimension-tagged scalar field
strength `g`, acceleration scale `a₀` and Newtonian field `g_N`. -/
def tevesScalarRelation (μ : ℝ → ℝ)
    (g a0 gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  μ (g.val / a0.val) * g.val = gN.val

/-- The TeVeS scalar field relation is dimensionally correct: it holds in one system of units if
and only if it holds in every system of units. -/
lemma tevesScalarRelation_isDimensionallyCorrect (μ : ℝ → ℝ) :
    IsDimensionallyCorrect (tevesScalarRelation μ) := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, tevesScalarRelation,
    WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  intro u1 u2 g a0 gN
  have hs : (↑((u2.dimScale u1) (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  apply propext
  constructor <;> intro h
  · field_simp [hs] at h ⊢
    simpa using h
  · field_simp [hs] at h ⊢
    simpa using h

/-- The Newtonian point-mass field law `g_N = G M / r²` on dimension-tagged field strength `g_N`,
gravitational constant `G`, source mass `M` and distance `r`. -/
noncomputable def tevesNewtonianFieldLaw
    (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (M : WithDim M𝓭 ℝ) (r : WithDim L𝓭 ℝ)
    (gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  gN = WithDim.cast (G * M / (r * r))

/-- The Newtonian point-mass field law is dimensionally correct: it holds in one system of
units if and only if it holds in every system of units. -/
lemma tevesNewtonianFieldLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect tevesNewtonianFieldLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, tevesNewtonianFieldLaw,
    WithDim.div_scaleUnit, WithDim.cast_scaleUnit, DMul.hMul_scaleUnit]
  intro u1 u2 G M r gN
  exact propext (scaleUnit_injective u2 u1 gN _)

end TeVeS

end Modified

end GeneralRelativity
