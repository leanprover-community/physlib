/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.FamilyTransition
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Phase
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Spheroidal

/-!

# Allowed phase transitions

The phase transitions that preserve the profile parameters.

## i. Overview

An allowed phase transition is a family transition between two phases with the same mass,
charge and cosmological constant. The focal parameter records the boundary values of the source
and target charts. Every allowed phase transition projects to a chart family transition, and the
spheroidal-to-spherical transition uses the chart map `sphericalOfSpheroidal`.

## ii. Key results

- `Metrics.Transitions.AllowedTransition`, `AllowedTransition.familyTransition` : the allowed
  phase transitions and their projection to chart family transitions.
- `AllowedTransition.spheroidal_spherical_chartPoint` : the spheroidal-to-spherical chart map
  follows `sphericalOfSpheroidal`.

## iii. Table of contents

- A. Allowed phase transitions

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Allowed phase transitions

An allowed phase transition is a family transition between two phases with the same mass,
charge and cosmological constant. The focal parameter records the boundary values of the source
and target charts. Every allowed phase transition projects to a chart family transition, and the
spheroidal-to-spherical transition uses the chart map `sphericalOfSpheroidal`.

-/

/-- The allowed phase transitions. Each transition is a family transition whose source and
target phases carry the same profile parameters. The focal parameter is the coordinate of the
chart family, so it takes its boundary values `0` in the spherical phase and `∞` in the
paraboloidal phase. -/
inductive AllowedTransition : Phase → Phase → Prop where
  | spheroidal_spherical (a M Q Λ : ℝ) (ha : 0 < a) :
      AllowedTransition ⟨.spheroidal, ⟨(a : WithTop ℝ), M, Q, Λ⟩⟩
        ⟨.spherical, ⟨0, M, Q, Λ⟩⟩
  | spheroidal_paraboloidal (a M Q Λ : ℝ) (ha : 0 < a) :
      AllowedTransition ⟨.spheroidal, ⟨(a : WithTop ℝ), M, Q, Λ⟩⟩
        ⟨.paraboloidal, ⟨⊤, M, Q, Λ⟩⟩
  | paraboloidal_spherical (M Q Λ : ℝ) :
      AllowedTransition ⟨.paraboloidal, ⟨⊤, M, Q, Λ⟩⟩
        ⟨.spherical, ⟨0, M, Q, Λ⟩⟩
  | hyperboloidal_spherical (a M Q Λ : ℝ) (ha : 0 < a) :
      AllowedTransition ⟨.hyperboloidal, ⟨(a : WithTop ℝ), M, Q, Λ⟩⟩
        ⟨.spherical, ⟨0, M, Q, Λ⟩⟩
  | toroidal_spherical (a M Q Λ : ℝ) (ha : 0 < a) :
      AllowedTransition ⟨.toroidal, ⟨(a : WithTop ℝ), M, Q, Λ⟩⟩
        ⟨.spherical, ⟨0, M, Q, Λ⟩⟩

/-- Every allowed spheroidal-to-spherical phase transition has a positive focal parameter `a`
and uses the chart map `sphericalOfSpheroidal`, which sends `(ξ, η)` to `(a sinh ξ, η)`. -/
lemma AllowedTransition.spheroidal_spherical_chartPoint {P Q : Phase}
    (h : AllowedTransition P Q) (hP : P.family = .spheroidal) (hQ : Q.family = .spherical) :
    ∃ a : ℝ, 0 < a ∧ P.state.focalParameter = (a : WithTop ℝ) ∧
      Q.state.focalParameter = 0 ∧
        ∀ ξ η : ℝ, sphericalOfSpheroidal a ξ η = pointAt (a * Real.sinh ξ) η := by
  cases h with
  | spheroidal_paraboloidal _ _ _ _ _ => simp at hQ
  | paraboloidal_spherical _ _ _ => simp at hP
  | hyperboloidal_spherical _ _ _ _ _ => simp at hP
  | toroidal_spherical _ _ _ _ _ => simp at hP
  | spheroidal_spherical a M Q Λ ha =>
      exact ⟨a, ha, rfl, rfl, fun ξ η => sphericalOfSpheroidal_eq_pointAt a ξ η⟩

/-- Every allowed phase transition projects to an allowed family transition. -/
lemma AllowedTransition.familyTransition {P Q : Phase} (h : AllowedTransition P Q) :
    FamilyTransition P.family Q.family := by
  cases h <;> constructor

end Transitions

end Metrics

end GeneralRelativity
