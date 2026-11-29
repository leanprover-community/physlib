/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

meta import Lean.Util.CollectAxioms
public import Physlib.Mathematics.Geometry.Metric.PseudoRiemannian.Basic

/-!
# Lorentzian signature

A spacetime metric in Physlib's convention has one positive direction at every point.

## i. Overview

The fibrewise pseudo-inner product determines the inertia of the tangent space.

## ii. Key results

- `PseudoRiemannian.IsLorentzian` expresses the positive-time signature as a proposition.

## iii. Table of contents

- A. The coindex of a spacetime metric

## iv. References

See Physlib's Minkowski matrix for the sign convention.
-/

@[expose] public section

open Bundle
open scoped Manifold

/-!
## A. The coindex of a spacetime metric
-/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace (TangentSpace I x)]

variable (I) in
/-- The positive inertia of the tangent form at a point. -/
noncomputable def coindex (x : M) : ℕ := PseudoInnerProductSpace.coindex (TangentSpace I x)

variable (I M) in
/-- The metric is Lorentzian: exactly one positive direction at every point, i.e. signature
`(+, -, …, -)` in Physlib's `+---` convention. -/
class IsLorentzian : Prop where
  coindex_eq_one : ∀ x : M, coindex I x = 1

@[simp]
lemma coindex_eq_one [IsLorentzian I M] (x : M) : coindex I x = 1 :=
  IsLorentzian.coindex_eq_one x

end PseudoRiemannian

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms ``PseudoRiemannian.coindex_eq_one).filter
    fun ax => !allowed.contains ax
  unless extra.isEmpty do throwError "Unexpected axioms in coindex_eq_one: {extra}"
