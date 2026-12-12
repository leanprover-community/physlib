/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.ConfigurationManifold
public import PhyslibAlpha.ClassicalMechanics.Geometric.Hamiltonian.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.CanonicalForm

/-!

# The cotangent bundle as a phase space

The momenta of a mechanical system with configuration manifold `Q` form a symplectic manifold.

## i. Overview

The phase space of a mechanical system with configuration manifold `Q` is the cotangent bundle
`T*Q`, the space of positions and momenta. Its canonical symplectic form `ω = -dθ` is minus the
exterior derivative of the Liouville form `θ`. In canonical coordinates `(q, p)` it reads
`ω = dq ∧ dp`. This file makes `T*Q` with `ω` a symplectic manifold.

## ii. Key results

- `CotangentBundle.instSymplecticManifold` : The cotangent bundle with its canonical symplectic
  form is a symplectic manifold.
- `CotangentBundle.form_eq_symplecticForm` : Its symplectic form is the canonical one.

## iii. Table of contents

- A. The canonical symplectic manifold

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.2
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 6.2 [ref: MarsdenRatiu1999].

-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace CotangentBundle

/-!

## A. The canonical symplectic manifold

-/

/-- The cotangent bundle of a configuration manifold with its canonical symplectic form is a
symplectic manifold, the phase space of the system. -/
instance instSymplecticManifold :
    SymplecticManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) where
  symplecticForm := _root_.CotangentBundle.symplecticForm I Q
  isSymplectic := _root_.CotangentBundle.isSymplectic_symplecticForm

/-- The symplectic form of the phase space `T*Q` is its canonical symplectic form. -/
@[simp]
lemma form_eq_symplecticForm :
    SymplecticManifold.form (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) =
      _root_.CotangentBundle.symplecticForm I Q :=
  rfl

end CotangentBundle

end ClassicalMechanics.Geometric
