/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
module

public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PhaseSpaceVolume
public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PoincareTheorem

/-!
# Liouville's theorem

## i. Overview

Liouville's theorem states that Hamiltonian evolution preserves
phase-space volume, a fundamental result connecting classical mechanics
with statistical mechanics.

By Poincaré's theorem, the spatial Jacobian $M$ of a Hamiltonian flow
is symplectic and therefore satisfies

$$
\det M = 1.
$$

The change-of-variables formula then gives

$$
\mu(F_t(A))
= \int_A |\det D F_t(z)|\,d\mu(z)
= \mu(A),
$$

where $F_t$ is the flow map and $A$ is a measurable region on which
the map is injective.

The formalisation applies to jointly twice continuously differentiable
flows of possibly time-dependent Hamiltonians, with phase-space volume
represented by an additive Haar measure.

Volume preservation provides a foundation for the study of invariant
measures, equilibrium ensembles and dynamical correlation functions
in classical statistical mechanics.

## ii. Key results

- `hamiltonian_flow_measure_image` : preservation of phase-space volume
  on measurable sets on which the time map is injective.

## iii. Table of contents

- A. Phase-space volume preservation

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed.,
  Springer (1989), Sections 16 and 44. [ref: arnold_mechanics]
-/

@[expose] public section

open Matrix Module MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-!
## A. Phase-space volume preservation
-/

/-- Liouville's theorem in finite-dimensional canonical coordinates:
a jointly C² Hamiltonian flow preserves phase-space volume on every
measurable set on which its time map is injective. -/
theorem hamiltonian_flow_measure_image
    (b : Basis (ι ⊕ ι) ℝ E) {H : ℝ → E → ℝ} {F : ℝ × E → E}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hH : ∀ u ∈ s, ContDiff ℝ 2 (H u)) (hF : ContDiff ℝ 2 F)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : ∀ z, F (t₀, z) = z)
    (hFlow : ∀ u ∈ s, ∀ z,
      HasDerivAt (fun v => F (v, z)) (hamiltonianVectorField b (H u) (F (u, z))) u)
    {t : ℝ} (ht : t ∈ s)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hA : MeasurableSet A) (hinj : Set.InjOn (fun z => F (t, z)) A) :
    μ ((fun z => F (t, z)) '' A) = μ A := by
  refine measure_image_eq_of_symplectic_fderivWithin b μ
    (f' := fun z => fderiv ℝ (fun w => F (t, w)) z) hA ?_ hinj ?_
  · intro z hz
    have hd := (hF.differentiable (by norm_num) (t, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right t z)
    exact hd.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  · intro z hz
    exact symplectic_spatial_jacobian_of_hamiltonian_flow b hs hconn hH hF ht₀ hinit
      hFlow ht z

end ClassicalMechanics
