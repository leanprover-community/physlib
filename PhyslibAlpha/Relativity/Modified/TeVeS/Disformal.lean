/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import PhyslibAlpha.Relativity.Modified.Common.RestAether
public import PhyslibAlpha.Relativity.Modified.TeVeS.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The TeVeS disformal geometry in the aether rest frame

The rest-frame aether components, disformal metric law, volume density, and spatial projector.

## i. Overview

The rest-frame aether is `U = ∂_t`. Writing `η` for the flat Einstein metric, the disformal
physical metric has components `e^{-2φ}(η_{μν} - U_μ U_ν) + e^{2φ} U_μ U_ν`. Its volume density
reduces to `e^{-2φ}`, and the projector `q^{μν} = η^{μν} - U^μ U^ν` projects the scalar gradient
onto the spatial hypersurface.

## ii. Key results

- `restAetherComp`, `restAetherComp_eq_minkowskiRestAether` : the rest-frame aether components
  and their agreement with the shared rest-frame aether vector.
- `TeVeSMetric.metricComp_disformal` : the component form of
  `g̃ = e^{-2φ}(η - U ⊗ U) + e^{2φ} U ⊗ U`.
- `TeVeSMetric.volumeDensity`, `TeVeSMetric.volumeDensity_sq` : the volume density `e^{-2φ}` of
  the physical metric and its square `e^{-4φ}`.
- `spatialProjectorComp`, `spatialProjectorTensor`, `spatialProjectorTensor_symm`,
  `spatialProjectorComp_apply_restAether` : the rest-frame spatial projector, its tensor form,
  symmetry, and annihilation of the aether.
- `projectedGradSq`, `projectedGradSq_eq` : the projected scalar kinetic invariant
  `q^{μν} ∂_μ φ ∂_ν φ` and its value in the rest frame.

## iii. Table of contents

- A. Disformal metric and volume density
- B. Spatial projector and projected scalar gradient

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
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. Disformal metric and volume density

The disformal law reverses the scalar conformal exponent between the timelike aether direction
and the orthogonal spatial hypersurface.
-/

/-- Coordinate components of the rest-frame aether `U = ∂_t`. -/
def restAetherComp (μ : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = Sum.inl 0 then 1 else 0

/-- The components `restAetherComp` agree with the shared rest-frame aether vector. -/
lemma restAetherComp_eq_minkowskiRestAether (μ : Fin 1 ⊕ Fin 3) :
    restAetherComp μ = minkowskiRestAether μ := by
  simp [restAetherComp, minkowskiRestAether, Lorentz.Velocity.zero, Lorentz.Vector.basis_apply,
    eq_comm]

/-- Component form of the TeVeS disformal law in the rest frame:
`g̃_{μν} = e^{-2φ} (η_{μν} - U_μ U_ν) + e^{2φ} U_μ U_ν`. -/
lemma TeVeSMetric.metricComp_disformal (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    TeVeSMetric.metricComp T x μ ν =
      Real.exp (-2 * T.φ x) * (minkowskiMatrix μ ν - restAetherComp μ * restAetherComp ν) +
        Real.exp (2 * T.φ x) * restAetherComp μ * restAetherComp ν := by
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [TeVeSMetric.metricComp, restAetherComp]

/-- The TeVeS physical volume density `e^{-2φ}` in the aether rest frame. -/
noncomputable def TeVeSMetric.volumeDensity (T : TeVeSMetric) (x : SpaceTime 3) : ℝ :=
  Real.exp (-2 * T.φ x)

/-- The square of the TeVeS volume density is `e^{-4φ}`. -/
lemma TeVeSMetric.volumeDensity_sq (T : TeVeSMetric) (x : SpaceTime 3) :
    T.volumeDensity x ^ 2 = Real.exp (-4 * T.φ x) := by
  have hexp : Real.exp (-2 * T.φ x) * Real.exp (-2 * T.φ x) =
      Real.exp (-4 * T.φ x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [TeVeSMetric.volumeDensity, sq, hexp]

/-!
## B. Spatial projector and projected scalar gradient

The projector `q^{μν} = η^{μν} - U^μ U^ν` removes the timelike aether direction from the scalar
gradient.
-/

/-- The rest-frame spatial projector `q^{μν} = η^{μν} - U^μ U^ν` acting on scalar gradients. -/
def spatialProjectorComp (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  minkowskiMatrix μ ν - restAetherComp μ * restAetherComp ν

/-- The rest-frame spatial projector as a contravariant `(2, 0)` real Lorentz tensor. -/
noncomputable def spatialProjectorTensor : ℝT[3, .up, .up] :=
  CoordinateMetric.contraTensorOfComp spatialProjectorComp

/-- Standard-basis components of `spatialProjectorTensor` are `spatialProjectorComp`. -/
@[simp] lemma spatialProjectorTensor_basis_repr_apply
    (b : ComponentIdx (S := realLorentzTensor 3) ![.up, .up]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.up, .up]).repr spatialProjectorTensor b =
      spatialProjectorComp (b 0) (b 1) := by
  simp [spatialProjectorTensor]

/-- The spatial projector is symmetric. -/
lemma spatialProjectorComp_symm (μ ν : Fin 1 ⊕ Fin 3) :
    spatialProjectorComp μ ν = spatialProjectorComp ν μ := by
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [spatialProjectorComp, restAetherComp]

/-- The spatial projector tensor is symmetric in its two indices. -/
lemma spatialProjectorTensor_symm :
    {spatialProjectorTensor | μ ν = spatialProjectorTensor | ν μ}ᵀ := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.up, .up]).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    spatialProjectorTensor_basis_repr_apply]
  exact spatialProjectorComp_symm (b 0) (b 1)

/-- The spatial projector annihilates the rest-frame aether. -/
lemma spatialProjectorComp_apply_restAether (μ : Fin 1 ⊕ Fin 3) :
    (∑ ν : Fin 1 ⊕ Fin 3, spatialProjectorComp μ ν * restAetherComp ν) = 0 := by
  rcases μ with i | i <;> fin_cases i <;>
    simp [spatialProjectorComp, restAetherComp]

/-- The projected scalar kinetic invariant `q^{μν} ∂_μ φ ∂_ν φ` in the rest frame. -/
noncomputable def projectedGradSq (dphi : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    spatialProjectorComp μ ν * dphi μ * dphi ν

/-- In the rest frame the projected scalar kinetic invariant is `-|∇φ|²`. -/
lemma projectedGradSq_eq (dphi : Fin 1 ⊕ Fin 3 → ℝ) :
    projectedGradSq dphi = -∑ i : Fin 3, dphi (Sum.inr i) ^ 2 := by
  simp [projectedGradSq, spatialProjectorComp, restAetherComp, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  ring

end TeVeS

end Modified

end GeneralRelativity
