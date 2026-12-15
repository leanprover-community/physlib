/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Mathematics.Groups.Unitary.Manifold
public import Physlib.Mathematics.Groups.SpecialUnitary.Manifold
public import Physlib.Particles.StandardModel.GaugeGroup.Basic

/-!
# Lie group structure of the Standard Model gauge group

The real analytic Lie group structure on the unquotiented gauge group.

## i. Overview

The color, weak isospin and hypercharge transformations form the existing product `GaugeGroupI`.
Its analytic Lie group structure lets one study spacetime-dependent gauge transformations through
the color and weak matrix entries and the complex hypercharge phase.

## ii. Key results

* `StandardModel.gaugeGroupI_lie`: the unquotiented gauge group is a real
  analytic Lie group.
* `StandardModel.GaugeGroupI.contMDiffOn_iff_components`: regularity is
  equivalent to regularity of the three factors in their usual coordinates.

## iii. Table of contents

- A. The Lie group structure
- B. Regularity in matrix and complex coordinates

## iv. References

* None.
-/

public section

open scoped Manifold ContDiff Matrix.Norms.Operator

noncomputable section

namespace StandardModel

/-!
## A. The Lie group structure

The special unitary factors use traceless skew-Hermitian generators as local coordinates.
The hypercharge factor inherits the unit-circle atlas while retaining its existing complex value.
Their product gives the geometry of the original, unquotiented gauge group.
-/

/-- The product model for the color, weak isospin and hypercharge factors. -/
abbrev GaugeGroupI.modelWithCorners :=
  (Matrix.specialUnitaryGroup.modelWithCorners (Fin 3)).prod
    ((Matrix.specialUnitaryGroup.modelWithCorners (Fin 2)).prod (𝓡 1))

/-- The unquotiented Standard Model gauge group is a real analytic Lie group. -/
lemma gaugeGroupI_lie : LieGroup GaugeGroupI.modelWithCorners ω GaugeGroupI := inferInstance

/-!
## B. Regularity in matrix and complex coordinates

In a local trivialization, a gauge transformation is represented by a group-valued field.
These criteria test its regularity through the matrix entries and complex phase, on the same
region and at the same order.
-/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}

/-- A map into the gauge group is `C^r` on a set exactly when the matrix entries
of both special unitary factors and the hypercharge phase are `C^r` there. -/
lemma GaugeGroupI.contMDiffOn_iff_components {f : M → GaugeGroupI} {s : Set M} :
    ContMDiffOn I GaugeGroupI.modelWithCorners r f s ↔
      (∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) r (fun x => (toSU3 (f x)).val i j) s) ∧
      (∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) r (fun x => (toSU2 (f x)).val i j) s) ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) r (fun x => (toU1 (f x) : ℂ)) s := by
  rw [GaugeGroupI.modelWithCorners, contMDiffOn_prod_iff, contMDiffOn_prod_iff,
    Matrix.specialUnitaryGroup.contMDiffOn_iff_entries,
    Matrix.specialUnitaryGroup.contMDiffOn_iff_entries, Unitary.contMDiffOn_iff_coe_complex]
  exact Iff.rfl

/-- A map into the gauge group is `C^r` exactly when its matrix entries and its
hypercharge phase are `C^r`. -/
lemma GaugeGroupI.contMDiff_iff_components {f : M → GaugeGroupI} :
    ContMDiff I GaugeGroupI.modelWithCorners r f ↔
      (∀ i j, ContMDiff I 𝓘(ℝ, ℂ) r (fun x => (toSU3 (f x)).val i j)) ∧
      (∀ i j, ContMDiff I 𝓘(ℝ, ℂ) r (fun x => (toSU2 (f x)).val i j)) ∧
      ContMDiff I 𝓘(ℝ, ℂ) r (fun x => (toU1 (f x) : ℂ)) := by
  simp only [← contMDiffOn_univ, GaugeGroupI.contMDiffOn_iff_components]

end StandardModel
