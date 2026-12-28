/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.Space.Basic
public import Physlib.Meta.TODO.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The linear triatomic molecule and its configuration space

## i. Overview

A symmetric linear triatomic molecule `A-B-A`, such as `CO₂`, has two end atoms of mass `m` and a
central atom of mass `M`, joined by two identical bonds of stiffness `k`.

For motion along the axis of the molecule, a configuration is the triple `(x₁, x₂, x₃)` of
displacements of the three atoms from equilibrium. The configuration space `Q` is a structure
with these three real fields. It is formalised as a three-dimensional smooth manifold with a
single chosen global coordinate, `ConfigurationSpace.val`, valued in `EuclideanSpace ℝ (Fin 3)`.
This coordinate supplies the topology and the smooth-manifold structure through a single global
chart, following the geometric harmonic oscillator in
`Physlib.ClassicalMechanics.HarmonicOscillator.Geometric.Basic`.

The global coordinate also identifies each tangent space with the same Euclidean model. The
map `tangentCoord q` records the coordinate representative of a tangent vector at `q`.

## ii. Key results

- `LinearTriatomic` : the masses and bond stiffness of the molecule.
- `LinearTriatomic.ConfigurationSpace` : the configuration manifold `Q` of axial displacements,
  a structure with the three displacements `x₁`, `x₂` and `x₃` as real fields.
- `LinearTriatomic.ConfigurationSpace.val` : the chosen global coordinate `(x₁, x₂, x₃)`, valued
  in `EuclideanSpace ℝ (Fin 3)`.
- `LinearTriatomic.ConfigurationSpace.valEquiv` : the coordinate equivalence identifying `Q` with
  its `EuclideanSpace ℝ (Fin 3)` model.
- `LinearTriatomic.ConfigurationSpace.valHomeomorphism` : the global coordinate homeomorphism
  underlying the manifold chart.
- `LinearTriatomic.ConfigurationSpace.valDiffeomorph` : the global coordinate chart as an analytic
  diffeomorphism.
- the `ChartedSpace` and `IsManifold` instances, exhibiting `Q` as a three-dimensional analytic
  manifold modeled on `EuclideanSpace ℝ (Fin 3)`.
- `LinearTriatomic.tangentCoord` : the chart-induced continuous linear equivalence from the
  tangent space at a configuration to `EuclideanSpace ℝ (Fin 3)`.
- `LinearTriatomic.contMDiff_tangentCoord` : displacement and velocity coordinates are jointly
  smooth on the tangent bundle.
- `LinearTriatomic.instFiniteDimensionalTangent` : finite-dimensionality of each tangent space.

## iii. Table of contents

- A. The molecule
- B. The configuration space type
- C. Topology and coordinate homeomorphism
- D. Smooth manifold structure
- E. The coordinate diffeomorphism
- F. Tangent-coordinate infrastructure

## iv. References

* Landau and Lifshitz, Mechanics, page 72, Section 24, Problem 1. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 6.4 (Free Vibrations of a
  Linear Triatomic Molecule). [ref: goldstein_classicalmechanics]
* Ivo Terek, Introductory Variational Calculus on Manifolds, page 1 (Section 1, Basic definitions
  and examples). [ref: terek_variational_manifolds]
-/

@[expose] public section

namespace ClassicalMechanics

/-!
## A. The molecule
-/

/-- A symmetric linear triatomic molecule: end atoms of mass `m`, a central atom of mass `M` and
  two identical bonds of stiffness `k`. -/
structure LinearTriatomic where
  /-- The mass `m` of each end atom. -/
  m : ℝ
  /-- The mass `M` of the central atom. -/
  M : ℝ
  /-- The stiffness `k` of each bond. -/
  k : ℝ
  /-- The end atoms have positive mass. -/
  m_pos : 0 < m
  /-- The central atom has positive mass. -/
  M_pos : 0 < M
  /-- The bonds have positive stiffness. -/
  k_pos : 0 < k

namespace LinearTriatomic

open scoped Manifold

/-!
## B. The configuration space type

`ConfigurationSpace` has the displacements of the three atoms from equilibrium as real fields.
Its chosen global coordinate `ConfigurationSpace.val` collects them in `EuclideanSpace ℝ (Fin 3)`.
-/

/-- The configuration space `Q` of the molecule for motion along its axis: the displacements
`(x₁, x₂, x₃)` of the three atoms from equilibrium. -/
@[ext]
structure ConfigurationSpace where
  /-- The displacement `x₁` of the first end atom from equilibrium. -/
  x₁ : ℝ
  /-- The displacement `x₂` of the central atom from equilibrium. -/
  x₂ : ℝ
  /-- The displacement `x₃` of the second end atom from equilibrium. -/
  x₃ : ℝ

namespace ConfigurationSpace

/-- The chosen global coordinate of a configuration: its displacements `(x₁, x₂, x₃)` as a point
of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def val (q : ConfigurationSpace) : EuclideanSpace ℝ (Fin 3) := !₂[q.x₁, q.x₂, q.x₃]

/-- The configuration with global coordinate `u`. -/
def ofVal (u : EuclideanSpace ℝ (Fin 3)) : ConfigurationSpace := ⟨u 0, u 1, u 2⟩

@[simp]
lemma val_ofVal (u : EuclideanSpace ℝ (Fin 3)) : (ofVal u).val = u := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma ofVal_val (q : ConfigurationSpace) : ofVal q.val = q := rfl

/-!
## C. Topology and coordinate homeomorphism

`ConfigurationSpace` carries the topology induced by its chosen coordinate
`ConfigurationSpace.val`. The wrapper/unwrapper pair is the coordinate equivalence `valEquiv`,
which is a homeomorphism `valHomeomorphism` for this induced topology. Hausdorffness and second
countability are transported across it from the model space.
-/

/-- The topology on configuration space, induced by the chosen coordinate
`ConfigurationSpace.val` into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable instance : TopologicalSpace ConfigurationSpace :=
  TopologicalSpace.induced ConfigurationSpace.val inferInstance

/-- The coordinate equivalence between configuration space and its `EuclideanSpace ℝ (Fin 3)`
model, given by `ConfigurationSpace.val` with inverse `ConfigurationSpace.ofVal`. -/
noncomputable def valEquiv : ConfigurationSpace ≃ EuclideanSpace ℝ (Fin 3) where
  toFun := val
  invFun := ofVal
  left_inv := ofVal_val
  right_inv := val_ofVal

/-- The global coordinate homeomorphism between configuration space and its
`EuclideanSpace ℝ (Fin 3)` model. Continuity in both directions is the universal property of the
induced topology. This homeomorphism underlies the single global chart. -/
noncomputable def valHomeomorphism : ConfigurationSpace ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toEquiv := valEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous fun u : EuclideanSpace ℝ (Fin 3) => (ofVal u).val
    simp only [val_ofVal]
    exact continuous_id'

/-- Configuration space is Hausdorff, transported from `EuclideanSpace ℝ (Fin 3)` across the
coordinate homeomorphism. -/
instance : T2Space ConfigurationSpace := valHomeomorphism.symm.t2Space

/-- Configuration space is second countable, transported from `EuclideanSpace ℝ (Fin 3)`
across the coordinate homeomorphism. -/
instance : SecondCountableTopology ConfigurationSpace :=
  valHomeomorphism.secondCountableTopology

/-!
## D. Smooth manifold structure

`ConfigurationSpace` is an analytic manifold modeled on `EuclideanSpace ℝ (Fin 3)`, via the
single global chart `valHomeomorphism`. With one chart the only coordinate change is the
chart's self-transition, which is analytic.
-/

/-- The structure of a charted space on `ConfigurationSpace`, modeled on its
`EuclideanSpace ℝ (Fin 3)` coordinate via the single global chart `valHomeomorphism`. -/
noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ConfigurationSpace where
  atlas := { valHomeomorphism.toOpenPartialHomeomorph }
  chartAt _ := valHomeomorphism.toOpenPartialHomeomorph
  mem_chart_source := by
    simp
  chart_mem_atlas := by
    intro x
    simp

open Manifold ContDiff

/-- The structure of a smooth (indeed analytic) manifold on `ConfigurationSpace`. With a
single global chart, the only coordinate change is the chart's self-transition, which is
analytic. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω ConfigurationSpace where
  compatible := by
    intro e1 e2 h1 h2
    simp [atlas, ChartedSpace.atlas] at h1 h2
    subst h1 h2
    exact symm_trans_mem_contDiffGroupoid valHomeomorphism.toOpenPartialHomeomorph

/-!
## E. The coordinate diffeomorphism

The single global chart is an analytic diffeomorphism, so `Q` is identified with its
`EuclideanSpace ℝ (Fin 3)` model as a smooth manifold. This lets smoothness of trajectories be
tested in the chosen global coordinate.
-/

/-- The global coordinate chart as an analytic diffeomorphism between `ConfigurationSpace` and
its `EuclideanSpace ℝ (Fin 3)` model, upgrading `valHomeomorphism` to a smooth identification. -/
noncomputable def valDiffeomorph :
    ConfigurationSpace ≃ₘ^ω⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
      EuclideanSpace ℝ (Fin 3) where
  toEquiv := valEquiv
  contMDiff_toFun := by
    have h := contMDiffOn_chart (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ω)
      (x := (⟨0, 0, 0⟩ : ConfigurationSpace))
    rw [show (chartAt (EuclideanSpace ℝ (Fin 3)) (⟨0, 0, 0⟩ : ConfigurationSpace)).source = Set.univ
        from rfl, contMDiffOn_univ] at h
    exact h
  contMDiff_invFun := by
    have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ω)
      (x := (⟨0, 0, 0⟩ : ConfigurationSpace))
    rw [show (chartAt (EuclideanSpace ℝ (Fin 3)) (⟨0, 0, 0⟩ : ConfigurationSpace)).target = Set.univ
        from rfl, contMDiffOn_univ] at h
    exact h

end ConfigurationSpace

/-!
## F. Tangent-coordinate infrastructure

The global coordinate on `ConfigurationSpace` also gives a coordinate representative for tangent
vectors. The tangent spaces inherit their normed real vector-space structure from the Euclidean
coordinate model, and `tangentCoord q` records the resulting continuous linear equivalence.
-/

noncomputable section

-- Let Lean use the definitional tangent/model identification used by `tangentCoord`.
set_option backward.isDefEq.respectTransparency false

/-- The model-space normed additive group structure on tangent spaces. -/
instance instNormedAddCommGroupTangent (q : ConfigurationSpace) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))

/-- The model-space real normed vector space structure on tangent spaces. -/
instance instNormedSpaceTangent (q : ConfigurationSpace) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The chart-induced continuous linear equivalence from the tangent space at `q` to the
Euclidean coordinate model `EuclideanSpace ℝ (Fin 3)`. -/
def tangentCoord (q : ConfigurationSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := v
  invFun v := v
  map_add' := by simp
  map_smul' := by simp

open scoped ContDiff in
/-- The global displacement and velocity coordinates are jointly smooth on the tangent
bundle. -/
lemma contMDiff_tangentCoord :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : TangentBundle (𝓡 3) ConfigurationSpace =>
        (p.proj.val, tangentCoord p.proj p.snd)) := by
  have hmap : ContMDiff (𝓡 3).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓡 3) (𝓡 3) ConfigurationSpace.valDiffeomorph) :=
    ConfigurationSpace.valDiffeomorph.contMDiff_toFun.contMDiff_tangentMap (by simp)
  have hprod := contMDiff_tangentBundleModelSpaceHomeomorph.comp hmap
  rw [← modelWithCornersSelf_prod] at hprod
  apply hprod.congr
  intro p
  apply Prod.ext
  · rfl
  change p.2 = mfderiv (𝓡 3) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin 3)) p.1) p.1 p.2
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
  exact (tangentCoordChange_self (I := 𝓡 3) (mem_extChartAt_source p.1)).symm

/-- Each tangent space is finite-dimensional because it is linearly equivalent to
`EuclideanSpace ℝ (Fin 3)` through `tangentCoord`. -/
instance instFiniteDimensionalTangent (q : ConfigurationSpace) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :=
  LinearEquiv.finiteDimensional (tangentCoord q).symm.toLinearEquiv

end

end LinearTriatomic

TODO "Derive the frequencies of vibration of a symmetric linear triatomic molecule."

end ClassicalMechanics
