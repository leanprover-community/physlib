/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.NondegenerateMetric
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Riemannian
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CovariantDerivative.LocalFrame
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UniformSpace.Matrix

/-!

# Levi-Civita connections of nondegenerate metrics

Covariant derivatives compatible with a metric of any signature, Levi-Civita connections and the
compatibility condition in a chart.

## i. Overview

A covariant derivative `∇` on the tangent bundle is compatible with a nondegenerate metric `g`
when the product rule `v (g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇_v Z)` holds. This is
`IsMetricCompatible`. A Levi-Civita connection of `g` is a torsion-free covariant derivative
compatible with `g`. The metric may have any signature, so this covers the Levi-Civita connection
of spacetime as well as that of a Riemannian manifold.

For the metric of a Riemannian bundle structure both notions agree with Mathlib's
`CovariantDerivative.IsMetricCompatible` and `CovariantDerivative.IsLeviCivitaConnection`. By
`isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection` Mathlib's Levi-Civita connection
of a Riemannian manifold is a Levi-Civita connection of its metric.

In the chart at a point `x₀` metric compatibility becomes the coordinate identity
`DG(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`. Here `G` is the chart metric `chartMetric` and `Γ`
is the Christoffel map of `∇` in the trivialization of the tangent bundle at `x₀`. This identity
is the first step towards the classical formula for the Christoffel symbols in terms of
derivatives of the metric.

## ii. Key results

- `Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible` : compatibility of a covariant
  derivative with a nondegenerate metric.
- `Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection` : a torsion-free covariant
  derivative compatible with the metric.
- `Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner` : for a
  Riemannian metric these are Mathlib's Levi-Civita connections.
- `Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.fderivWithin_chartMetric_apply` :
  metric compatibility in a chart, at any point of the chart domain.
- `Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.fderiv_chartMetric_apply` : metric
  compatibility in a chart, at an interior point.

## iii. Table of contents

- A. Levi-Civita connections of nondegenerate metrics
- B. Metric compatibility in a chart

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic` and
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel`.

-/

/-! ## A. Levi-Civita connections of nondegenerate metrics -/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

section Koszul

variable [CompleteSpace E] {Y' : Π x : M, TangentSpace I x} {f : M → ℝ}

end Koszul

/-- A covariant derivative `∇` on the tangent bundle is compatible with the nondegenerate metric
`g` when `v (g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇_v Z)` for every tangent vector `v` at `x` and all
vector fields `Y`, `Z` differentiable at `x`. -/

def IsMetricCompatible (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v)

variable {g}

/-- The product rule satisfied by a covariant derivative compatible with a nondegenerate metric. -/

theorem IsMetricCompatible.mvfderiv_eq (h : g.IsMetricCompatible cov) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v) :=
  h hY hZ v

/-- Compatibility with a nondegenerate metric may be tested along differentiable vector fields
`X` rather than along arbitrary tangent vectors. -/

theorem isMetricCompatible_iff :
    g.IsMetricCompatible cov ↔ ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
        g x (cov Y x (X x)) (Z x) + g x (Y x) (cov Z x (X x)) := by
  refine ⟨fun h _ X _ _ _ hY hZ ↦ h.mvfderiv_eq hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  simpa only [extend_apply_self] using h (mdifferentiableAt_extend I E v) hY hZ

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance,
compatibility with the metric is Mathlib's `CovariantDerivative.IsMetricCompatible`. -/

theorem isMetricCompatible_iff_of_apply_eq_inner [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsMetricCompatible cov ↔ cov.IsMetricCompatible (M := M) (V := TangentSpace I) := by
  simp only [isMetricCompatible_iff, CovariantDerivative.isMetricCompatible_iff, hg]

variable [FiniteDimensional ℝ E]

variable (g) in
/-- A covariant derivative on the tangent bundle is a Levi-Civita connection of the
nondegenerate metric `g` when it is torsion free and compatible with `g`. -/

structure IsLeviCivitaConnection (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Prop where
  /-- A Levi-Civita connection is compatible with the metric. -/
  isMetricCompatible : g.IsMetricCompatible cov
  /-- A Levi-Civita connection is torsion free. -/
  torsion : cov.torsion = 0

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance, its
Levi-Civita connections are those of Mathlib's `CovariantDerivative.IsLeviCivitaConnection`. -/

theorem isLeviCivitaConnection_iff_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsLeviCivitaConnection cov ↔ cov.IsLeviCivitaConnection :=
  ⟨fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mp h.isMetricCompatible, h.torsion⟩,
    fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mpr h.isMetricCompatible, h.torsion⟩⟩

variable (I M) in
/-- Mathlib's Levi-Civita connection of a smooth Riemannian manifold is a Levi-Civita connection of
its metric, viewed as a nondegenerate metric. -/

theorem isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) :=
  (isLeviCivitaConnection_iff_of_apply_eq_inner (ofRiemannianBundle_apply I M)).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

end Manifold.ContMDiffNondegenerateMetric

end
end

/-! ## B. Metric compatibility in a chart -/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff Manifold Topology

namespace Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}

section Coordinates

variable [FiniteDimensional ℝ E] {g} {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- Metric compatibility in coordinates at any point `y` of the chart domain at `x₀`, including a
boundary or corner point. Let `∇` be compatible with the nondegenerate metric `g`. Write `G` for
the chart metric and `Γ(u, v) = christoffelMap b _ y v u` for the Christoffel map of `∇` in the
trivialization at `x₀`. Here `v` is the field value and `u` the direction. The derivative of `G`
within the chart target is then `DG(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`.
-/

theorem IsMetricCompatible.fderivWithin_chartMetric_apply (h : g.IsMetricCompatible cov)
    (hy : y ∈ (extChartAt I x₀).source)
    (u v w : E) :
    fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target (extChartAt I x₀ y) u v w =
      g.chartMetric x₀ (extChartAt I x₀ y)
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y v u) w +
        g.chartMetric x₀ (extChartAt I x₀ y) v
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y w u) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hd := ((g.contDiffOn_chartMetric x₀) _ ((extChartAt I x₀).map_source hy))
    |>.differentiableWithinAt (by simp)
  have hV (v : E) : MDiffAt (T% (fun y' ↦ e.symm y' v)) y :=
    ((contMDiffOn_symm_baseSet (n := 1) v).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hbase)
  -- The pairing of the fields with constant coordinates `v` and `w` is, near `y`, the chart
  -- metric evaluated on `v` and `w`, composed with the chart.
  have hloc : (fun y' ↦ g y' (e.symm y' v) (e.symm y' w)) =ᶠ[𝓝 y]
      (fun z ↦ g.chartMetric x₀ z v w) ∘ extChartAt I x₀ :=
    eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hy) fun y' hy' ↦
      (g.chartMetric_extChartAt_apply hy' v w).symm
  have hF : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun z ↦ g.chartMetric x₀ z v w) (extChartAt I x₀).target (extChartAt I x₀ y)
      (((fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target
        (extChartAt I x₀ y)).flip v).flip w) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hd.hasFDerivWithinAt.clm_apply
        (hasFDerivWithinAt_const v (extChartAt I x₀ y) (extChartAt I x₀).target)).clm_apply
          (hasFDerivWithinAt_const w (extChartAt I x₀ y) (extChartAt I x₀).target))
        |>.hasMFDerivWithinAt
  have hderiv := (((hF.comp y
      (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt.hasMFDerivWithinAt
      (fun _ hz ↦ (extChartAt I x₀).map_source hz)).hasMFDerivAt
        ((isOpen_extChartAt_source x₀).mem_nhds hy))
      |>.congr_of_eventuallyEq hloc).mfderiv
  have hcomp : mvfderiv I (fun y' ↦ g y' (e.symm y' v) (e.symm y' w)) y (e.symm y u) =
      g y (cov (fun y' ↦ e.symm y' v) y (e.symm y u)) (e.symm y w) +
        g y (e.symm y v) (cov (fun y' ↦ e.symm y' w) y (e.symm y u)) :=
    h.mvfderiv_eq (hV v) (hV w) (e.symm y u)
  rw [covariantDerivative_symm_apply_symm b hcov hbase,
    covariantDerivative_symm_apply_symm b hcov hbase,
    ← g.chartMetric_extChartAt_apply hy, ← g.chartMetric_extChartAt_apply hy] at hcomp
  rw [← hcomp]
  have hφ : mfderiv% (extChartAt I x₀) y (e.symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  simp only [mvfderiv, hderiv, ContinuousLinearMap.comp_apply]
  -- The tangent identifications for the scalar model space are definitionally identities.
  change _ = fderivWithin ℝ (g.chartMetric x₀) (extChartAt I x₀).target
    (extChartAt I x₀ y) (mfderiv% (extChartAt I x₀) y (e.symm y u)) v w
  rw [hφ]

/-- Metric compatibility in coordinates at a point `y` of the chart domain at `x₀` whose chart
image lies in the interior of the model. Let `∇` be compatible with the nondegenerate metric `g`.
Write `G` for the chart metric and `Γ(u, v) = christoffelMap b _ y v u` for the Christoffel map of
`∇` in the trivialization at `x₀`. Here `v` is the field value and `u` the direction. The
derivative of `G` is then `DG(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`.
-/

theorem IsMetricCompatible.fderiv_chartMetric_apply (h : g.IsMetricCompatible cov)
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (u v w : E) :
    fderiv ℝ (g.chartMetric x₀) (extChartAt I x₀ y) u v w =
      g.chartMetric x₀ (extChartAt I x₀ y)
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y v u) w +
        g.chartMetric x₀ (extChartAt I x₀ y) v
          (christoffelMap b (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) y w u) := by
  have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  simpa only [fderivWithin_of_mem_nhds (f := g.chartMetric x₀) htarget] using
    h.fderivWithin_chartMetric_apply b hy u v w

end Coordinates

end Manifold.ContMDiffNondegenerateMetric

end
end
