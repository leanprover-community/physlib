/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorField.Pullback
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
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.LieBracket

/-!

# Covariant derivatives in a local frame

Covariant derivatives written in a local frame, their Christoffel symbols and the symmetry of
these symbols for a torsion-free connection.

## i. Overview

A covariant derivative is additive on sections that are differentiable at a point.
`Manifold.covariantDerivative_sum` extends this to finite sums.

In a local frame `s₁, …, sₙ` of a vector bundle `V` a section is `σ = ∑ σⁱ sᵢ`. The product rule
gives `∇σ = ∑ (dσⁱ ⊗ sᵢ + σⁱ ∇sᵢ)`. For the frame of a trivialization `e` and a basis `b` of the
model fibre the first term is the flat derivative `frameCovariantDerivative`. It differentiates
the coefficients of a section and keeps the frame fixed. The second term is the Christoffel form
`christoffelForm`, so that `∇ = d + Γ` in the frame. Read in the trivializations of `V` and of
the tangent bundle the Christoffel form becomes the bilinear map `bundleChristoffelMap`.

On the tangent bundle the components of the Christoffel form in the frame are the Christoffel
symbols `Γᵏᵢⱼ` of `christoffelSymbol`, the coefficients of `∇_{eᵢ} eⱼ`. The bilinear map
`christoffelMap` collects them on the model space.

A covariant derivative on the tangent bundle is torsion-free when `∇_X Y - ∇_Y X = [X, Y]`. The
coordinate vector fields `∂ᵢ` of a chart commute. A torsion-free connection therefore satisfies
`∇_{∂ᵢ} ∂ⱼ = ∇_{∂ⱼ} ∂ᵢ`, which is the classical symmetry `Γᵏᵢⱼ = Γᵏⱼᵢ` of the Christoffel
symbols in a chart.

## ii. Key results

- `IsLocalFrameOn.covariantDerivative_eq_sum` : the product rule for a covariant derivative in a
  local frame.
- `Manifold.frameCovariantDerivative` : the flat derivative of a local frame.
- `Manifold.christoffelForm` : the Christoffel form of a covariant derivative in a local frame.
- `Manifold.covariantDerivative_eq_add_christoffelForm` : a covariant derivative is the flat
  derivative plus its Christoffel form.
- `Manifold.christoffelSymbol` : the Christoffel symbols `Γᵏᵢⱼ` of a covariant derivative on the
  tangent bundle.
- `Manifold.christoffelMap` : the Christoffel symbols collected into a bilinear map on the model
  space.
- `CovariantDerivative.IsTorsionFree` : a covariant derivative with `∇_X Y - ∇_Y X = [X, Y]`.
- `Manifold.christoffelSymbol_comm` : the Christoffel symbols of a torsion-free connection are
  symmetric in their lower indices.

## iii. Table of contents

- A. Covariant derivatives of finite sums of sections
- B. Covariant derivatives read in a local frame
- C. Torsion-free covariant derivatives
- D. Christoffel symbols in a coordinate frame

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame`,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion` and
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame`.

-/

/-! ## A. Covariant derivatives of finite sums of sections -/

public section

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {x : M}
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

/-- A covariant derivative over `u` commutes with finite sums of sections differentiable at a
point of `u`. -/

theorem covariantDerivative_sum {κ : Type*} {u : Set M} {s : Finset κ} {τ : κ → Π x : M, V x}
    (hcov : IsCovariantDerivativeOn F cov u) (hx : x ∈ u)
    (hτ : ∀ i ∈ s, MDiffAt (T% (τ i)) x) :
    cov (∑ i ∈ s, τ i) x = ∑ i ∈ s, cov (τ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hcov.zero hx
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hτ
    have hsum : MDiffAt (T% (∑ j ∈ s, τ j)) x := by
      simpa [Finset.sum_apply] using
        MDifferentiableAt.sum_section (t := fun j (y : M) ↦ τ j y) (s := s) hτ.2
    rw [Finset.sum_insert hi, hcov.add hτ.1 hsum hx, ih hτ.2, Finset.sum_insert hi]

end Manifold

namespace IsCovariantDerivativeOn

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {u : Set M}
  {σ σ' : Π x : M, V x} {x : M}

end IsCovariantDerivativeOn

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]

end CovariantDerivative

end
end

/-! ## B. Covariant derivatives read in a local frame -/

public section

open Bundle FiberBundle Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace IsLocalFrameOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {ι : Type*} [Fintype ι] {s : ι → Π x, V x} {u : Set M} {x : M}

/-- A covariant derivative in a local frame differentiates the coefficients and the frame
sections by the product rule. Only differentiability of the coefficient functions at the point
is required. -/

theorem covariantDerivative_eq_sum {n : ℕ∞ω} (hs : IsLocalFrameOn I F n s u)
    (hn : 1 ≤ n) (hu : u ∈ 𝓝 x)
    {cov : (Π x, V x) → Π x, TangentSpace I x →L[𝕜] V x}
    (hcov : IsCovariantDerivativeOn F cov u) {σ : Π x, V x}
    (hcoeff : ∀ i, MDiffAt (fun y ↦ hs.coeff i y (σ y)) x) :
    cov σ x = ∑ i, (hs.coeff i x (σ x) • cov (s i) x +
      (mvfderiv I (fun y ↦ hs.coeff i y (σ y)) x).smulRight (s i x)) := by
  have hframe (i : ι) : MDiffAt (T% (s i)) x :=
    (((hs.contMDiffOn i).contMDiffAt hu).of_le hn).mdifferentiableAt one_ne_zero
  have hterm (i : ι) : MDiffAt (T% ((fun y ↦ hs.coeff i y (σ y)) • s i)) x :=
    (hcoeff i).smul_section (hframe i)
  have hsum : MDiffAt (T% (∑ i, (fun y ↦ hs.coeff i y (σ y)) • s i)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ (fun y ↦ hs.coeff i y (σ y)) • s i)
      (s := (Finset.univ : Finset ι)) (fun i _ ↦ hterm i)
  have heq : ∀ᶠ y in 𝓝 x, σ y = (∑ i, (fun z ↦ hs.coeff i z (σ z)) • s i) y := by
    filter_upwards [hs.eventually_eq_sum_coeff_smul σ hu] with y hy
    simpa [Finset.sum_apply] using hy
  have hσ := hsum.congr_of_eventuallyEq (heq.mono fun y hy ↦ congrArg (TotalSpace.mk' F y) hy)
  rw [hcov.congr_of_eventuallyEq hσ hsum hu heq,
    _root_.Manifold.covariantDerivative_sum hcov (mem_of_mem_nhds hu) (fun i _ ↦ hterm i)]
  exact Finset.sum_congr rfl fun i _ ↦ hcov.leibniz (hframe i) (hcoeff i) (mem_of_mem_nhds hu)

end IsLocalFrameOn

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

end CovariantDerivative

namespace Manifold

section GeneralFibre

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {x : M} {σ : Π x : M, V x}
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

variable [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι] (b : Basis ι 𝕜 F)
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]

variable (I) in
/-- The flat covariant derivative attached to the local frame induced by a trivialization `e` of
`V` and a basis `b` of the model fibre: it differentiates the coefficient functions of a section
and keeps the frame fixed. It is a covariant derivative over `e.baseSet`, by
`isCovariantDerivativeOn_frameCovariantDerivative`; outside that set it carries a junk value. -/

def frameCovariantDerivative (b : Basis ι 𝕜 F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[𝕜] V x :=
  ∑ i, (mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) σ) x).smulRight
    (e.localFrame b i x)

/-- The flat covariant derivative of the frame, evaluated on a tangent vector. -/

theorem frameCovariantDerivative_apply (v : TangentSpace I x) :
    frameCovariantDerivative I b e σ x v =
      ∑ i, mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) σ) x v •
        e.localFrame b i x := by
  simp [frameCovariantDerivative]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- The flat frame derivative of the section `z ↦ e.symm z v` with constant coordinates `v`
vanishes at every point. -/

@[simp]

theorem frameCovariantDerivative_symm_const (v : F) :
    frameCovariantDerivative I b e (fun z ↦ e.symm z v) x = 0 := by
  by_cases hx : x ∈ e.baseSet
  · -- The `i`-th coefficient of the section is the constant `b.coord i v` on `e.baseSet`.
    have hconst (i : ι) : mvfderiv I (LinearMap.piApply (e.localFrameCoeff I b i)
        (fun z ↦ e.symm z v)) x = 0 := by
      ext w
      refine mvfderiv_localFrameCoeff_apply b (g := fun _ ↦ b.coord i v)
        (hasMFDerivAt_const _ _) i ?_ w
      filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
      rw [e.localFrameCoeff_eq_coeff (b := b) (s := fun z ↦ e.symm z v) hz]
      simp [e.apply_mk_symm hz]
    ext w
    rw [frameCovariantDerivative_apply]
    simp only [hconst, zero_apply, zero_smul, Finset.sum_const_zero]
  · ext w
    rw [frameCovariantDerivative_apply, zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [e.localFrame_apply_of_notMem b hx, smul_zero]

omit [FiniteDimensional 𝕜 F] in
/-- The flat frame derivative satisfies the covariant-derivative axioms on the base set of the
trivialization defining the frame. -/

theorem isCovariantDerivativeOn_frameCovariantDerivative :
    IsCovariantDerivativeOn F (frameCovariantDerivative I b e) e.baseSet where
  add {σ σ'} {x} hσ hσ' hx := by
    have : FiniteDimensional 𝕜 F := Module.Finite.of_basis b
    have key (i : ι) :
        mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) (σ + σ')) x =
          mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) σ) x +
            mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) σ') x := by
      have hsplit : (LinearMap.piApply (e.localFrameCoeff I b i)) (σ + σ') =
          (LinearMap.piApply (e.localFrameCoeff I b i)) σ +
            (LinearMap.piApply (e.localFrameCoeff I b i)) σ' := by
        ext y; simp
      rw [hsplit, mvfderiv_add (mdifferentiableAt_localFrameCoeff b hx hσ i)
        (mdifferentiableAt_localFrameCoeff b hx hσ' i)]
    ext v
    simp only [frameCovariantDerivative_apply, add_apply, key, add_smul,
      Finset.sum_add_distrib]
  leibniz {σ g x} hσ hg hx := by
    have : FiniteDimensional 𝕜 F := Module.Finite.of_basis b
    have hcoeff (i : ι) : MDiffAt ((LinearMap.piApply (e.localFrameCoeff I b i)) σ) x :=
      mdifferentiableAt_localFrameCoeff b hx hσ i
    have key (i : ι) (v : TangentSpace I x) :
        mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) (g • σ)) x v =
          g x * mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) σ) x v +
            mvfderiv I g x v * e.localFrameCoeff I b i x (σ x) := by
      have hsplit : (LinearMap.piApply (e.localFrameCoeff I b i)) (g • σ) =
          g * (LinearMap.piApply (e.localFrameCoeff I b i)) σ := by
        ext y; simp
      rw [hsplit, mvfderiv_mul hg (hcoeff i)]
      simp only [add_apply, smul_apply, smul_eq_mul, LinearMap.piApply_apply_apply]
      ring
    ext v
    simp only [frameCovariantDerivative_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, key, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rw [← e.eq_sum_localFrameCoeff_smul (s := σ) hx]

omit [FiniteDimensional 𝕜 F] in
/-- The local frame formula: over the base set of a trivialization, a covariant derivative is the
flat derivative of the frame coefficients plus the coefficients times the covariant derivatives
of the frame sections. -/

theorem covariantDerivative_eq_frameCovariantDerivative_add_sum
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (hx : x ∈ e.baseSet)
    (hσ : MDiffAt (T% σ) x) :
    cov σ x = frameCovariantDerivative I b e σ x +
      ∑ i, e.localFrameCoeff I b i x (σ x) • cov (e.localFrame b i) x := by
  have : FiniteDimensional 𝕜 F := Module.Finite.of_basis b
  have h := (e.isLocalFrameOn_localFrame_baseSet I 1 b).covariantDerivative_eq_sum
    le_rfl (e.open_baseSet.mem_nhds hx) hcov (fun i ↦ mdifferentiableAt_localFrameCoeff b hx hσ i)
  rw [Finset.sum_add_distrib, add_comm] at h
  rw [frameCovariantDerivative]
  exact h

/-- The Christoffel form of a covariant derivative in a local frame: the endomorphism-valued
one-form by which the covariant derivative differs from the flat derivative
`frameCovariantDerivative` of the frame. -/

def christoffelForm (hcov : IsCovariantDerivativeOn F cov e.baseSet) :
    Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  hcov.difference (isCovariantDerivativeOn_frameCovariantDerivative b)

/-- A covariant derivative is the flat derivative of its frame plus its Christoffel form. -/

theorem covariantDerivative_eq_add_christoffelForm
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (hx : x ∈ e.baseSet)
    (hσ : MDiffAt (T% σ) x) :
    cov σ x = frameCovariantDerivative I b e σ x + christoffelForm b hcov x (σ x) := by
  rw [christoffelForm, IsCovariantDerivativeOn.difference_apply _ _ hx hσ]
  abel

/-- The Christoffel form is the frame expansion of the covariant derivatives of the frame
sections. -/

theorem christoffelForm_apply (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    (hx : x ∈ e.baseSet) (v : V x) :
    christoffelForm b hcov x v = ∑ i, e.localFrameCoeff I b i x v • cov (e.localFrame b i) x := by
  have hext : MDiffAt (T% (extend F v)) x := mdifferentiableAt_extend I F v
  have hv : (extend F v) x = v := extend_apply_self F v
  have h := covariantDerivative_eq_frameCovariantDerivative_add_sum b hcov hx hext
  rw [covariantDerivative_eq_add_christoffelForm b hcov hx hext, hv] at h
  exact add_right_injective _ h

/-- A covariant derivative differentiates the section with constant coordinates `v` in the
trivialization `e` by its Christoffel form: the flat derivative of such a section vanishes. -/

theorem covariantDerivative_symm_eq_christoffelForm
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (hx : x ∈ e.baseSet) (v : F) :
    cov (fun y ↦ e.symm y v) x = christoffelForm b hcov x (e.symm x v) := by
  have hσ : MDiffAt (T% (fun y ↦ e.symm y v)) x :=
    ((contMDiffOn_symm_baseSet v).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  rw [covariantDerivative_eq_add_christoffelForm b hcov hx hσ, add_eq_right,
    frameCovariantDerivative_symm_const b v]

section BundleChristoffelMap

variable [IsManifold I 1 M]
  (eT : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas eT]

/-- The Christoffel form of a covariant derivative on `V`, transported through the bundle
trivialization `e` and a tangent-bundle trivialization `eT` to a continuous bilinear map
`F →L[𝕜] E →L[𝕜] F`. -/

def bundleChristoffelMap (hcov : IsCovariantDerivativeOn F cov e.baseSet) (x : M) :
    F →L[𝕜] E →L[𝕜] F :=
  ((e.continuousLinearMap (RingHom.id 𝕜) (eT.continuousLinearMap (RingHom.id 𝕜) e))
    ⟨x, christoffelForm b hcov x⟩).2

/-- The bundle Christoffel map is the Christoffel form read in the trivializations `e` and `eT`:
it acts on the coordinates of a fibre vector and of a tangent direction, returning the coordinates
of the value of the Christoffel form on them. -/

theorem bundleChristoffelMap_apply (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    (v : F) (u : E) :
    bundleChristoffelMap b eT hcov x v u =
      e.continuousLinearMapAt 𝕜 x
        (christoffelForm b hcov x (e.symmL 𝕜 x v) (eT.symmL 𝕜 x u)) := by
  by_cases hx : x ∈ e.baseSet
  swap
  · simp [bundleChristoffelMap, Bundle.Trivialization.continuousLinearMap_apply,
      e.symmL_apply_of_notMem (R := 𝕜) hx, Bundle.Trivialization.linearMapAt_apply, hx]
  by_cases hxT : x ∈ eT.baseSet
  swap
  · rw [eT.symmL_apply_of_notMem (R := 𝕜) hxT, map_zero, map_zero]
    simp [bundleChristoffelMap, Bundle.Trivialization.continuousLinearMap_apply,
      Bundle.Trivialization.linearMapAt_apply, hxT]
  have hxe : x ∈ (eT.continuousLinearMap (RingHom.id 𝕜) e).baseSet := ⟨hxT, hx⟩
  simp only [bundleChristoffelMap, Bundle.Trivialization.continuousLinearMap_apply,
    ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (R := 𝕜) (eT.continuousLinearMap (RingHom.id 𝕜) e) hxe]
  simp only [Bundle.Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply]

/-- A covariant derivative on `V` differentiates the section with constant coordinates `v` in `e`,
along the tangent vector with coordinates `u` in `eT`, by `bundleChristoffelMap`. -/

theorem covariantDerivative_symm_apply_symm_bundle
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (hx : x ∈ e.baseSet) (hxT : x ∈ eT.baseSet)
    (v : F) (u : E) :
    cov (fun y ↦ e.symm y v) x (eT.symm x u) =
      e.symm x (bundleChristoffelMap b eT hcov x v u) := by
  rw [covariantDerivative_symm_eq_christoffelForm b hcov hx, bundleChristoffelMap_apply b eT hcov]
  simp only [e.symmL_apply hx, eT.symmL_apply hxT,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e hx]
  exact (e.symm_apply_apply_mk hx _).symm

end BundleChristoffelMap

end GeneralFibre

section TangentBundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {ι : Type*} (b : Basis ι 𝕜 E)
  {e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)} [MemTrivializationAtlas e]
  {x : M}
  {cov : (Π x : M, TangentSpace I x) → (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}

variable (I) in
/-- The Christoffel symbols of a covariant derivative on the tangent bundle, in the local frame
induced by a trivialization `e` and a basis `b` of the model space: `christoffelSymbol I b e cov
i j k x` is the `k`-th coefficient of `∇_{eᵢ} eⱼ` at `x`. Outside `e.baseSet` it carries a junk
value. -/

def christoffelSymbol (b : Basis ι 𝕜 E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (cov : (Π x : M, TangentSpace I x) → (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x))
    (i j k : ι) (x : M) : 𝕜 :=
  e.localFrameCoeff I b k x (cov (e.localFrame b j) x (e.localFrame b i x))

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- The defining formula for the Christoffel symbols. -/

@[simp]

theorem christoffelSymbol_apply (i j k : ι) :
    christoffelSymbol I b e cov i j k x =
      e.localFrameCoeff I b k x (cov (e.localFrame b j) x (e.localFrame b i x)) :=
  (rfl)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- The Christoffel symbols expand the covariant derivative of a frame section along a frame
direction back in the frame. -/

theorem covariantDerivative_localFrame_eq_sum_christoffelSymbol [Fintype ι] (i j : ι) :
    cov (e.localFrame b j) x (e.localFrame b i x) =
      ∑ k, christoffelSymbol I b e cov i j k x • e.localFrame b k x := by
  by_cases hx : x ∈ e.baseSet
  swap
  · simp [Trivialization.localFrame_apply_of_notMem _ _ hx]
  have hexp : extend E (cov (e.localFrame b j) x (e.localFrame b i x)) x =
      ∑ k, e.localFrameCoeff I b k x
          (extend E (cov (e.localFrame b j) x (e.localFrame b i x)) x) • e.localFrame b k x :=
    e.eq_sum_localFrameCoeff_smul hx
  rw [extend_apply_self] at hexp
  exact hexp

/-- The Christoffel form transported through the tangent-bundle trivialization to a
model-space-valued continuous bilinear map. -/

def christoffelMap [Fintype ι] (hcov : IsCovariantDerivativeOn E cov e.baseSet) (x : M) :
    E →L[𝕜] E →L[𝕜] E :=
  bundleChristoffelMap b e hcov x

/-- The model-space Christoffel map is the Christoffel form read in the trivialization: it acts
on the coordinates of a fibre vector and of a tangent direction and returns the coordinates of
the value of the Christoffel form on them. -/

theorem christoffelMap_apply [Fintype ι] (hcov : IsCovariantDerivativeOn E cov e.baseSet)
    (v w : E) :
    christoffelMap b hcov x v w =
      e.continuousLinearMapAt 𝕜 x
        (christoffelForm b hcov x (e.symmL 𝕜 x v) (e.symmL 𝕜 x w)) :=
  bundleChristoffelMap_apply b e hcov v w

/-- A covariant derivative on the tangent bundle differentiates the vector field with constant
coordinates `v` in the trivialization `e`, in the direction with coordinates `u`, by the Christoffel
map: the result has coordinates `christoffelMap b hcov x v u`. -/

theorem covariantDerivative_symm_apply_symm [Fintype ι]
    (hcov : IsCovariantDerivativeOn E cov e.baseSet) (hx : x ∈ e.baseSet) (v u : E) :
    cov (fun y ↦ e.symm y v) x (e.symm x u) = e.symm x (christoffelMap b hcov x v u) :=
  covariantDerivative_symm_apply_symm_bundle b e hcov hx hx v u

variable {σ : Π x : M, TangentSpace I x}

/-- The frame components of the Christoffel form are the Christoffel symbols. -/

theorem christoffelForm_localFrame_apply [Fintype ι]
    (hcov : IsCovariantDerivativeOn E cov e.baseSet) (i j : ι) :
    christoffelForm b hcov x (e.localFrame b j x) (e.localFrame b i x) =
      ∑ k, christoffelSymbol I b e cov i j k x • e.localFrame b k x := by
  classical
  by_cases hx : x ∈ e.baseSet
  swap
  · simp [Trivialization.localFrame_apply_of_notMem _ _ hx]
  rw [christoffelForm_apply b hcov hx]
  have hcollapse : ∑ l, e.localFrameCoeff I b l x (e.localFrame b j x) • cov (e.localFrame b l) x
      = cov (e.localFrame b j) x := by
    simp [localFrameCoeff_localFrame b hx]
  rw [hcollapse]
  exact covariantDerivative_localFrame_eq_sum_christoffelSymbol b i j

/-- The basis coefficients of the model-space Christoffel map are the scalar Christoffel
symbols. -/

@[simp]

theorem christoffelMap_apply_basis [Fintype ι]
    (hcov : IsCovariantDerivativeOn E cov e.baseSet) (hx : x ∈ e.baseSet) (i j : ι) :
    christoffelMap b hcov x (b j) (b i) =
      ∑ k, christoffelSymbol I b e cov i j k x • b k := by
  classical
  rw [christoffelMap_apply b hcov, symmL_basis_eq_localFrame b hx j,
    symmL_basis_eq_localFrame b hx i,
    christoffelForm_localFrame_apply b hcov i j]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, continuousLinearMapAt_localFrame b hx k]

end TangentBundle

end Manifold

end
end

/-! ## C. Torsion-free covariant derivatives -/

public section

open Bundle VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A covariant derivative on the tangent bundle is torsion-free when it evaluates the Lie
bracket of differentiable vector fields as the difference of their two covariant derivatives. -/

def IsTorsionFree
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x

/-- The pointwise characterization of a torsion-free covariant derivative. -/

theorem isTorsionFree_iff
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsTorsionFree ↔ ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x := Iff.rfl

section TorsionFree

variable [CompleteSpace E]
  {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  [cov.ContMDiffCovariantDerivative ∞]

end TorsionFree

variable [CompleteSpace 𝕜] [CompleteSpace E] [FiniteDimensional 𝕜 E] [IsManifold I 2 M]

end CovariantDerivative

end

/-! ## D. Christoffel symbols in a coordinate frame -/

public section

open Bundle Manifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {x : M}
  [IsManifold I (minSmoothness 𝕜 2) M]

section Christoffel

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- A torsion-free connection differentiates the coordinate frame symmetrically. In the chart
at `x₀` it satisfies `∇_{∂ᵢ} ∂ⱼ = ∇_{∂ⱼ} ∂ᵢ`. -/

theorem covariantDerivative_localFrame_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j : ι) :
    cov ((trivializationAt E (TangentSpace I) x₀).localFrame b j) x
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) =
      cov ((trivializationAt E (TangentSpace I) x₀).localFrame b i) x
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j x) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hframe (l : ι) :
      MDiffAt (T% ((trivializationAt E (TangentSpace I) x₀).localFrame b l)) x :=
    (contMDiffAt_localFrame_of_mem 1 _ b l hbase).mdifferentiableAt one_ne_zero
  have h := (CovariantDerivative.isTorsionFree_iff cov).mp ht (hframe i) (hframe j)
  rwa [mlieBracket_localFrame_trivializationAt b x₀ hx i j, sub_eq_zero] at h

/-- The Christoffel symbols of a torsion-free connection are symmetric in their lower indices,
`Γᵏᵢⱼ = Γᵏⱼᵢ` in the frame of the canonical tangent-bundle trivialization at `x₀`. -/

theorem christoffelSymbol_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j k : ι) :
    christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x =
      christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov j i k x := by
  rw [christoffelSymbol_apply, christoffelSymbol_apply,
    covariantDerivative_localFrame_comm ht b x₀ hx i j]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [Fintype ι]

omit [CompleteSpace E] in
/-- The Christoffel map of a torsion-free connection is symmetric. Read in the canonical
tangent-bundle trivialization at `x₀`, the model-space Christoffel map of a torsion-free covariant
derivative is a symmetric bilinear map. -/

theorem christoffelMap_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (v w : E) :
    christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v w =
      christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x w v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  -- A continuous bilinear map is determined by its values on a pair of basis vectors.
  have hsymm : christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x =
      (christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x).flip := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe]
    refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply]
    rw [christoffelMap_apply_basis b _ hbase i j, christoffelMap_apply_basis b _ hbase j i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [christoffelSymbol_comm ht b x₀ hx i j k]
  conv_lhs => rw [hsymm]
  rw [ContinuousLinearMap.flip_apply]

end Christoffel

end Manifold

end
end
