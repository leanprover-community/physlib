/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.ExtDeriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Bundle
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Trivialization
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension

/-!

# Smooth pullback of differential forms

Pullback of smooth differential forms along smooth maps and its compatibility with the exterior
derivative.

## i. Overview

A `C^(n+1)` map pulls a `C^n` differential form back to a `C^n` form. The statement within a set
uses derivatives within the source set, so it applies at boundary and corner points. No
invertibility, finite dimensionality or completeness is required. Pullback along a smooth map is
a linear map `SmoothForm.mpullback` on smooth forms. It reverses composition and is inverted by
the inverse of a diffeomorphism.

Pullback by a `C²` map commutes with the exterior derivative of a `C¹` form. This is the cochain
map property behind de Rham cohomology. In particular pullback preserves closed forms.

## ii. Key results

- `ContMDiffWithinAt.mpullbackWithin_form` : a `C^m` form pulls back to a `C^m` form along a
  `C^n` map with `m + 1 ≤ n`.
- `IsSmoothBundleForm.mpullback` : smooth maps pull smooth forms back to smooth forms.
- `SmoothForm.mpullback` : pullback along a smooth map as a linear map on smooth forms.
- `SmoothForm.mpullback_comp` : pullback reverses composition of smooth maps.
- `SmoothForm.mpullback_symm_eq_of_mpullback_eq` : the inverse of a diffeomorphism undoes its
  pullback.
- `mpullback_mextDeriv` : pullback by a `C²` map commutes with the exterior derivative.
- `SmoothForm.mextDerivₗ_mpullback` : the bundled exterior derivative commutes with smooth
  pullback.

## iii. Table of contents

- A. Smooth pullback of differential forms
- B. Naturality of the manifold exterior derivative

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth` and
  `TauCeti.Geometry.Manifold.DifferentialForm.Naturality`.

-/

/-! ## A. Smooth pullback of differential forms -/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {k : ℕ} {m n : WithTop ℕ∞} {f : M → M'} {s : Set M} {t : Set M'} {x : M}
  {ω : RoughForm I' M' F k}

/-- Read with the coefficient trivialization of `V'` at `f x` and the tangent trivializations at
`x` and `f x`, a bundle-valued pullback is the form's coordinates precomposed with the
coordinates of `mfderivWithin`. The target tangent trivialization must be valid at `f y`. -/
theorem inCoordinates_bundleMpullbackWithin
    {V' : M' → Type*} [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
    [∀ y, TopologicalSpace (V' y)] [TopologicalSpace (TotalSpace F V')]
    [FiberBundle F V'] [VectorBundle ℝ F V']
    (ω : RoughBundleForm I' M' V' k) (f : M → M') (s : Set M) (x y : M)
    (hyT : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y (f x) (f y)
      (bundleMpullbackWithin I I' f s ω y) =
      (ContinuousAlternatingMap.inCoordinates E' F (f x) (f y) (f x) (f y)
        (ω (f y))).compContinuousLinearMap
        (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x y) := by
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E') (F₃ := F) (x₀ := x) (z₀ := f x)
    (ω (f y)) (mfderivWithin I I' f s y) hyT
  have hb : bundleMpullbackWithin I I' f s ω y =
      (ω (f y)).compContinuousLinearMap (mfderivWithin I I' f s y) := by
    ext v
    simp only [bundleMpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  rw [hb, inTangentCoordinates]
  exact h

namespace RoughForm

/-- In fibre coordinates, pullback precomposes the form's coordinates with the derivative's
coordinates. The target tangent trivialization must be valid at `f y`. -/
theorem inCoordinates_mpullbackWithin (ω : RoughForm I' M' F k) (f : M → M')
    (s : Set M) (x y : M)
    (hy : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y x y (mpullbackWithin I I' f s ω y) =
      (ContinuousAlternatingMap.inCoordinates E' F (f x) (f y) (f x) (f y)
        (ω (f y))).compContinuousLinearMap
          (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x y) := by
  have h := inCoordinates_bundleMpullbackWithin (I := I) (I' := I') (F := F)
    (V' := Trivial M' F) ω f s x y hy
  ext v
  simpa only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x),
    Bundle.Trivial.eq_trivialization M' F (trivializationAt F (Trivial M' F) (f x)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
    ContinuousLinearMap.id_apply, inTangentCoordinates, id_eq, mpullbackWithin_apply,
    bundleMpullbackWithin_apply] using congrArg (fun a ↦ a v) h

end RoughForm

/-- A form of regularity `C^m` pulls back to a `C^m` section along a `C^n` map when `m + 1 ≤ n`.
The derivative defining pullback is taken within the unique-differentiability set `s`. -/
theorem _root_.ContMDiffWithinAt.mpullbackWithin_form
    (hω : ContMDiffWithinAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) t (f x))
    (hf : ContMDiffWithinAt I I' n f s x) (hmn : m + 1 ≤ n)
    (hst : MapsTo f s t) (hx : x ∈ s) (hs : UniqueMDiffOn I s) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullbackWithin I I' f s ω y)) s x := by
  have hfm : ContMDiffWithinAt I I' m f s x :=
    hf.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)
  have hcoeff := (contMDiffWithinAt_continuousAlternatingMap_bundle _).mp hω |>.2
  have hc := hcoeff.comp x hfm hst
  have hd := hf.mfderivWithin_const hmn hx hs
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E') (G := F) (ι := Fin k) m
  have hp := (hpre.comp_contMDiffWithinAt hd).clm_apply hc
  apply (contMDiffWithinAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffWithinAt_id, hp.congr_of_eventuallyEq_of_mem ?_ hx⟩
  have hmem : f ⁻¹' (trivializationAt E' (TangentSpace I') (f x)).baseSet ∈ 𝓝[s] x :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt E' (TangentSpace I') (f x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f x)))
  filter_upwards [hmem] with y hy
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    using ω.inCoordinates_mpullbackWithin (I := I) f s x y hy

/-- Pointwise regularity of the pullback of a form. -/
theorem _root_.ContMDiffAt.mpullback_form
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x))
    (hf : ContMDiffAt I I' n f x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullback I I' f ω y)) x := by
  simpa only [mpullbackWithin_univ, contMDiffWithinAt_univ] using
    ContMDiffWithinAt.mpullbackWithin_form (s := univ) (t := univ)
      hω.contMDiffWithinAt hf.contMDiffWithinAt hmn (mapsTo_univ _ _) (mem_univ x)
      uniqueMDiffOn_univ

/-- Pullback of a fixed-coefficient `C^m` form along a `C^n` map is `C^m` for `m + 1 ≤ n`.
In particular, smooth maps pull smooth forms back to smooth forms. -/
theorem IsSmoothBundleForm.mpullback
    (hω : IsSmoothBundleForm I' F (Trivial M' F) m ω)
    (hf : ContMDiff I I' n f) (hmn : m + 1 ≤ n) :
    IsSmoothBundleForm I F (Trivial M F) m (mpullback I I' f ω) := by
  rw [isSmoothBundleForm_def] at hω ⊢
  exact fun x ↦ (hω (f x)).mpullback_form (hf x) hmn

namespace SmoothForm

open scoped ContDiff

/-- Pullback along a smooth map, as a linear map on smooth fixed-coefficient forms. -/
def mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) :
    SmoothForm I' M' F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨_root_.mpullback (F := F) I I' f φ.1,
    mem_smoothBundleForms.mpr (φ.isSmoothBundleForm.mpullback hf (by simp))⟩
  map_add' φ ψ := Subtype.ext (_root_.mpullback_add (F := F) f φ.1 ψ.1)
  map_smul' c φ := Subtype.ext (_root_.mpullback_smul (F := F) f c φ.1)

/-- The underlying rough form of smooth pullback is rough pullback. -/
@[simp]
theorem coe_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' F k) :
    (mpullback f hf φ).1 = _root_.mpullback (F := F) I I' f φ.1 := (rfl)

/-- Evaluation of smooth pullback on tangent vectors. Simplification also obtains this from
`coe_mpullback` and the rough pullback's application law. -/
theorem mpullback_apply (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F k) (x : M) (v : Fin k → TangentSpace I x) :
    (mpullback f hf φ).1 x v = φ.1 (f x) (fun i ↦ mfderiv I I' f x (v i)) := by
  rw [coe_mpullback, _root_.mpullback_apply]

/-- Evaluation of the smooth pullback of a two-form on a pair of tangent vectors. -/
theorem eval₂_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 2) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂
        (mpullback f hf φ) x v w =
      SmoothBundleForm.eval₂
        φ
        (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  rw [mpullback_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Pullback by the identity is the identity linear map. -/
@[simp]
theorem mpullback_id :
    mpullback (I := I) (I' := I) (M := M) (F := F) (k := k) id contMDiff_id = LinearMap.id := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.id_apply, _root_.mpullback_id]

variable {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] [TopologicalSpace M''] [ChartedSpace H'' M'']
  {I'' : ModelWithCorners ℝ E'' H''} [IsManifold I'' 1 M'']

/-- Pullback reverses composition of smooth maps. -/
theorem mpullback_comp (f : M → M') (g : M' → M'')
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g) :
    mpullback (F := F) (k := k) (g ∘ f) (hg.comp hf) =
      (mpullback f hf).comp (mpullback g hg) := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.comp_apply]
  exact _root_.mpullback_comp (F := F)
    (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) φ.1

/-- Pulling a form back along `g` and then along `f` is pulling it back along `g ∘ f`. -/
theorem mpullback_mpullback (f : M → M') (g : M' → M'') (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) (β : SmoothForm I'' M'' F k) :
    mpullback f hf (mpullback g hg β) = mpullback (g ∘ f) (hg.comp hf) β :=
  (LinearMap.congr_fun (mpullback_comp f g hf hg) β).symm

variable {E''' H''' M''' : Type*} [NormedAddCommGroup E'''] [NormedSpace ℝ E''']
  [TopologicalSpace H'''] [TopologicalSpace M'''] [ChartedSpace H''' M''']
  {I''' : ModelWithCorners ℝ E''' H'''} [IsManifold I''' 1 M''']

/-- If a diffeomorphism `φ` pulls `β` back to `α`, then its inverse pulls `α` back to `β`. -/
theorem mpullback_symm_eq_of_mpullback_eq {φ : M ≃ₘ⟮I, I'⟯ M'} {α : SmoothForm I M F k}
    {β : SmoothForm I' M' F k} (h : mpullback φ φ.contMDiff β = α) :
    mpullback φ.symm φ.symm.contMDiff α = β := by
  rw [← h, mpullback_mpullback]
  have hid : ⇑φ ∘ ⇑φ.symm = id := funext φ.apply_symm_apply
  simp only [hid, mpullback_id, LinearMap.id_apply]

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ}

end SmoothForm

end
end

/-! ## B. Naturality of the manifold exterior derivative -/

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

variable [IsManifold I 2 M] [IsManifold I' 2 M']

private theorem inChartAt_mpullback_eventuallyEq {f : M → M'} (x : M)
    (hf : ContMDiffAt I I' 1 f x) (φ : RoughForm I' M' F k) :
    (mpullback I I' f φ).inChartAt x =ᶠ[𝓝[range I] extChartAt I x x]
      fun z ↦ (φ.inChartAt (f x) (writtenInExtChartAt I I' x f z)).compContinuousLinearMap
        (fderivWithin ℝ (writtenInExtChartAt I I' x f) (range I) z) := by
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (extChartAt I' (f x)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (f x))
  have h := hsrc.and ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf)
  rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at h
  filter_upwards [extChartAt_target_mem_nhdsWithin x, h] with z hz hz'
  exact RoughForm.inChartAt_mpullback_eq_compContinuousLinearMap φ x (f x) hz
    (hz'.2.mdifferentiableAt (by norm_num)) hz'.1

/-- At a point, pullback commutes with the exterior derivative. -/
theorem mpullback_mextDeriv_at {f : M → M'} (hf : ContMDiffAt I I' 2 f x)
    {φ : RoughForm I' M' F k}
    (hφ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (φ y)) (f x)) :
    mpullback I I' f (mextDeriv φ) x = mextDeriv (mpullback I I' f φ) x := by
  let e := extChartAt I x
  let e' := extChartAt I' (f x)
  let z := e x
  let g := writtenInExtChartAt I I' x f
  have hex : e.symm z = x := by
    simpa only [e, z] using extChartAt_to_inv (I := I) x
  have hz : z ∈ e.target := by
    simpa only [e, z] using mem_extChartAt_target (I := I) x
  have hzrange : z ∈ range I := extChartAt_target_subset_range x hz
  have hgz : g z = e' (f x) := by
    simp only [g, z, e, e', writtenInExtChartAt, Function.comp_apply,
      extChartAt_to_inv]
  have hφcoord : DifferentiableWithinAt ℝ (φ.inChartAt (f x)) (range I') (e' (f x)) := by
    have h := φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt hφ
    simpa only [e'] using h.differentiableWithinAt (by norm_num)
  have hg : ContDiffWithinAt ℝ 2 g (range I) z := by
    simpa only [g, z, e, writtenInExtChartAt] using (contMDiffAt_iff.mp hf).2
  have htarget : (f ∘ e.symm) ⁻¹' e'.source ∈ 𝓝[range I] z := by
    have hfc : ContinuousAt f (e.symm z) := by
      simpa only [hex] using hf.continuousAt
    apply (hfc.comp_continuousWithinAt
      (mdifferentiableWithinAt_extChartAt_symm hz).continuousWithinAt).preimage_mem_nhdsWithin
    simpa only [Function.comp_apply, hex] using
      extChartAt_source_mem_nhds (I := I') (f x)
  have hmaps : g ⁻¹' range I' ∈ 𝓝[range I] z := by
    apply mem_of_superset htarget
    intro w hw
    exact extChartAt_target_subset_range (I := I') (f x) (e'.map_source hw)
  have hflat := extDerivWithin_pullback_of_preimage_mem_nhdsWithin
    (f := g) (s := range I) (t := range I') (x := z)
    (hgz.symm ▸ hφcoord) hg (by norm_num) I.uniqueDiffOn
    (I.range_subset_closure_interior hzrange) hzrange hmaps
  rw [hgz] at hflat
  have hpull := inChartAt_mpullback_eventuallyEq x (hf.of_le one_le_two) φ
  have hpullderiv := hpull.extDerivWithin_eq (hpull.self_of_nhdsWithin hzrange)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [mpullback_apply, mextDeriv_def, mextDeriv_def]
  rw [(hf.mdifferentiableAt (by norm_num)).mfderiv_abuse]
  rw [hpullderiv, hflat]
  rfl

/-- Pullback by a `C²` map commutes with the exterior derivative of a `C¹` form. -/
theorem mpullback_mextDeriv {f : M → M'} (hf : ContMDiff I I' 2 f)
    {φ : RoughForm I' M' F k}
    (hφ : IsSmoothBundleForm (I := I') (F := F) (V := Trivial M' F) 1 φ) :
    mpullback I I' f (mextDeriv φ) = mextDeriv (mpullback I I' f φ) := by
  funext x
  exact mpullback_mextDeriv_at hf.contMDiffAt
    ((isSmoothBundleForm_def 1 φ).mp hφ).contMDiffAt

namespace SmoothForm

/-- The bundled exterior derivative commutes with smooth pullback. -/
theorem mextDerivₗ_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (φ : SmoothForm I' M' F k) :
    mextDerivₗ I k (mpullback f hf φ) =
      mpullback f hf (mextDerivₗ I' k φ) := by
  apply Subtype.ext
  rw [coe_mpullback, mextDerivₗ_apply, mextDerivₗ_apply]
  rw [coe_mpullback]
  have hφ : IsSmoothBundleForm (I := I') (F := F) (V := Trivial M' F) 1 φ.1 :=
    (isSmoothBundleForm_def 1 φ.1).mpr (φ.contMDiff.of_le (by simp))
  exact (mpullback_mextDeriv (hf.of_le (by simp)) hφ).symm

end SmoothForm

end

end
