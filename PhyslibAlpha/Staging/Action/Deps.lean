/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import PhyslibAlpha.Staging.Action.Lift
public import PhyslibAlpha.Staging.Action.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.Variation
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ParametricIntegral
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ParametricFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve

@[expose] public section

open scoped ContDiff Manifold Topology

noncomputable section

/-! ### From `Analysis.Calculus.ContDiff.Differentiable` -/

section

open scoped ContDiff Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {x : E}

/-- The derivative of a function of one variable that is `C^n` at `x`, with `n ≠ 0`, is continuous
at `x`. -/
theorem ContDiffAt.continuousAt_deriv {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) :
    ContinuousAt (deriv f) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hf.continuousAt_fderiv hn).clm_apply (continuousAt_const (y := (1 : 𝕜)))



end

/-! ### From `Analysis.Normed.Operator.LinearIsometryEquiv.Prod` -/

section

namespace LinearIsometryEquiv

section ProdCongr

variable {𝕜 E F E' F' : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F']
  [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 E'] [Module 𝕜 F']

end ProdCongr

section NegFst

variable (R E F : Type*) [Semiring R] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F]

/-- The reflection `(x, y) ↦ (-x, y)` of `E × F`, negating the first coordinate, as a linear
isometry equivalence. -/
def negFst : E × F ≃ₗᵢ[R] E × F where
  toLinearEquiv := (LinearEquiv.neg R).prodCongr (LinearEquiv.refl R F)
  norm_map' z := by simp [Prod.norm_def]

end NegFst

end LinearIsometryEquiv

end

/-! ### From `Analysis.Calculus.FDeriv.Prod` -/

section


variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {φ : E → G} {ψ : F → G} {φ' : E →L[𝕜] G} {ψ' : F →L[𝕜] G} {a : E} {b : F}

section CoordinateLines

variable {u : 𝕜 × F → G}

/-- Where `u` is differentiable, its partial derivative in the first variable is its derivative
applied to `(1, 0)`. -/
theorem hasDerivAt_slice_left {s : 𝕜} {b : F} (hu : DifferentiableAt 𝕜 u (s, b)) :
    HasDerivAt (fun s ↦ u (s, b)) (fderiv 𝕜 u (s, b) (1, 0)) s :=
  hu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left s b)

/-- Where `u` is differentiable, its derivative applied to `(1, 0)` is its partial derivative in
the first variable. -/
theorem fderiv_apply_mk_one_zero {z : 𝕜 × F} (hu : DifferentiableAt 𝕜 u z) :
    fderiv 𝕜 u z (1, 0) = deriv (fun s ↦ u (s, z.2)) z.1 :=
  (hasDerivAt_slice_left (s := z.1) (b := z.2) hu).deriv.symm

end CoordinateLines

/-- Near `a`, the partial derivative `(f s)'(t)` in the scalar second variable of a family `f`
whose uncurried form is `C¹` at `(a, t)` is the derivative of `uncurry f` at `(s, t)` applied to
`(0, 1)`. -/
theorem eventually_deriv_eq_fderiv_slice {f : E → 𝕜 → G} {a : E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 1 (Function.uncurry f) (a, t)) :
    (fun s ↦ deriv (f s) t) =ᶠ[nhds a] fun s ↦ fderiv 𝕜 (Function.uncurry f) (s, t) (0, 1) := by
  have hdiff : ∀ᶠ s in nhds a, DifferentiableAt 𝕜 (Function.uncurry f) (s, t) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := a)).preimage_mem_nhds
      ((hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero)
  exact hdiff.mono fun s hs ↦ (hasDerivAt_slice_right hs).deriv

section ConstantAlongLines

variable [IsRCLikeNormedField 𝕜]

end ConstantAlongLines

section FstClmApplySnd

open Set

variable {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

end FstClmApplySnd

section LineMap

end LineMap

section Reflection

open LinearIsometryEquiv (negFst)

variable {u : E × F → G}

end Reflection


section Slice

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end Slice

end

/-! ### From `Analysis.Calculus.ParametricFDeriv` -/

section

section

open Filter ContinuousLinearMap

open scoped ContDiff Topology

variable {𝕜 E F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end

section Spatial

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

end Spatial


section SpatialRegularity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

end SpatialRegularity

/-- For a function `u` of a scalar parameter and a spatial variable, the derivative of the
parameter curve `s ↦ u s x` is the derivative of `uncurry u` in the direction `(1, 0)`. This is
`hasDerivAt_parameterCurve` for `uncurry u`, with the parameter velocity unfolded. -/
theorem hasDerivAt_parameterCurve_uncurry {u : 𝕜 → E → F'} {t : 𝕜} {x : E}
    (hu : DifferentiableAt 𝕜 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ u s x) (fderiv 𝕜 (Function.uncurry u) (t, x) (1, 0)) t := by
  simpa only [Function.uncurry_apply_pair, timeFDeriv_apply] using hasDerivAt_parameterCurve hu


namespace ContDiffAt

end ContDiffAt



end

end

/-! ### From `Analysis.SpecialFunctions.SmoothTransition` -/

section

section

open Filter Set MeasureTheory

open scoped ContDiff ENNReal NNReal Topology Nat

namespace expNegInvGlue

end expNegInvGlue



namespace Real.smoothTransition

end Real.smoothTransition


/-- A smooth nonincreasing step down from a value `v ≥ 0` to `0`: for `a < b` there is a smooth
antitone function `μ ≥ 0` equal to `v` on `(-∞, a]` and to `0` on `[b, ∞)`. When `v > 0` it is
positive on `(-∞, b)`, so `b` is exactly where it reaches `0`. -/
theorem exists_contDiff_antitone_cutoff {a b v : ℝ} (hab : a < b) (hv : 0 ≤ v) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ Antitone μ ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, b ≤ r → μ r = 0) ∧
      (∀ r ≤ a, μ r = v) ∧ (0 < v → ∀ r < b, 0 < μ r) := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun r ↦ v * (1 - Real.smoothTransition ((r - a) / (b - a))),
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))),
    fun r s hrs ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hba.le)) _) hv,
    fun r ↦ mul_nonneg hv (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun hv r hr ↦ ?_⟩
  · have h : 1 ≤ (r - a) / (b - a) := (one_le_div hba).2 (by linarith)
    simp only [Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]
  · have h : (r - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp only [Real.smoothTransition.zero_of_nonpos h, sub_zero, mul_one]
  · have h : (r - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith)
    exact mul_pos hv (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one h))



section CutMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end CutMap


end

end

/-! ### From `Geometry.Manifold.ContMDiff.Atlas` -/

section

open scoped ContDiff Manifold Topology


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

section ProdMap

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

end ProdMap

section CompSymm

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

end CompSymm


namespace Homeomorph

section LiftCodTransitionSmooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end LiftCodTransitionSmooth

end Homeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] {e : OpenPartialHomeomorph M H}

end OpenPartialHomeomorph

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {n : ℕ∞ω} {e : OpenPartialHomeomorph M H} {f : P × M → F} {p : P} {x : M}

end Family

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω}

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  [IsManifold 𝓘(𝕜, E) n M]

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end OpenPartialHomeomorph


open TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

open Set Filter

open scoped Topology

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map from a normed space into a `C^n` manifold which is `C^n` at `t` is `C^n` at `t` when read
in any extended chart whose source contains its value at `t`. -/
theorem _root_.ContMDiffAt.contDiffAt_extChartAt_comp [IsManifold I n M] {f : E' → M} {t : E'}
    {a : M} (hf : ContMDiffAt 𝓘(𝕜, E') I n f t) (hsrc : f t ∈ (extChartAt I a).source) :
    ContDiffAt 𝕜 n (extChartAt I a ∘ f) t :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp t hf)


end

/-! ### From `Geometry.Manifold.ContMDiff.Prod` -/

section

open Set Filter

open scoped ContDiff Manifold Topology

variable {𝕜 E₁ E₂ E' H' M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞} {f : E₁ × E₂ → M} {s : Set (E₁ × E₂)}

section Slices

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

end Slices

/-- A family `F` of maps which is jointly `C^n`, `n ≠ 0`, at `(x, y)` has its slice `F x`
differentiable at `y`. -/
theorem ContMDiffAt.mdifferentiableAt_slice_right {F : E₁ → E₂ → M} {x : E₁} {y : E₂}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) (hn : n ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, E₂) I' (F x) y :=
  (hF.comp y (contDiff_prodMk_right x).contMDiff.contMDiffAt).mdifferentiableAt hn


section NestedProd

variable {E₃ H₃ N₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
  {J₃ : ModelWithCorners 𝕜 E₃ H₃} [TopologicalSpace N₃] [ChartedSpace H₃ N₃]
  {g : (E₁ × E₂) × N₃ → M} {t : Set ((E₁ × E₂) × N₃)}

end NestedProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H' (X × Y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- If a family `F : E₁ → E₂ → M` is jointly `C^n` at `z₀` with `n ≠ 0`, and `F z₀.1 z₀.2` lies in
the source of an extended chart, then for every `z` near `z₀` the slice `F z.1` is differentiable
at `z.2` and `F z.1 z.2` lies in that source. -/
theorem eventually_mdifferentiableAt_mem_extChartAt_source [IsManifold I' 1 M]
    {F : E₁ → E₂ → M} {z₀ : E₁ × E₂} {x₀ : M}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) z₀) (hn : n ≠ 0)
    (hsrc : F z₀.1 z₀.2 ∈ (extChartAt I' x₀).source) :
    ∀ᶠ z in 𝓝 z₀,
      MDifferentiableAt 𝓘(𝕜, E₂) I' (F z.1) z.2 ∧ F z.1 z.2 ∈ (extChartAt I' x₀).source := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (hF.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)),
    hF.continuousAt.eventually (extChartAt_source_mem_nhds' hsrc)] with z hz hz'
  exact ⟨hz.mdifferentiableAt_slice_right one_ne_zero, hz'⟩

section RealCoords

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end RealCoords


end

/-! ### From `Geometry.Manifold.MFDeriv.Chart.Preferred` -/

section

open Set

open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

namespace Manifold

end Manifold



section MaximalAtlasExtend

open scoped ContDiff

end MaximalAtlasExtend

section Boundaryless

variable [I.Boundaryless]

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}


/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in a chart of the `C^n` maximal atlas containing `x` is `C^n` at the chart
image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extend_symm {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔ ContDiffAt 𝕜 n (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]


/-- On a boundaryless `C^n` manifold, a map into a normed space which is `C^n` at the preimage
`(extChartAt I x).symm w` of a point `w` of the chart target, read in the extended chart at `x`, is
`C^n` at `w`, not only at the chart image of `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target {n : WithTop ℕ∞}
    [IsManifold I n M] {w : E} (hf : ContMDiffAt I 𝓘(𝕜, F) n f ((extChartAt I x).symm w))
    (hw : w ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) w := by
  have hsrc := extChartAt_source I x ▸ (extChartAt I x).map_target hw
  have h := (contMDiffAt_iff_contDiffAt_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas x) hsrc).1 hf
  rwa [← extChartAt, (extChartAt I x).right_inv hw] at h



end NormedTarget

end Boundaryless

end NontriviallyNormedField

end

/-! ### From `Geometry.Manifold.MFDeriv.Curve` -/

section

open scoped ContDiff Manifold Topology

section

namespace Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

end Manifold

namespace MDifferentiableAt

open Bundle Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {t : 𝕜}

/-- The manifold chain rule for the velocity of a curve. If `g` is a curve through a normed
space with velocity `w`, then the velocity of `f ∘ g` is the manifold differential of `f`
applied to `w`. -/
theorem curveVelocity_comp_mfderiv {f : F → M} {g : 𝕜 → F} {w : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f (g t)) (hg : HasDerivAt g w t) :
    curveVelocity I (f ∘ g) t = mfderiv 𝓘(𝕜, F) I f (g t) w := by
  simpa only [curveVelocityWithin_univ, curveVelocity_eq_deriv, hg.deriv] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ
      hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt

end MDifferentiableAt

namespace Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

section Surface

variable {u : 𝕜}

/-- The velocity of a curve in a family. The velocity of the curve `f u` of a
family `f : F → 𝕜 → M` is the differential of the uncurried family in the direction of the
curve parameter. -/
theorem curveVelocity_eq_mfderiv_snd {f : F → 𝕜 → M} {u : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (f u) t =
      mfderiv 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t) ((0 : F), (1 : 𝕜)) :=
  hf.curveVelocity_comp_mfderiv (g := fun r : 𝕜 ↦ (u, r))
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

end Surface

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : 𝕜 → M → N}

end Family

section Variation

variable {F : 𝕜 → 𝕜 → M}

end Variation

end Manifold

namespace Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N} {p : N} {a t : ℝ}

end Manifold

end

namespace HasMFDerivWithinAt

open Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

end HasMFDerivWithinAt

namespace HasMFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : 𝕜}

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {c : 𝕜 → M × M'}
  {v : TangentSpace (I.prod I') (c t)}

end Prod

end HasMFDerivAt

namespace Manifold

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ExtChartAtSymm

variable [IsManifold I 1 M] {x : M}

end ExtChartAtSymm

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E}

section ProductVelocityWithin

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

end ProductVelocityWithin

end Manifold

namespace Manifold

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

end Manifold

end

/-! ### From `Geometry.Manifold.MFDeriv.Chart.Variation` -/

section

open Bundle Filter Metric Set

open scoped ContDiff Manifold Topology

section

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞} {γ : ℝ → M} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

/-- Near an interior parameter, a curve continuous there and passing through the source of an
extended chart stays in that source throughout some closed parameter ball contained in the interval
interior. -/
theorem exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b) (hγ : ContinuousAt γ t₀)
    (hsrc : γ t₀ ∈ (extChartAt I x₀).source) :
    ∃ δ > 0, closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I x₀).source := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds ht₀)
    (hγ.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) x₀).mem_nhds hsrc)))
  exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hsub⟩

open scoped Classical in
variable (I) in
/-- The variation of `γ` which, at the parameters of `J`, pushes `γ t` in the direction of the
coordinate vector `e` of the extended chart at `x₀`, with profile `φ`:
`(s, t) ↦ ψ⁻¹ (ψ (γ t) + (s φ(t)) • e)` for `ψ = extChartAt I x₀`.  Outside `J` it is `γ`. -/
def chartVariation (γ : ℝ → M) (x₀ : M) (J : Set ℝ) (φ : ℝ → ℝ) (e : E) (s t : ℝ) : M :=
  if t ∈ J then (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) else γ t

/-- At a parameter of `J`, the chart variation is given by the chart formula. -/
theorem chartVariation_of_mem {t : ℝ} (ht : t ∈ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t =
      (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) := by
  simp [chartVariation, ht]

/-- Outside `J`, the chart variation is `γ`. -/
@[simp]
theorem chartVariation_of_notMem {t : ℝ} (ht : t ∉ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t = γ t := by
  simp [chartVariation, ht]

/-- Where the displacement `s φ(t)` vanishes, the chart variation is `γ`. -/
theorem chartVariation_of_mul_eq_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    {s t : ℝ} (h : s * φ t = 0) : chartVariation I γ x₀ J φ e s t = γ t := by
  by_cases htJ : t ∈ J
  · rw [chartVariation_of_mem htJ, h, zero_smul, add_zero]
    exact (extChartAt I x₀).left_inv (hJ t htJ)
  · exact chartVariation_of_notMem htJ s

/-- The central curve of the chart variation is `γ`. -/
theorem chartVariation_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) :
    chartVariation I γ x₀ J φ e 0 = γ :=
  funext fun _ ↦ chartVariation_of_mul_eq_zero hJ (zero_mul _)

/-- Away from the support of its profile, a chart variation has the velocity of the central
curve. -/
theorem curveVelocityLift_chartVariation_of_notMem_tsupport
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) {s t : ℝ} (ht : t ∉ tsupport φ) :
    curveVelocityLift I (chartVariation I γ x₀ J φ e s) t = curveVelocityLift I γ t := by
  have hev : chartVariation I γ x₀ J φ e s =ᶠ[𝓝 t] γ :=
    (notMem_tsupport_iff_eventuallyEq.mp ht).mono fun r hr ↦
      chartVariation_of_mul_eq_zero hJ (by rw [hr, Pi.zero_apply, mul_zero])
  rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
  exact Filter.EventuallyEq.curveVelocityLiftWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, if a curve `γ` stays in the source of the extended chart `ψ`
at `x₀` along a compact set `K` of times, along which `ψ ∘ γ` is continuous, then for `s` near `0`
the displaced points `ψ (γ t) + (s φ(t)) • e` of a continuous profile `φ` stay in the chart target
along `K`. -/
theorem eventually_forall_add_smul_mem_extChartAt_target {K : Set ℝ} (hK : IsCompact K)
    (hq : ∀ t ∈ K, ContinuousAt (extChartAt I x₀ ∘ γ) t)
    (hsrc : ∀ t ∈ K, γ t ∈ (extChartAt I x₀).source) (hφ : Continuous φ) (e : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target :=
  hK.eventually_forall_of_forall_eventually fun t ht ↦ by
    have hcont :
        ContinuousAt (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e) (0, t) :=
      (ContinuousAt.comp (x := (0, t)) (hq t ht) continuousAt_snd).add
        ((continuousAt_fst.mul (hφ.continuousAt.comp continuousAt_snd)).smul continuousAt_const)
    refine hcont.preimage_mem_nhds ((isOpen_extChartAt_target (I := I) x₀).mem_nhds ?_)
    simp only [zero_mul, zero_smul, add_zero]
    exact (extChartAt I x₀).map_source (hsrc t ht)

/-- On a `C^n` manifold without boundary, the chart variation of a curve which is `C^n` at `t`,
for a `C^n` profile supported in the open set `J`, is `C^n` at `(s, t)` provided that, if `t ∈ J`,
the displaced point `ψ (γ t) + (s φ(t)) • e` lies in the chart target. -/
theorem contMDiffAt_chartVariation [IsManifold I n M] (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J)
    {s t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hT : t ∈ J → extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ chartVariation I γ x₀ J φ e z.1 z.2) (s, t) := by
  by_cases htJ : t ∈ J
  · -- near `(s, t)` the family is given by the chart formula
    have hc : ContDiffAt ℝ n (extChartAt I x₀ ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt' (by simpa using hJ t htJ)).comp t hγ)
    have hg : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e)
        (s, t) :=
      (hc.comp (s, t) contDiffAt_snd).add
        ((contDiffAt_fst.mul (hφ.contDiffAt.comp (s, t) contDiffAt_snd)).smul contDiffAt_const)
    have hmem := hT htJ
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x₀).symm
        (extChartAt I x₀ (γ t) + (s * φ t) • e) :=
      (contMDiffOn_extChartAt_symm x₀ _ hmem).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hmem)
    refine (hsymm.comp (s, t) (contMDiffAt_iff_contDiffAt.mpr hg)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hJo.mem_nhds htJ)] with z hz
    exact chartVariation_of_mem hz z.1
  · -- away from the support of `φ` the family is `γ`, which is `C^n` near `t`
    have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ htJ (hφJ h)
    refine (hγ.comp (s, t) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hev] with z hz
    exact chartVariation_of_mul_eq_zero hJ (by rw [hz, Pi.zero_apply, mul_zero])

variable [IsManifold I 1 M]

/-- The velocity of a chart variation in a tangent-bundle chart. At a time `t` where the
displaced point `ψ (γ t) + (s φ(t)) • e` lies in the target of the extended chart `ψ` at `w₀.proj`,
the velocity of the chart variation `F s` has, in the tangent-bundle chart at `w₀`, the
coordinates of the displaced chart curve `r ↦ ψ (γ r) + (s φ(r)) • e` and of its velocity. -/
theorem extChartAt_tangent_curveVelocityLift_chartVariation {w₀ : TangentBundle I M}
    (hJo : IsOpen J) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I w₀.proj).source) (hφ : ContDiff ℝ 1 φ)
    (hφJ : tsupport φ ⊆ J) {s t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hsrc : γ t ∈ (extChartAt I w₀.proj).source)
    (hT : extChartAt I w₀.proj (γ t) + (s * φ t) • e ∈ (extChartAt I w₀.proj).target) :
    extChartAt I.tangent w₀ (curveVelocityLift I (chartVariation I γ w₀.proj J φ e s) t) =
      (extChartAt I w₀.proj (γ t) + (s * φ t) • e,
        deriv (fun r ↦ extChartAt I w₀.proj (γ r) + (s * φ r) • e) t) := by
  set ψ := extChartAt I w₀.proj
  set Q : ℝ → E := fun r ↦ ψ (γ r) + (s * φ r) • e with hQ
  have hqd : DifferentiableAt ℝ (ψ ∘ γ) t :=
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp t hγ).differentiableAt
  have hQd : DifferentiableAt ℝ Q t :=
    hqd.add (((differentiableAt_const _).mul (hφ.differentiable one_ne_zero t)).smul_const e)
  by_cases htφ : t ∈ tsupport φ
  · -- Near `t` the curve `F s` is `ψ⁻¹ ∘ Q`, and `ψ ∘ ψ⁻¹ ∘ Q` is `Q`.
    have hFc : chartVariation I γ w₀.proj J φ e s =ᶠ[𝓝 t] ψ.symm ∘ Q :=
      eventually_of_mem (hJo.mem_nhds (hφJ htφ)) fun r hr ↦ chartVariation_of_mem hr s
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (ψ.symm ∘ Q) t :=
      ((mdifferentiableWithinAt_extChartAt_symm hT).mdifferentiableAt
        (by rw [I.range_eq_univ]; exact univ_mem)).comp t hQd.mdifferentiableAt
    have hψc : ψ ∘ (ψ.symm ∘ Q) =ᶠ[𝓝 t] Q :=
      eventually_of_mem (hQd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target (I := I) w₀.proj).mem_nhds hT)) fun r hr ↦ ψ.right_inv hr
    rw [← curveVelocityLiftWithin_univ, Filter.EventuallyEq.curveVelocityLiftWithin_eq
      (by rwa [nhdsWithin_univ]) hFc.self_of_nhds, curveVelocityLiftWithin_univ,
      extChartAt_tangent_curveVelocityLift hcd w₀ (ψ.map_target hT), hψc.deriv_eq]
    exact Prod.ext (ψ.right_inv hT) rfl
  · -- Near `t` the curve `F s` is `γ` and the displaced chart curve is `ψ ∘ γ`.
    have hQq : Q =ᶠ[𝓝 t] ψ ∘ γ := (notMem_tsupport_iff_eventuallyEq.mp htφ).mono fun r hr ↦ by
      simp [hQ, hr]
    rw [curveVelocityLift_chartVariation_of_notMem_tsupport hJ htφ,
      extChartAt_tangent_curveVelocityLift hγ w₀ hsrc, hQq.deriv_eq]
    exact Prod.ext (by rw [image_eq_zero_of_notMem_tsupport htφ, mul_zero, zero_smul, add_zero])
      rfl

omit [IsManifold I 1 M] in
/-- On a `C^n` manifold, the chart variation of a curve which is `C^n` on `[a, b]`, for a `C^n`
profile supported in an open set `J ⊆ uIoo a b`, is a `C^n` variation with fixed endpoints between
`a` and `b`. -/
theorem isFixedEndpointVariation_chartVariation {a b : ℝ} [IsManifold I n M] (hJo : IsOpen J)
    (hJab : J ⊆ uIoo a b) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ)
    (hφJ : tsupport φ ⊆ J) (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsFixedEndpointVariation I n (chartVariation I γ x₀ J φ e) a b := by
  have hend : ∀ c ∉ uIoo a b, ∀ᶠ s in 𝓝 (0 : ℝ),
      chartVariation I γ x₀ J φ e s c = chartVariation I γ x₀ J φ e 0 c :=
    fun c hc ↦ .of_forall fun s ↦ by
      rw [chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ)),
        chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ))]
  exact ⟨fun t ht ↦ contMDiffAt_chartVariation hJo hJ hφ hφJ (hγ t ht)
      fun htJ ↦ by simpa using (extChartAt I x₀).map_source (hJ t htJ),
    hend a left_notMem_uIoo, hend b right_notMem_uIoo⟩

end Boundaryless

section Sin

variable [I.Boundaryless]

end Sin

end Manifold

end

end

/-! ### From `Geometry.Manifold.MFDeriv.Parametric.Basic` -/

section

open Bundle Filter Function Set

open scoped ContDiff Manifold Topology

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {F : 𝕜 → M → F'} {t : 𝕜} {x : M} {m n : WithTop ℕ∞}

variable [IsManifold I 1 M]

/-- Regularity of the velocity field of a two-parameter family. If `f : 𝕜 → 𝕜 → M` is jointly
`C^n` at `(u, v)`, then the velocities of its curves `f q`, as a map of both parameters to the
tangent bundle, are `C^m` at `(u, v)` for every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I.tangent m
      (fun z : 𝕜 × 𝕜 ↦ TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (f z.1) z.2)) (u, v) := by
  let ι : 𝕜 × 𝕜 → TangentBundle 𝓘(𝕜, 𝕜 × 𝕜) (𝕜 × 𝕜) := fun z ↦ TotalSpace.mk' (𝕜 × 𝕜) z (0, 1)
  have hι : ContMDiff 𝓘(𝕜, 𝕜 × 𝕜) 𝓘(𝕜, 𝕜 × 𝕜).tangent m ι := by
    intro z
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ((0 : 𝕜), (1 : 𝕜)))).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
  have htangent := (hf.contMDiffAt_tangentMap (X := ι (u, v)) hmn).comp (u, v) (hι (u, v))
  have hone : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
  have hnear : ∀ᶠ z in 𝓝 (u, v), MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le hone)).mono fun z hz ↦
      hz.mdifferentiableAt one_ne_zero
  refine htangent.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply, ι, tangentMap, curveVelocity_eq_mfderiv_snd hz]

/-- At a fixed time `t`, the velocities at `t` of the curves `f s` of a family which is jointly
`C^n` at `(u, t)` form a `C^m` map `s ↦ (f s t, ∂ₜ f (s, t))` to the tangent bundle at `u`, for
every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd_slice {f : 𝕜 → 𝕜 → M} {u t : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, t)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m
      (fun s ↦ TotalSpace.mk' E (f s t) (curveVelocity I (f s) t)) u :=
  (hf.contMDiffAt_curveVelocity_snd hmn).comp u (contDiff_prodMk_left t).contMDiff.contMDiffAt

section DirectionField

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {f : ℝ → M₀ → ℝ} {t₀ : ℝ} {x₀ : M₀}

end DirectionField

section ManifoldParameter

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  [IsManifold J 1 P] {G : P → M → F'} {p : P}

end ManifoldParameter

section Velocity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {Γ : 𝕜 × M → N}

end Velocity

end Manifold

end

/-! ### From `Geometry.Symplectic.Hamiltonian.LagrangianAction` -/

section

open ContinuousLinearMap Filter Function MeasureTheory Set

open scoped ContDiff Interval Manifold Topology


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The action of a time-dependent Lagrangian `L` along a curve `q` between the times `a` and
`b`: the integral `∫_a^b L(t, q(t), q'(t)) dt`. -/
noncomputable def lagrangianAction (L : ℝ → E × E → ℝ) (q : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L t (q t, deriv q t)

theorem lagrangianAction_def (L : ℝ → E × E → ℝ) (q : ℝ → E) (a b : ℝ) :
    lagrangianAction L q a b = ∫ t in a..b, L t (q t, deriv q t) :=
  (rfl)

section Curve

variable {L : ℝ → E × E → ℝ} {q : ℝ → E} {t : ℝ}

/-- Along a `C²` curve, where `L` is `C²`, the momentum `t ↦ ∂_v L(t, q, q')` is `C¹`. -/
theorem contDiffAt_momentum (hq : ContDiffAt ℝ 2 q t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t))) :
    ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t := by
  refine ContDiffAt.fderiv (f := fun r u ↦ L r (q r, u)) ?_
    (hq.derivWithin le_rfl) le_rfl
  exact hL.comp (t, deriv q t)
    (contDiffAt_fst.prodMk ((hq.comp _ contDiffAt_fst).prodMk contDiffAt_snd))

/-- Along a `C¹` curve, where `L` is `C¹`, the force `t ↦ ∂_q L(t, q, q')` is continuous. -/
theorem continuousAt_force (hq : ContDiffAt ℝ 1 q t)
    (hL : ContDiffAt ℝ 1 (uncurry L) (t, (q t, deriv q t))) :
    ContinuousAt (fun r ↦ fderiv ℝ (fun y ↦ L r (y, deriv q r)) (q r)) t := by
  -- The partial derivative of `L` in position is continuous in `(t, q, v)`; compose it with the
  -- continuous curve `t ↦ (t, q, q')`.
  have hF : ContinuousAt (fun z : ℝ × E × E ↦ fderiv ℝ (fun y ↦ L z.1 (y, z.2.2)) z.2.1)
      (t, (q t, deriv q t)) :=
    (ContDiffAt.fderiv (f := fun z y ↦ L z.1 (y, z.2.2)) (m := 0)
      (hL.comp ((t, (q t, deriv q t)), q t)
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd)))
      contDiffAt_snd.fst le_rfl).continuousAt
  exact hF.comp (f := fun r ↦ (r, (q r, deriv q r)))
    (continuousAt_id.prodMk (hq.continuousAt.prodMk (hq.derivWithin (m := 0) le_rfl).continuousAt))

end Curve

variable {L : ℝ → E × E → ℝ} {Q : ℝ → ℝ → E} {a b : ℝ}

/-- The variation of the action density at one time. Let the uncurried family
`(s, t) ↦ Q s t` be `C²` at `(0, t)` and let `L t` be differentiable at `(Q 0 t, (Q 0)'(t))`. Then
the action density `L(t, Q s t, (Q s)'(t))` at time `t` has derivative at `s = 0` the derivative of
`L t` along the first prolongation `(η(t), η'(t))` of the variation field `η(r) = ∂_s Q(0, r)`. -/
theorem hasDerivAt_lagrangian_variation {t : ℝ} (hQ : ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hL : DifferentiableAt ℝ (L t) (Q 0 t, deriv (Q 0) t)) :
    HasDerivAt (fun s ↦ L t (Q s t, deriv (Q s) t))
      (fderiv ℝ (L t) (Q 0 t, deriv (Q 0) t)
        (deriv (fun s ↦ Q s t) 0, deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (uncurry Q)) (0, t) :=
    (hQ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hη : HasDerivAt (fun s ↦ Q s t) (fderiv ℝ (uncurry Q) (0, t) (1, 0)) 0 :=
    hasDerivAt_parameterCurve_uncurry (hQ.differentiableAt two_ne_zero)
  have hη' : deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t =
      fderiv ℝ (fderiv ℝ (uncurry Q)) (0, t) (1, 0) (0, 1) :=
    deriv_deriv_slice_left hQ (by simp)
  rw [hη.deriv, hη']
  exact hL.hasFDerivAt.comp_hasDerivAt 0
    (hη.prodMk ((hasDerivAt_fderiv_apply_fst hD (0, 1)).congr_of_eventuallyEq
      (eventually_deriv_eq_fderiv_slice (hQ.of_le one_le_two))))

/-- The pointwise derivative of the action integrand. If `ι` is the first prolongation of the
family `Q` (position, curve parameter and velocity written through the partial derivative of the
family in the curve parameter), and `L ∘ ι` is `C¹` at `(0, t)`, then its derivative in the
variation parameter is the derivative of `L` along the prolongation `(η, η')` of the variation
field. -/
theorem fderiv_uncurry_comp_apply_one_zero {ι : ℝ × ℝ → ℝ × (E × E)} {t : ℝ}
    (hι : ι = fun z ↦ (z.2, (uncurry Q z, fderiv ℝ (uncurry Q) z (0, 1))))
    (hQt : ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hLt : ContDiffAt ℝ 1 (uncurry L) (t, (Q 0 t, deriv (Q 0) t)))
    (hGt : ContDiffAt ℝ 1 (uncurry L ∘ ι) (0, t)) :
    fderiv ℝ (uncurry L ∘ ι) (0, t) (1, 0) = fderiv ℝ (L t) (Q 0 t, deriv (Q 0) t)
      (deriv (fun s ↦ Q s t) 0, deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) := by
  have hGs : HasDerivAt (fun s ↦ (uncurry L ∘ ι) (s, t))
      (fderiv ℝ (uncurry L ∘ ι) (0, t) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
      (hGt.differentiableAt one_ne_zero).hasFDerivAt (hasDerivAt_prodMk_left 0 t)
  -- Near `s = 0` the integrand is the action density `L(t, Q s t, (Q s)'(t))`.
  have hev : (fun s ↦ (uncurry L ∘ ι) (s, t)) =ᶠ[𝓝 0]
      fun s ↦ L t (Q s t, deriv (Q s) t) := by
    filter_upwards [eventually_deriv_eq_fderiv_slice (hQt.of_le one_le_two)] with s hs
    simp only [hι, Function.comp_apply, hs, uncurry_apply_pair]
  have hLd : DifferentiableAt ℝ (L t) (Q 0 t, deriv (Q 0) t) :=
    (hLt.differentiableAt one_ne_zero).comp (Q 0 t, deriv (Q 0) t)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  exact hGs.unique ((hasDerivAt_lagrangian_variation hQt hLd).congr_of_eventuallyEq hev)

/-- The derivative of the action along a variation. Let the uncurried family
`(s, t) ↦ Q s t` be `C²` at every point of `{0} × [a, b]`, and let `L` be jointly `C¹` in time,
position and velocity along the central curve `Q 0`. Then the action of `Q s` between `a` and `b`
is differentiable at `s = 0`, with derivative the integral of the derivative of `L` along the first
prolongation `(η, η')` of the variation field `η(t) = ∂_s Q(0, t)`. -/
theorem hasDerivAt_lagrangianAction
    (hQ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry L) (t, (Q 0 t, deriv (Q 0) t))) :
    HasDerivAt (fun s ↦ lagrangianAction L (Q s) a b)
      (∫ t in a..b, fderiv ℝ (L t) (Q 0 t, deriv (Q 0) t)
        (deriv (fun s ↦ Q s t) 0, deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) 0 := by
  -- The integrand of the action of `Q s` is `L ∘ ι`, with the velocity written through the
  -- partial derivative of the family in the curve parameter, so that it is jointly `C¹`.
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ × ℝ → ℝ × (E × E),
      ι = fun z ↦ (z.2, (uncurry Q z, fderiv ℝ (uncurry Q) z (0, 1))) := ⟨_, rfl⟩
  have hιapp : ∀ {s t : ℝ}, DifferentiableAt ℝ (uncurry Q) (s, t) →
      ι (s, t) = (t, (Q s t, deriv (Q s) t)) := fun {s t} h ↦ by
    have hQs : HasDerivAt (Q s) (fderiv ℝ (uncurry Q) (s, t) (0, 1)) t :=
      hasDerivAt_slice_right h
    simp only [hι, hQs.deriv, uncurry_apply_pair]
  have hιt : ∀ t ∈ uIcc a b, ι (0, t) = (t, (Q 0 t, deriv (Q 0) t)) := fun t ht ↦
    hιapp ((hQ t ht).differentiableAt two_ne_zero)
  have hG : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry L ∘ ι) (0, t) := by
    intro t ht
    have hιc : ContDiffAt ℝ 1 ι (0, t) := by
      rw [hι]
      exact contDiffAt_snd.prodMk (((hQ t ht).of_le one_le_two).prodMk
        (((hQ t ht).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const))
    exact ContDiffAt.comp (0, t) (hιt t ht ▸ hL t ht) hιc
  -- Differentiation under the integral sign, on the open set where the integrand is `C¹`.
  have hWo : IsOpen {z : ℝ × ℝ | ContDiffAt ℝ 1 (uncurry L ∘ ι) z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨-, hGderiv⟩ := hasDerivAt_intervalIntegral_of_contDiffOn hWo
    (fun z hz ↦ (hz : ContDiffAt ℝ 1 (uncurry L ∘ ι) z).contDiffWithinAt) (x₀ := 0)
    (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hG t ht)
  -- Near `s = 0`, the action of `Q s` is the integral of the integrand at `s`.
  have hVo : IsOpen {z : ℝ × ℝ | ContDiffAt ℝ 2 (uncurry Q) z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨U, V, hUo, -, h0U, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_uIcc hVo (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hQ t ht)
  have haction : (fun s ↦ lagrangianAction L (Q s) a b) =ᶠ[𝓝 0]
      fun s ↦ ∫ t in a..b, (uncurry L ∘ ι) (s, t) := by
    filter_upwards [hUo.mem_nhds (h0U rfl)] with s hs
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hst : ContDiffAt ℝ 2 (uncurry Q) (s, t) := hUV ⟨hs, hV ht⟩
    simp only [Function.comp_apply, hιapp (hst.differentiableAt two_ne_zero), uncurry_apply_pair]
  refine (hGderiv.congr_of_eventuallyEq haction).congr_deriv
    (intervalIntegral.integral_congr fun t ht ↦ ?_)
  -- Pointwise, the derivative of the integrand in `s` is computed by the chain rule along
  -- `s ↦ (s, t)`; the symmetry of the second derivative of the family identifies the result.
  exact fderiv_uncurry_comp_apply_one_zero hι (hQ t ht) (hL t ht) (hG t ht)

/-- The first variation formula, with the endpoint boundary term. Let the uncurried family
`(s, t) ↦ Q s t` be `C²` at every point of `{0} × [a, b]`, and let `L` be jointly `C²` along the
central curve `q = Q 0`. Then the action of `Q s` between `a` and `b` is differentiable at `s = 0`,
with derivative

`p(b)(η(b)) - p(a)(η(a)) + ∫_a^b (∂_q L(t, q, q') - p'(t))(η(t)) dt`,

where `η(t) = ∂_s Q(0, t)` is the variation field and `p(t) = ∂_v L(t, q, q')` the momentum. -/
theorem hasDerivAt_lagrangianAction_of_contDiffAt_two
    (hQ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (Q 0 t, deriv (Q 0) t))) :
    HasDerivAt (fun s ↦ lagrangianAction L (Q s) a b)
      (fderiv ℝ (fun u ↦ L b (Q 0 b, u)) (deriv (Q 0) b) (deriv (fun s ↦ Q s b) 0) -
        fderiv ℝ (fun u ↦ L a (Q 0 a, u)) (deriv (Q 0) a) (deriv (fun s ↦ Q s a) 0) +
        ∫ t in a..b, (fderiv ℝ (fun y ↦ L t (y, deriv (Q 0) t)) (Q 0 t) -
          deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t)
            (deriv (fun s ↦ Q s t) 0)) 0 := by
  refine (hasDerivAt_lagrangianAction hQ fun t ht ↦ (hL t ht).of_le one_le_two).congr_deriv ?_
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (Q 0) t := fun t ht ↦
    (hQ t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  have hp : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t :=
    fun t ht ↦ contDiffAt_momentum (hq t ht) (hL t ht)
  have hη : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ Q s r) 0) t :=
    fun t ht ↦ contDiffAt_deriv_slice_left (n := 1) (hQ t ht)
  -- The product `p(t)(η(t))` has derivative `p'(t)(η(t)) + p(t)(η'(t))`, which is continuous.
  have hFTC : ∀ t ∈ uIcc a b, HasDerivAt
      (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r) (deriv (fun s ↦ Q s r) 0))
      (deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t
          (deriv (fun s ↦ Q s t) 0) +
        fderiv ℝ (fun u ↦ L t (Q 0 t, u)) (deriv (Q 0) t)
          (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) t := fun t ht ↦
    ((hp t ht).differentiableAt one_ne_zero).hasDerivAt.clm_apply
      ((hη t ht).differentiableAt one_ne_zero).hasDerivAt
  have hint₁ : IntervalIntegrable (fun t ↦ (fderiv ℝ (fun y ↦ L t (y, deriv (Q 0) t)) (Q 0 t) -
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t)
        (deriv (fun s ↦ Q s t) 0)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      (((continuousAt_force ((hq t ht).of_le one_le_two) ((hL t ht).of_le one_le_two)).sub
        (((hp t ht).derivWithin (m := 0) (by norm_num)).continuousAt)).clm_apply
          (hη t ht).continuousAt).continuousWithinAt
  have hint₂ : IntervalIntegrable (fun t ↦
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t
          (deriv (fun s ↦ Q s t) 0) +
        fderiv ℝ (fun u ↦ L t (Q 0 t, u)) (deriv (Q 0) t)
          (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      ((((hp t ht).derivWithin (m := 0) (by norm_num)).continuousAt.clm_apply
        (hη t ht).continuousAt).add
        ((hp t ht).continuousAt.clm_apply
          (((hη t ht).derivWithin (m := 0) (by norm_num)).continuousAt))).continuousWithinAt
  -- Split the integrand into the Euler–Lagrange term and the derivative of `p(t)(η(t))`.
  rw [intervalIntegral.integral_congr (g := fun t ↦
      (fderiv ℝ (fun y ↦ L t (y, deriv (Q 0) t)) (Q 0 t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t)
          (deriv (fun s ↦ Q s t) 0) +
      (deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t
          (deriv (fun s ↦ Q s t) 0) +
        fderiv ℝ (fun u ↦ L t (Q 0 t, u)) (deriv (Q 0) t)
          (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t))) fun t ht ↦ ?_,
    intervalIntegral.integral_add hint₁ hint₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hint₂]
  · ring
  · have hLt : DifferentiableAt ℝ (L t) (Q 0 t, deriv (Q 0) t) :=
      ((hL t ht).differentiableAt two_ne_zero).comp (Q 0 t, deriv (Q 0) t)
        ((differentiableAt_const t).prodMk differentiableAt_id)
    simp only [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLt, sub_apply]
    ring

/-- The first variation formula for a variation with fixed endpoints. For a `C²` variation `Q`
of `q = Q 0` with fixed endpoints between `a` and `b`, along which `L` is `C²`, the derivative at
`s = 0` of the action of `Q s` is the integral of the Euler–Lagrange expression
`∂_q L(t, q, q') - d/dt ∂_v L(t, q, q')` against the variation field `η(t) = ∂_s Q(0, t)`. -/
theorem Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction_modelSpace
    (hQ : Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) 2 Q a b)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (Q 0 t, deriv (Q 0) t))) :
    HasDerivAt (fun s ↦ lagrangianAction L (Q s) a b)
      (∫ t in a..b, (fderiv ℝ (fun y ↦ L t (y, deriv (Q 0) t)) (Q 0 t) -
          deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (Q 0 r, u)) (deriv (Q 0) r)) t)
            (deriv (fun s ↦ Q s t) 0)) 0 := by
  have hQ' : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t) := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
  refine (hasDerivAt_lagrangianAction_of_contDiffAt_two hQ' hL).congr_deriv ?_
  have ha : (fun s ↦ Q s a) =ᶠ[𝓝 0] fun _ ↦ Q 0 a := hQ.eventually_apply_left
  have hb : (fun s ↦ Q s b) =ᶠ[𝓝 0] fun _ ↦ Q 0 b := hQ.eventually_apply_right
  rw [ha.deriv_eq, hb.deriv_eq]
  simp

/-- The first variation along `q + s ψ e`. Let `q` be `C²` at every point of `[a, b]`, let `L`
be jointly `C²` along `q`, and let `ψ` be a `C²` function vanishing at `a` and `b`. Then the action
of the curves `q + s ψ e` between `a` and `b` has derivative at `s = 0` the integral of `ψ` against
the Euler–Lagrange expression `∂_q L(t, q, q') - d/dt ∂_v L(t, q, q')` in the direction `e`. These
are the test variations of Hamilton's principle. -/
theorem hasDerivAt_lagrangianAction_add_smul {q : ℝ → E} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t))) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (ha : ψ a = 0) (hb : ψ b = 0) (e : E) :
    HasDerivAt (fun s ↦ lagrangianAction L (fun t ↦ q t + (s * ψ t) • e) a b)
      (∫ t in a..b, ψ t • (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t) e) 0 := by
  set Q : ℝ → ℝ → E := fun s t ↦ q t + (s * ψ t) • e with hQ
  have hQ0 : Q 0 = q := funext fun t ↦ by simp [hQ]
  have hvar : Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) 2 Q a b :=
    ⟨fun t ht ↦ contMDiffAt_iff_contDiffAt.mpr (((hq t ht).comp (0, t) contDiffAt_snd).add
        ((contDiffAt_fst.mul (hψ.contDiffAt.comp (0, t) contDiffAt_snd)).smul contDiffAt_const)),
      .of_forall fun s ↦ by simp [hQ, ha], .of_forall fun s ↦ by simp [hQ, hb]⟩
  have hform := hvar.hasDerivAt_lagrangianAction_modelSpace (L := L) (by rw [hQ0]; exact hL)
  rw [hQ0] at hform
  refine hform.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hη : deriv (fun s ↦ Q s t) 0 = ψ t • e := by
    simpa [hQ] using ((((hasDerivAt_id' (0 : ℝ)).mul_const (ψ t)).smul_const e).const_add
      (q t)).deriv
  simp only [hη, map_smul]

/-- If `L` is jointly `C²` at `(t, q t, q' t)` for every `t` in a compact set `K` along which `q`
is `C¹`, then for a `C¹` profile `φ`, a direction `e` and `s` near `0`, the action density
`t ↦ L(t, Q t, Q' t)` of the displaced curve `Q = q + (s φ) • e` is continuous on `K`. -/
theorem eventually_continuousOn_lagrangian_add_smul {q : ℝ → E} {K : Set ℝ} (hK : IsCompact K)
    (hq : ∀ t ∈ K, ContDiffAt ℝ 1 q t)
    (hL : ∀ t ∈ K, ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t))) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (e : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousOn
      (fun t ↦ L t (q t + (s * φ t) • e, deriv (fun r ↦ q r + (s * φ r) • e) t)) K := by
  -- For `s` near `0`, `L` is `C²` at the displaced velocities along `K`, by compactness.
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ContDiffAt ℝ 2 (uncurry L)
      (t, (q t + (s * φ t) • e, deriv q t + (s * deriv φ t) • e)) :=
    hK.eventually_forall_of_forall_eventually fun t ht ↦ by
      have hd : ContinuousAt (deriv q) t := (hq t ht).continuousAt_deriv one_ne_zero
      have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ (z.2, (q z.2 + (z.1 * φ z.2) • e,
          deriv q z.2 + (z.1 * deriv φ z.2) • e))) (0, t) :=
        continuousAt_snd.prodMk ((((hq t ht).continuousAt.comp continuousAt_snd).add
          ((continuousAt_fst.mul (hφ.continuous.continuousAt.comp continuousAt_snd)).smul
            continuousAt_const)).prodMk
          ((ContinuousAt.comp (x := ((0 : ℝ), t)) hd continuousAt_snd).add
          ((continuousAt_fst.mul ((hφ.continuous_deriv le_rfl).continuousAt.comp
            continuousAt_snd)).smul continuousAt_const)))
      exact hcont.eventually (p := fun p ↦ ContDiffAt ℝ 2 (uncurry L) p)
        (by simpa using (hL t ht).eventually (by simp))
  filter_upwards [hev] with s hs t ht
  set Q : ℝ → E := fun r ↦ q r + (s * φ r) • e
  have hQs : ContDiffAt ℝ 1 Q t :=
    (hq t ht).add ((contDiffAt_const.mul hφ.contDiffAt).smul contDiffAt_const)
  have hdQ : ContinuousAt (deriv Q) t := hQs.continuousAt_deriv one_ne_zero
  have hQd : deriv Q t = deriv q t + (s * deriv φ t) • e :=
    (((hq t ht).differentiableAt one_ne_zero).hasDerivAt.add
      (((hφ.differentiable one_ne_zero t).hasDerivAt.const_mul s).smul_const e)).deriv
  have hLt := (hs t ht).continuousAt
  rw [← hQd] at hLt
  exact (ContinuousAt.comp (f := fun r ↦ (r, (Q r, deriv Q r))) (x := t) hLt
    (continuousAt_id.prodMk (hQs.continuousAt.prodMk hdQ))).continuousWithinAt

/-- A curve `q` is a stationary point of the action of `L` among `C^n` variations between the
times `a` and `b` when it is `C^n` at every point of `[a, b]` and every `C^n` variation of `q` with
fixed endpoints (`Manifold.IsFixedEndpointVariation`, in the normed space `E`) leaves the
action stationary to first order: the action of `Q s` has derivative `0` at `s = 0`. The regularity
of `q` is part of the definition, since a curve which is not `C^n` admits no `C^n` variation. -/
structure IsActionStationary (n : WithTop ℕ∞) (L : ℝ → E × E → ℝ) (q : ℝ → E) (a b : ℝ) :
    Prop where
  /-- A stationary point of the action among `C^n` variations is `C^n` on `[a, b]`. -/
  contDiffAt : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t
  /-- The action of a `C^n` fixed-endpoint variation of a stationary point has derivative `0` at
  `s = 0`. -/
  hasDerivAt : ∀ {Q : ℝ → ℝ → E}, Q 0 = q → Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) n Q a b →
    HasDerivAt (fun s ↦ lagrangianAction L (Q s) a b) 0 0

variable {n : WithTop ℕ∞} {q : ℝ → E}

/-- Testing stationarity against the fixed-endpoint variations `q + s ψ e`, for a smooth `ψ`
supported in the open interval between `a` and `b` and a direction `e`, shows that the
Euler–Lagrange expression of `q` in the direction `e` integrates to zero against `ψ`. -/
theorem integral_smul_eulerLagrange_eq_zero (h : IsActionStationary n L q a b)
    (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t))) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ uIoo a b) (e : E) :
    ∫ t in a..b, ψ t • (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t) e = 0 := by
  have hψ0 : ∀ x ∉ uIoo a b, ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψU h)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → E, Q = fun s t ↦ q t + (s * ψ t) • e := ⟨_, rfl⟩
  have hQ0 : Q 0 = q := by
    rw [hQ]
    funext t
    simp
  have hvar : Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) n Q a b := by
    refine ⟨fun t ht ↦ contMDiffAt_iff_contDiffAt.mpr ?_, .of_forall fun s ↦ ?_,
      .of_forall fun s ↦ ?_⟩
    · rw [hQ]
      exact ((h.contDiffAt t ht).comp (0, t) contDiffAt_snd).add ((contDiffAt_fst.mul
        ((hψ.of_le hn').contDiffAt.comp (0, t) contDiffAt_snd)).smul contDiffAt_const)
    · simp [hQ, hψ0 a left_notMem_uIoo]
    · simp [hQ, hψ0 b right_notMem_uIoo]
  have hform := hasDerivAt_lagrangianAction_add_smul (fun t ht ↦ (h.contDiffAt t ht).of_le hn) hL
    (hψ.of_le (by simp)) (hψ0 a left_notMem_uIoo) (hψ0 b right_notMem_uIoo) e
  subst hQ
  exact hform.unique (h.hasDerivAt hQ0 hvar)

/-- The fundamental lemma for the Euler–Lagrange expression. Let `q` be `C²` at every point of
`[a, b]` and let `L` be jointly `C²` along `q`. If, for every smooth `ψ` supported in the open
interval between `a` and `b` and every direction `e`, the Euler–Lagrange expression of `q` in the
direction `e` integrates to zero against `ψ`, then `q` solves the Euler–Lagrange equations
`d/dt ∂_v L(t, q, q') = ∂_q L(t, q, q')` at every time strictly between `a` and `b`. These are the
integrals produced by the first variation formula along the variations `q + s ψ e`, and by their
chart versions on a manifold. -/
theorem eulerLagrange_of_forall_integral_smul_eq_zero (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t)))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ uIoo a b → ∀ e : E,
      ∫ t in a..b, ψ t • (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t) e = 0) :
    ∀ t ∈ uIoo a b, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s))
      (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t)) t := by
  have hp : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t :=
    fun t ht ↦ contDiffAt_momentum (hq t ht) (hL t ht)
  intro t₀ ht₀
  -- It suffices that the Euler–Lagrange expression vanishes at `t₀` in every direction `e`.
  suffices hres : ∀ e : E, (fderiv ℝ (fun y ↦ L t₀ (y, deriv q t₀)) (q t₀) -
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t₀) e = 0 by
    refine ((hp t₀ (uIoo_subset_uIcc_self ht₀)).differentiableAt
      one_ne_zero).hasDerivAt.congr_deriv ?_
    exact (sub_eq_zero.mp (ContinuousLinearMap.ext hres)).symm
  intro e
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (deriv q r)) t) e := ⟨_, rfl⟩
  have hgcont : ContinuousOn g (uIoo a b) := fun t ht ↦ by
    have ht' := uIoo_subset_uIcc_self ht
    rw [hg]
    exact (((continuousAt_force ((hq t ht').of_le one_le_two) ((hL t ht').of_le one_le_two)).sub
      ((hp t ht').derivWithin (m := 0) (by norm_num)).continuousAt).clm_apply
        continuousAt_const).continuousWithinAt
  -- The integrals of `g` against test functions on the open interval vanish.
  have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ uIoo a b →
      ∫ x, ψ x • g x = 0 := by
    intro ψ hψ _ hψU
    have h₁ : ∫ x in a..b, ψ x • g x = 0 := by
      rw [hg]
      exact h ψ hψ hψU e
    have h₂ := intervalIntegral.abs_integral_eq_abs_integral_uIoc (fun x ↦ ψ x • g x)
      (a := a) (b := b) (μ := volume)
    rw [h₁, abs_zero, eq_comm, abs_eq_zero] at h₂
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_, h₂]
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Ioo_subset_Ioc_self (hψU h)), zero_smul]
  -- By the fundamental lemma of the calculus of variations, `g` vanishes on the open interval.
  have hae := (isOpen_Ioo : IsOpen (uIoo a b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hgcont.locallyIntegrableOn measurableSet_Ioo) htest
  have hEq := Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
    ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo hgcont continuousOn_const ht₀
  simpa [hg] using hEq

/-- Hamilton's principle of stationary action. For `2 ≤ n ≤ ∞`, let `q` be `C^n` at every
point of `[a, b]` and let `L` be jointly `C²` along `q`. Then `q` is a stationary point of the
action of `L` among `C^n` variations with fixed endpoints between `a` and `b` exactly when it
solves the Euler–Lagrange equations `d/dt ∂_v L(t, q, q') = ∂_q L(t, q, q')` at every time strictly
between `a` and `b`. -/
theorem isActionStationary_iff_eulerLagrange (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (q t, deriv q t))) :
    IsActionStationary n L q a b ↔ ∀ t ∈ uIoo a b,
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s))
        (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t)) t := by
  have hq₂ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t := fun t ht ↦ (hq t ht).of_le hn
  constructor
  · exact fun h ↦ eulerLagrange_of_forall_integral_smul_eq_zero hq₂ hL
      fun ψ hψ hψU e ↦ integral_smul_eulerLagrange_eq_zero h hn hn' hL hψ hψU e
  · intro hEL
    refine ⟨hq, fun {Q} hQ0 hQ ↦ ?_⟩
    subst hQ0
    refine ((hQ.of_le hn).hasDerivAt_lagrangianAction_modelSpace hL).congr_deriv ?_
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a ⊓ b) (b := a ⊔ b)).mem_iff] with t ht htI
    rw [(hEL t (ht.mpr htI)).deriv, sub_self, zero_apply]


end

end
