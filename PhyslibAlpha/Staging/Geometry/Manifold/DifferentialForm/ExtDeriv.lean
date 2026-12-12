module

public import PhyslibAlpha.Staging.Analysis.Calculus.DifferentialForm.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import PhyslibAlpha.Staging.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Chart.Basic

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- The coordinate expression of a rough form in the preferred extended chart at `x₀`: its
pullback along `(extChartAt I x₀).symm`, with the derivative taken within `range I`. At a
chart coordinate `z`, tangent vectors at `(extChartAt I x₀).symm z` are thus fed to the form in
the coordinates of the chart at `x₀`. Outside the chart target the value is junk. -/

def inChartAt (φ : RoughForm I M F k) (x₀ : M) : E → E [⋀^Fin k]→L[ℝ] F :=
  bundleMpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) φ

theorem inChartAt_apply (φ : RoughForm I M F k) (x₀ : M) (z : E) (v : Fin k → E) :
    φ.inChartAt x₀ z v =
      φ ((extChartAt I x₀).symm z)
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z (v i)) :=
  bundleMpullbackWithin_apply _ _ φ z v

@[simp]

theorem inChartAt_add (φ η : RoughForm I M F k) (x₀ : M) :
    (φ + η).inChartAt x₀ = φ.inChartAt x₀ + η.inChartAt x₀ :=
  bundleMpullbackWithin_add _ _ φ η

/-- The coordinate expression commutes with scalar multiplication of the coefficients, by any
scalars acting continuously on the coefficient space and commuting with the real action. -/

@[simp]

theorem inChartAt_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (φ : RoughForm I M F k) (x₀ : M) :
    (c • φ).inChartAt x₀ = c • φ.inChartAt x₀ :=
  bundleMpullbackWithin_smul _ _ c φ

@[simp]

theorem inChartAt_neg (φ : RoughForm I M F k) (x₀ : M) :
    (-φ).inChartAt x₀ = -φ.inChartAt x₀ := by
  rw [← neg_one_smul ℝ φ, inChartAt_smul, neg_one_smul]

/-- At the centre of its own chart, the coordinate expression of a form is its value there. -/

theorem inChartAt_extChartAt_self [IsManifold I 1 M] (φ : RoughForm I M F k) (x : M) :
    φ.inChartAt x (extChartAt I x x) = φ x := by
  ext v
  rw [inChartAt_apply, mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
  rfl

end RoughForm

/-- The exterior derivative of a rough form within a set `s`, at a point `x`: the flat exterior
derivative of the coordinate expression of the form in the chart at `x`, within
`(extChartAt I x).symm ⁻¹' s ∩ range I` at the chart point of `x`. Tangent vectors at `x` are
read in the chart at `x`. Total, with junk values where the form is not differentiable. -/

def mextDerivWithin (φ : RoughForm I M F k) (s : Set M) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F :=
  extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x)

/-- The exterior derivative of a rough form. -/

def mextDeriv (φ : RoughForm I M F k) : RoughForm I M F (k + 1) :=
  fun x ↦ mextDerivWithin φ univ x

variable {φ η : RoughForm I M F k} {s t : Set M} {x : M}

theorem mextDerivWithin_def (φ : RoughForm I M F k) (s : Set M) (x : M) :
    mextDerivWithin φ s x =
      extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
        (extChartAt I x x) := (rfl)

@[simp]

theorem mextDerivWithin_univ (φ : RoughForm I M F k) :
    mextDerivWithin φ univ = mextDeriv φ := (rfl)

theorem mextDeriv_def (φ : RoughForm I M F k) (x : M) :
    mextDeriv φ x = extDerivWithin (E := E) (φ.inChartAt x) (range I) (extChartAt I x x) := by
  rw [← mextDerivWithin_univ, mextDerivWithin_def, preimage_univ, univ_inter]

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable there. -/

theorem mextDerivWithin_add (hs : UniqueMDiffWithinAt I s x)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x)) :
    mextDerivWithin (φ + η) s x = mextDerivWithin φ s x + mextDerivWithin η s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_add]
  exact extDerivWithin_add hs hφ hη

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable within `range I` there. -/

theorem mextDeriv_add
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (φ + η) x = mextDeriv φ x + mextDeriv η x := by
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_add (uniqueMDiffWithinAt_univ I) (by simpa using hφ) (by simpa using hη)

/-- The exterior derivative commutes with scalar multiplication of the coefficients wherever
derivatives within the set are unique; no differentiability of the form is needed. The scalars
are those of a division semiring acting continuously on the coefficient space and commuting with
the real action, such as `ℝ` itself or `ℂ` on complex coefficients. -/

@[simp]

theorem mextDerivWithin_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin (c • φ) s x = c • mextDerivWithin φ s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_smul]
  exact extDerivWithin_smul_field c _ hs

/-- The exterior derivative commutes with scalar multiplication of the coefficients by a
division semiring acting continuously and commuting with the real action. -/

@[simp]

theorem mextDeriv_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (φ : RoughForm I M F k) :
    mextDeriv (c • φ) = c • mextDeriv φ :=
  funext fun _ ↦ mextDerivWithin_smul c (uniqueMDiffWithinAt_univ I)

@[simp]

theorem mextDeriv_neg (φ : RoughForm I M F k) : mextDeriv (-φ) = -mextDeriv φ := by
  rw [← neg_one_smul ℝ φ, mextDeriv_smul, neg_one_smul]

end TauCeti
