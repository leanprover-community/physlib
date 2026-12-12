module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Module
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Closed
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Chart
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.LocalDiffeomorph.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Geometry.Manifold.TwoForm.Basic
public import PhyslibAlpha.Staging.Geometry.Symplectic.AlmostComplex

public section

open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {form : SmoothTwoForm I M}
/-- A smooth two-form is fiberwise nondegenerate when its algebraic bilinear form on every tangent
space is nondegenerate. Closedness is a separate condition. -/

def IsNondegenerate (form : SmoothTwoForm I M) : Prop :=
  ∀ x, (form.bilinFormAt x).Nondegenerate

/-- Fiberwise nondegeneracy in terms of vectors annihilating every vector on the right. For an
alternating form this one-sided condition implies the corresponding condition on the other side. -/

lemma isNondegenerate_iff_separatingLeft :
    form.IsNondegenerate ↔
      ∀ (x : M) (v : TangentSpace I x),
        (∀ w, SmoothBundleForm.eval₂ form x v w = 0) → v = 0 := by
  constructor
  · intro h x v hv
    apply (h x).1 v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w
  · intro h x
    have hrefl := (SmoothForm.isAlt_bilinFormAt form x).isRefl
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr
    intro v hv
    apply h x v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w

/-- Fiberwise nondegeneracy says that the null space `{v | ∀ w, form x v w = 0}` of the form is
zero at every point. -/

lemma isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot :
    form.IsNondegenerate ↔ ∀ x, LinearMap.ker (form.bilinFormAt x) = ⊥ := by
  simp only [isNondegenerate_iff_separatingLeft, LinearMap.ker_eq_bot', LinearMap.ext_iff,
    SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]

/-- A smooth two-form is **symplectic** when it is closed and fiberwise nondegenerate. This is the
manifold-level notion of a symplectic form; a symplectic manifold is a manifold carrying one. -/

structure IsSymplectic (form : SmoothTwoForm I M) : Prop where
  /-- A symplectic form is closed. -/
  isClosed : form.IsClosed
  /-- A symplectic form is fiberwise nondegenerate. -/
  isNondegenerate : form.IsNondegenerate

section Transport

variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂}
  (hσ : σ.IsNondegenerate) {hσ₂ : σ₂.IsNondegenerate}

include hσ in
/-- A local diffeomorphism, such as a diffeomorphism, pulls a nondegenerate form back to a
nondegenerate form. -/

theorem IsNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf.contMDiff σ) := by
  rw [isNondegenerate_iff_separatingLeft] at hσ ⊢
  intro x v hv
  -- The differential at `x` is invertible, so `df v` pairs to zero with every tangent vector.
  have hinv := hf.isInvertible_mfderiv (by simp) x
  refine (injective_iff_map_eq_zero _).1 hinv.injective v (hσ (f x) _ fun w ↦ ?_)
  obtain ⟨u, rfl⟩ := hinv.surjective w
  simpa only [SmoothForm.eval₂_mpullback] using hv u

end Transport

section Pullback

open Function

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q} {σ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q}

end Pullback

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω₀ : SymplecticForm V} {φ : M → V}
  {x : M}

end Chart

end SmoothTwoForm

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

end SymplecticForm

namespace SmoothTwoForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end SmoothTwoForm

end TauCeti

end
