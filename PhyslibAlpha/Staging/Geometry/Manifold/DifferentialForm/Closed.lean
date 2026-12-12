module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Naturality
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Squared
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Regularity
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Topology.VectorBundle.ContinuousAlternatingMap

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section OnceDifferentiable

variable [IsManifold I 1 M] {form : SmoothForm I M F k}

/-- A smooth form is closed when the generic manifold exterior derivative vanishes. -/

def IsClosed (form : SmoothForm I M F k) : Prop := mextDeriv form.1 = 0

/-- Closedness is exactly the vanishing of the manifold exterior derivative. -/

theorem isClosed_def (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDeriv form.1 = 0 :=
  Iff.rfl

end OnceDifferentiable

section TwiceDifferentiable

variable [IsManifold I 2 M] {form : SmoothForm I M F k}

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- The smooth pullback of a closed form is closed. -/

theorem IsClosed.mpullback {φ : SmoothForm I' M' F k} (hφ : φ.IsClosed) (f : M → M')
    (hf : ContMDiff I I' ∞ f) : (mpullback f hf φ).IsClosed := by
  rw [isClosed_def, ← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply,
    (isClosed_def φ).mp hφ, TauCeti.mpullback_zero]

end Pullback

end TwiceDifferentiable

end SmoothForm

end TauCeti

end
