module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.ExtDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic

public section

noncomputable section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- On an extended chart target, the form's coordinate expression is exactly its section's
fiber coordinate in the preferred alternating-bundle trivialization. -/

theorem RoughForm.inChartAt_eq_trivializationAt (φ : RoughForm I M F k) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    φ.inChartAt α z =
      (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
          ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, (extChartAt I α).right_inv hz]
  ext v
  rw [RoughForm.inChartAt_apply]
  rfl

/-- Within the model range near the image of the chart centre, the section's fiber coordinate in
the preferred alternating-bundle trivialization is the form's coordinate expression. -/

theorem RoughForm.trivializationAt_snd_eventuallyEq_inChartAt (φ : RoughForm I M F k) (α : M) :
    (fun z ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
        ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2) =ᶠ[
          𝓝[range I] (extChartAt I α α)] φ.inChartAt α := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) α] with z hz
  exact (φ.inChartAt_eq_trivializationAt α hz).symm

end TauCeti
