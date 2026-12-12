module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhyslibAlpha.Staging.Analysis.Calculus.ContDiff.FTaylorSeries

public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For finite orders and `∞`, a closed linear isometric inclusion reflects smoothness.
No completeness assumption is needed. -/

theorem LinearIsometry.comp_contDiff_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {n : ℕ∞} :
    ContDiff 𝕜 n (i ∘ f) ↔ ContDiff 𝕜 n f := by
  constructor
  · rintro ⟨q, hq⟩
    -- Closedness keeps all Taylor derivatives in the range; the lifting lemma
    -- reconstructs a Taylor derivative series for f.
    apply i.exists_hasFTaylorSeriesUpTo_of_comp hq
    intro m hm x v
    exact hq.apply_mem_of_range_subset (S := i.toLinearMap.range) hi
      (by rintro _ ⟨y, rfl⟩; exact ⟨f y, rfl⟩) m hm x v
  · intro h
    exact i.contDiff.comp h
