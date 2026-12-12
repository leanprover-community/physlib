module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.ExtDeriv
import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Chart

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti.RoughForm

variable {E H M E' H' M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The actual pullback's coefficient in a preferred source chart is obtained from the
within-range derivative of the composite with its inverse chart. -/

theorem inChartAt_mpullback (ω : RoughForm I' M' F k) (f : M → M') (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target)
    (hf : MDifferentiableAt I I' f ((extChartAt I α).symm z)) :
    (mpullback I I' f ω).inChartAt α z =
      (ω (f ((extChartAt I α).symm z))).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I α).symm) (range I) z) := by
  have hd := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, E)) (I' := I) (I'' := I') z hf
    (mdifferentiableWithinAt_extChartAt_symm hz)
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α hz)
      |>.uniqueMDiffWithinAt)
  ext v
  rw [inChartAt_apply, mpullback_apply]
  have he := congrArg (fun L : E →L[ℝ] TangentSpace I' (f ((extChartAt I α).symm z)) ↦
    ω (f ((extChartAt I α).symm z)) (fun i ↦ L (v i))) hd
  exact he.symm

/-- The within-set pullback of a form along a map `f` from a normed space, at a point `w` sent into
the preferred chart at `c`, is the flat pullback of the coordinate expression of the form in that
chart along the coordinate expression of `f`. -/

theorem mpullbackWithin_eq_compContinuousLinearMap (φ : RoughForm I M F k) {f : E' → M}
    {s : Set E'} {w : E'} (c : M) (hfc : f w ∈ (extChartAt I c).source)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') I f s w) (hs : UniqueDiffWithinAt ℝ s w) :
    mpullbackWithin 𝓘(ℝ, E') I f s φ w =
      (φ.inChartAt c (extChartAt I c (f w))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I c ∘ f) s w) := by
  set e := extChartAt I c
  have hpre : f ⁻¹' e.source ∈ 𝓝[s] w :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hfc)
  have hfe : f =ᶠ[𝓝[s] w] e.symm ∘ (e ∘ f) := by
    filter_upwards [hpre] with a ha
    exact (e.left_inv ha).symm
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E) (e ∘ f) s w :=
    (mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hfc))
      |>.comp_mdifferentiableWithinAt w hf
  have hrange : (e ∘ f) ⁻¹' range I ∈ 𝓝[s] w := by
    filter_upwards [hpre] with a ha
    exact extChartAt_target_subset_range c (e.map_source ha)
  have hd : mfderivWithin 𝓘(ℝ, E') I f s w =
      (mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e (f w))).comp
        (mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, E) (e ∘ f) s w) := by
    rw [hfe.mfderivWithin_eq (e.left_inv hfc).symm]
    exact mfderivWithin_comp_of_preimage_mem_nhdsWithin w
      (mdifferentiableWithinAt_extChartAt_symm (e.map_source hfc)) hg hrange
      hs.uniqueMDiffWithinAt
  ext v
  have h := inChartAt_apply φ c (e (f w)) (fun i ↦ fderivWithin ℝ (e ∘ f) s w (v i))
  rw [e.left_inv hfc] at h
  rw [mpullbackWithin_apply, hd, mfderivWithin_eq_fderivWithin]
  exact h.symm

variable [IsManifold I' 1 M'] in
/-- The coefficient of the pullback in a preferred source chart `β`, at a chart coordinate `z` whose
image under `f` lies in the preferred chart at `α`, is the flat pullback of the coordinate
expression of the form in the chart at `α` along the derivative of the coordinate expression
of `f`. -/

theorem inChartAt_mpullback_eq_compContinuousLinearMap (ω : RoughForm I' M' F k) {f : M → M'}
    (β : M) (α : M') {z : E} (hz : z ∈ (extChartAt I β).target)
    (hf : MDifferentiableAt I I' f ((extChartAt I β).symm z))
    (hfα : f ((extChartAt I β).symm z) ∈ (extChartAt I' α).source) :
    (mpullback I I' f ω).inChartAt β z =
      (ω.inChartAt α (extChartAt I' α (f ((extChartAt I β).symm z)))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) z) := by
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E) I' (f ∘ (extChartAt I β).symm) (range I) z :=
    hf.comp_mdifferentiableWithinAt _ (mdifferentiableWithinAt_extChartAt_symm hz)
  have hw : (mpullback I I' f ω).inChartAt β z =
      mpullbackWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I β).symm) (range I) ω z := by
    rw [inChartAt_mpullback ω f β hz hf]
    ext v
    rw [mpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    -- The two sides differ only by unfolding `Function.comp`.
    rfl
  rw [hw, mpullbackWithin_eq_compContinuousLinearMap ω
    (f := f ∘ (extChartAt I β).symm) (s := range I) (w := z) α hfα hg
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range β hz))]
  simp only [Function.comp_apply]

end TauCeti.RoughForm

namespace TauCeti.RoughForm

variable {E H M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

end TauCeti.RoughForm

namespace TauCeti.RoughForm

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ}

end TauCeti.RoughForm
