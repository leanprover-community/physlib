module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Continuity
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Chart
public import PhyslibAlpha.Staging.Analysis.Calculus.DifferentialForm.Regularity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import PhyslibAlpha.Staging.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Chart
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import PhyslibAlpha.Staging.Geometry.Manifold.LocalDiffeomorph.Basic

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- The alternating-bundle fibre coordinate of a form is its inverse-chart pullback. -/

theorem inCoordinates_eq_inChartAt [IsManifold I 1 M] (φ : RoughForm I M F k)
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    ContinuousAlternatingMap.inCoordinates E F x₀ x x₀ x (φ x) =
      φ.inChartAt x₀ (extChartAt I x₀ x) := by
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, inChartAt_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.id_apply]
  rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hx)]
  -- The model tangent fibre is canonically E; evaluate before identifying the base point.
  change φ x (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
      (range I) (extChartAt I x₀ x) (v i)) = _
  rw [(extChartAt I x₀).left_inv hx]

/-- A differentiable section has a differentiable coordinate expression in the preferred chart,
with derivatives taken within the inverse image of the subset intersected with the model range. -/

theorem differentiableWithinAt_inChartAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  have hc := (mdifferentiableWithinAt_section I φ).mp hφ
  have hflat := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_def, id_eq] at hflat
  exact hflat.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A section differentiable at `x` has a coordinate expression in the chart centred at `x`
that is differentiable within the model range at the chart image of `x`. -/

theorem differentiableWithinAt_range_inChartAt_of_mdifferentiableAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.differentiableWithinAt_inChartAt (s := univ) hφ.mdifferentiableWithinAt

/-- Section regularity within a subset implies flat regularity in the chart centred at the
point. The derivative set is the inverse image of the subset intersected with the model range. -/

theorem contDiffWithinAt_inChartAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt] at hφ
  exact hφ.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A `C^n` section has a `C^n` coordinate expression in the chart centred at `x`, within the
model range at the chart image of `x`. -/

theorem contDiffWithinAt_range_inChartAt_of_contMDiffAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.contDiffWithinAt_inChartAt (s := univ) hφ.contMDiffWithinAt

/-- Near the chart point, the coordinate expression of `mextDerivWithin φ s` in the chart centred
at `x` is the flat exterior derivative of the coordinate expression of `φ` within the coordinate
set. The form is `C¹` as a section on `s`, which has unique derivatives and is contained in the
closure of its interior. -/

theorem inChartAt_mextDerivWithin_eventuallyEq [IsManifold I 2 M] (φ : RoughForm I M F k)
    {s : Set M}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) (x : M) :
    RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x
      =ᶠ[𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] (extChartAt I x x)]
        extDerivWithin (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) := by
  filter_upwards [nhdsWithin_mono _ inter_subset_right
    (extChartAt_target_mem_nhdsWithin (I := I) x), self_mem_nhdsWithin] with z hz hzt
  exact φ.inChartAt_mextDerivWithin hs hz hzt.1 (hsc hzt.1)
    ((φ.contDiffWithinAt_inChartAt (hφ _ hzt.1)).differentiableWithinAt one_ne_zero)

end RoughForm

/-- The exterior derivative within a subset costs one derivative: if `φ` is a `C^(n+1)` section on
`s`, then `mextDerivWithin φ s` is a `C^n` section on `s`. The subset has unique derivatives and is
contained in the closure of its interior; it may contain boundary and corner points. -/

theorem contMDiffOn_mextDerivWithin [IsManifold I 2 M] (φ : RoughForm I M F k) {s : Set M}
    {n : WithTop ℕ∞}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (n + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDerivWithin φ s y)) s := by
  intro x hx
  let t : Set E := (extChartAt I x).symm ⁻¹' s ∩ range I
  let a : Set E := (extChartAt I x).symm ⁻¹' s ∩ (extChartAt I x).target
  have hxs : (extChartAt I x).symm (extChartAt I x x) ∈ s := by
    simpa only [extChartAt_to_inv] using hx
  have hta : t =ᶠ[𝓝 (extChartAt I x x)] a := by
    filter_upwards [extChartAt_target_eventuallyEqSet_of_mem (mem_extChartAt_target (I := I) x)]
      with z hz
    simp only [t, a, mem_inter_iff, hz]
  -- The flat exterior derivative is `C^n` on the chart image of `s`, which has unique derivatives.
  have ha : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) a) a (extChartAt I x x) :=
    contDiffWithinAt_extDerivWithin ((φ.contDiffWithinAt_inChartAt (hφ x hx)).mono
        (inter_subset_inter_right _ (extChartAt_target_subset_range x)))
      (by simpa only [a, inter_comm] using hs.uniqueDiffOn_target_inter x) le_rfl
      ⟨hxs, mem_extChartAt_target x⟩
  have ht : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) t) t (extChartAt I x x) := by
    rw [contDiffWithinAt_congr_set hta]
    refine ha.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_extChartAt_target x⟩
    filter_upwards [nhdsWithin_le_nhds (Filter.Eventually.eventually_nhds hta)] with z hz
    exact extDerivWithin_congr_set hz
  -- Read the section in the bundle chart at `x`; there it is the coordinate expression above.
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  refine ht.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_range_self _⟩
  filter_upwards [φ.inChartAt_mextDerivWithin_eventuallyEq (hφ.of_le le_add_self) hs hsc x,
    nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin (I := I) x)]
    with z hz hzT
  simp only [Function.comp_apply, FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  rw [RoughForm.inCoordinates_eq_inChartAt _ ((extChartAt I x).map_target hzT),
    (extChartAt I x).right_inv hzT, hz]

/-- The exterior derivative takes `C^p` fixed-coefficient forms to `C^n` forms when `n + 1 ≤ p`,
including infinite regularity, over any model with corners. -/

theorem isSmoothBundleForm_mextDeriv [IsManifold I 2 M] {p n : WithTop ℕ∞}
    (φ : RoughForm I M F k)
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) p φ)
    (hnp : n + 1 ≤ p) :
    IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) n (mextDeriv φ) := by
  rw [isSmoothBundleForm_def] at hφ ⊢
  simp only [← mextDerivWithin_univ, ← contMDiffOn_univ]
  exact contMDiffOn_mextDerivWithin φ (hφ.of_le hnp).contMDiffOn
    (uniqueMDiffOn_univ (I := I)) (by simp)

/-- The exterior derivative of a smooth fixed-coefficient form is smooth. -/

theorem mextDeriv_mem_smoothBundleForms [IsManifold I 2 M] {φ : RoughForm I M F k}
    (hφ : φ ∈ smoothBundleForms I F (Bundle.Trivial M F) k) :
    mextDeriv φ ∈ smoothBundleForms I F (Bundle.Trivial M F) (k + 1) :=
  mem_smoothBundleForms.mpr <| isSmoothBundleForm_mextDeriv (n := ∞) φ
    (mem_smoothBundleForms.mp hφ) (by simp)

section Regularity

/-- In the form's own preferred chart, its section regularity is its coordinate regularity
within the model range at the chart center. -/

theorem IsSmoothForm.contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (x : M) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  exact φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt (hφ.contMDiff x)

/-- On a `C²` manifold, the actual exterior derivative read in any preferred chart is the
flat exterior derivative of the original coordinate expression. -/

theorem IsSmoothForm.inChartAt_mextDeriv_eq [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    (TauCeti.mextDeriv φ).inChartAt α z = extDerivWithin (φ.inChartAt α) (range I) z :=
  φ.inChartAt_mextDeriv hz
    ((hφ.contDiffWithinAt_inChartAt_self _).differentiableWithinAt one_ne_zero)

/-- Regularity of a form's coordinate expression in its own preferred chart implies pointwise
regularity of its bundle section, including within the full model range at boundary points. -/

theorem contMDiffAt_form_of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k} {x : M}
    (hφ : ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  rw [contMDiffAt_section_iff x, contMDiffAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  exact hφ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin
    (extChartAt_target_subset_range x (mem_extChartAt_target x)))

/-- Regularity of the coordinate expression in each point's own preferred chart implies
regularity of the differential-form section. -/

theorem IsSmoothForm.of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : ∀ x, ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    IsSmoothForm I r φ := by
  rw [isSmoothForm_def]
  exact fun x ↦ contMDiffAt_form_of_contDiffWithinAt_inChartAt_self (hφ x)

end Regularity

variable (I) in
/-- The exterior derivative as a real linear map on smooth fixed-coefficient forms. -/

def mextDerivₗ [IsManifold I 2 M] (k : ℕ) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F (k + 1) where
  toFun φ := ⟨mextDeriv φ.1, mextDeriv_mem_smoothBundleForms φ.2⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    apply mextDeriv_add
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.1
        (φ.mdifferentiableAt x)
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.1
        (ψ.mdifferentiableAt x)
  map_smul' c φ := Subtype.ext (mextDeriv_smul c φ.1)

variable (I) in
/-- The bundled derivative has the usual rough exterior derivative as its underlying form. -/

@[simp]

theorem mextDerivₗ_apply [IsManifold I 2 M] (k : ℕ) (φ : SmoothForm I M F k) :
    (mextDerivₗ I k φ : RoughForm I M F (k + 1)) = mextDeriv φ.1 :=
  (rfl)

namespace SmoothForm

end SmoothForm

end TauCeti
