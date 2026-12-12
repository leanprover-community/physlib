module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Chart
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Regularity
import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Chart

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace TauCeti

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

section ModelSource

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']

end ModelSource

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
  exact (TauCeti.mpullback_mextDeriv (hf.of_le (by simp)) hφ).symm

end SmoothForm

end TauCeti

end
