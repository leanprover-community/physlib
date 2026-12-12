module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Squared
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Submersion
public import PhyslibAlpha.Staging.Geometry.Symplectic.Manifold.TwoForm
public import PhyslibAlpha.Staging.Geometry.Symplectic.Cotangent.Liouville
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Regularity
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Topology.VectorBundle.ContinuousAlternatingMap

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Liouville

variable [IsManifold I 2 M]

variable (I M) in
/-- The tautological one-form `z ↦ z ∘ dπ` as a rough form; `liouvilleForm` bundles its
smoothness. -/

private def liouvilleRough :
    RoughForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    (z.2 ∘L mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) z)

/-- The rough Liouville form applies the covector to the derivative of the projection. -/

private theorem liouvilleRough_apply (z : CotangentBundle I M)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    liouvilleRough I M z v =
      z.2 (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) z (v 0)) :=
  rfl

/-- In a preferred chart of the cotangent bundle, the rough Liouville form is the linear
Liouville form. -/

private theorem inChartAt_liouvilleRough (z₀ : CotangentBundle I M)
    {w : E × (E →L[ℝ] ℝ)} (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target) :
    (liouvilleRough I M).inChartAt z₀ w = cotangentLiouvilleForm w := by
  have hq : w.1 ∈ (extChartAt I z₀.proj).target := fst_mem_extChartAt_target z₀ hw
  have hx : (extChartAt I z₀.proj).symm w.1 ∈ (chartAt H z₀.proj).source := by
    simpa [extChartAt_source] using (extChartAt I z₀.proj).map_target hq
  -- The inverse tangent trivialization at the base point is the derivative of the inverse chart.
  have htriv := TangentBundle.symmL_trivializationAt (I := I) hx
  rw [(extChartAt I z₀.proj).right_inv hq] at htriv
  ext v
  -- The derivative of the projection, read in the chart, is the base-chart derivative of `δq`.
  have hv : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm w)
        (mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm
          (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w (v 0)) =
      (trivializationAt E (TangentSpace I) z₀.proj).symmL ℝ ((extChartAt I z₀.proj).symm w.1)
        (v 0).1 := by
    rw [htriv]
    exact DFunLike.congr_fun (mfderiv_proj_comp_mfderivWithin_extChartAt_symm z₀ hw) (v 0)
  rw [RoughForm.inChartAt_apply, liouvilleRough_apply, hv, extChartAt_symm_apply z₀ w.2 hq,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_symmL _ hx,
    cotangentLiouvilleForm_apply]

/-- The coordinate expression of the rough Liouville form in a preferred chart agrees with the
linear Liouville form near every point of the chart target, within the model range. -/

private theorem inChartAt_liouvilleRough_eventuallyEq (z₀ : CotangentBundle I M)
    {w : E × (E →L[ℝ] ℝ)} (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target) :
    (liouvilleRough I M).inChartAt z₀
      =ᶠ[𝓝[range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))] w] cotangentLiouvilleForm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hw] with w' hw'
  exact inChartAt_liouvilleRough z₀ hw'

/-- The rough Liouville form is `C^r` for every `r`, its chart expressions being linear. -/

private theorem isSmoothForm_liouvilleRough {r : WithTop ℕ∞} :
    IsSmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) r (liouvilleRough I M) :=
  IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun z ↦
    contDiff_cotangentLiouvilleForm.contDiffWithinAt.congr_of_eventuallyEq
      (inChartAt_liouvilleRough_eventuallyEq z (mem_extChartAt_target z))
      (inChartAt_liouvilleRough z (mem_extChartAt_target z))

variable (I M) in
/-- The **Liouville form** (tautological one-form) of the cotangent bundle `T*M`: at a covector
`p` over `x`, it evaluates a tangent vector `v` of `T*M` by `p (dπ v)`, where `π : T*M → M` is the
bundle projection. It is a smooth one-form on `T*M`, and in every bundle chart it is the linear
Liouville form `TauCeti.cotangentLiouvilleForm`, that is `Σ pᵢ dqᵢ`. -/

def liouvilleForm : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1 :=
  ⟨liouvilleRough I M, isSmoothForm_liouvilleRough.mem_smoothBundleForms⟩

/-- The underlying rough form of `liouvilleForm`. -/

private theorem coe_liouvilleForm : (liouvilleForm I M).1 = liouvilleRough I M :=
  rfl

end Liouville

section Symplectic

variable [IsManifold I ∞ M]

variable (I M) in
/-- The **canonical symplectic form** `ω = -dλ` of the cotangent bundle `T*M`, where `λ` is the
Liouville form `TauCeti.CotangentBundle.liouvilleForm`. In every bundle chart it is the linear
form `TauCeti.strongDualCotangentSymplecticForm`, that is `Σ dqᵢ ∧ dpᵢ`. -/

def symplecticForm : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M)

/-- The canonical symplectic form is minus the bundled exterior derivative of the Liouville
form. -/

theorem symplecticForm_eq_neg_mextDerivₗ :
    symplecticForm I M = -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M) :=
  (rfl)

/-- The canonical symplectic form is minus the exterior derivative of the Liouville form. -/

theorem symplecticForm_eq_neg_mextDeriv :
    (symplecticForm I M).1 = -mextDeriv (liouvilleForm I M).1 := by
  rw [symplecticForm, NegMemClass.coe_neg, mextDerivₗ_apply]

/-- **Chart formula for the canonical symplectic form.** In every preferred chart of the cotangent
bundle, the canonical symplectic form is the linear form
`TauCeti.strongDualCotangentSymplecticForm`, `ω((δq, δp), (δq', δp')) = δp'(δq) - δp(δq')`. -/

theorem inChartAt_symplecticForm_apply (z₀ : CotangentBundle I M) {w : E × (E →L[ℝ] ℝ)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target)
    (v : Fin 2 → E × (E →L[ℝ] ℝ)) :
    RoughForm.inChartAt (symplecticForm I M).1 z₀ w v =
      strongDualCotangentSymplecticForm (v 0) (v 1) := by
  have huniq : UniqueDiffWithinAt ℝ (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w :=
    (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).uniqueDiffOn w (extChartAt_target_subset_range z₀ hw)
  have hd : (mextDeriv (liouvilleRough I M)).inChartAt z₀ w =
      extDerivWithin ((liouvilleRough I M).inChartAt z₀) (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w :=
    isSmoothForm_liouvilleRough.inChartAt_mextDeriv_eq z₀ hw
  rw [symplecticForm_eq_neg_mextDeriv, coe_liouvilleForm, RoughForm.inChartAt_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, hd,
    (inChartAt_liouvilleRough_eventuallyEq z₀ hw).extDerivWithin_eq
      (inChartAt_liouvilleRough z₀ hw), extDerivWithin,
    fderivWithin_eq_fderiv huniq (differentiableAt_cotangentLiouvilleForm w),
    ← extDeriv]
  exact neg_extDeriv_cotangentLiouvilleForm_apply w v

/-- At a covector `z`, read in the preferred chart at `z` itself, where tangent vectors are their
own coordinates, the canonical symplectic form is the linear form. -/

@[simp]

theorem symplecticForm_apply (z : CotangentBundle I M)
    (v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    (symplecticForm I M).1 z v = strongDualCotangentSymplecticForm (V := E) (v 0) (v 1) := by
  have h := inChartAt_symplecticForm_apply z (mem_extChartAt_target z) v
  rw [RoughForm.inChartAt_extChartAt_self] at h
  -- Tangent vectors at `z` are their own coordinates in the chart at `z`.
  exact h

/-- The canonical symplectic form, evaluated on an ordered pair of tangent vectors at a covector
`z`, is the linear form `TauCeti.strongDualCotangentSymplecticForm`. -/

theorem eval₂_symplecticForm (z : CotangentBundle I M)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (symplecticForm I M) z v w =
      strongDualCotangentSymplecticForm (V := E) v w := by
  simp

/-- The canonical symplectic form of the cotangent bundle is closed and nondegenerate. -/

theorem isSymplectic_symplecticForm : (symplecticForm I M).IsSymplectic where
  isClosed := by
    rw [SmoothForm.isClosed_def, symplecticForm_eq_neg_mextDeriv, mextDeriv_neg,
      SmoothForm.mextDeriv_mextDeriv, neg_zero]
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z v hv
    exact (strongDualCotangentSymplecticForm (V := E)).nondegenerate.1 v fun w ↦
      (eval₂_symplecticForm z v w).symm.trans (hv w)

end Symplectic

end CotangentBundle

end TauCeti
