module

public import PhyslibAlpha.Staging.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Submersion
import PhyslibAlpha.Staging.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Pullback
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField
public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

/-- **The Lagrangian vector field is second order, pointwise.** At a tangent vector `v` where the
fibre Hessian of a smooth Lagrangian `L` is invertible, a tangent vector `X` of `TM` at `v` with
`ω_L(X, ·) = dE_L` satisfies `dπ X = v`: its base component is `v` itself. -/

theorem mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {v : TangentBundle I M} (hv : (fiberHessian L v).IsInvertible) {X : TangentSpace I.tangent v}
    (hX : ∀ w, SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X w =
      mvfderiv I.tangent (lagrangianEnergy L) v w) :
    mfderiv I.tangent I (π E (TangentSpace I)) v X = v.2 := by
  -- Pair `X` with the vertical vector of direction `u`: both sides of `ι_X ω_L = dE_L` give the
  -- fibre Hessian applied to `u`, on `dπ X` and on `v` respectively.
  have key : ∀ u : TangentSpace I v.proj,
      fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) =
        fiberHessian L v u v.2 := by
    intro u
    let Y : TangentSpace I.tangent v :=
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u)
    -- `dFL` sends the vertical vector `Y` to the vertical covector of `Hess_v u`.
    have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v Y =
        ((0 : E), (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
          ).continuousLinearMapAt ℝ v.proj (fiberHessian L v u)) :=
      mfderiv_legendreMap_vertical hL (by simp) v rfl u
    -- `FL` covers the identity of `M`, so `dFL` keeps the base component of `X`.
    have hX1 : (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v X).1 = X.1 :=
      DFunLike.congr_fun (fst_comp_mfderiv_legendreMap hL (by simp) v) X
    -- The canonical form pairs a tangent vector with a vertical covector by `β(dπ ξ)`.
    have hω : ∀ a b : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L v),
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) (legendreMap L v) a b =
          b.2 a.1 - a.2 b.1 := fun a b ↦
      (CotangentBundle.eval₂_symplecticForm _ a b).trans
        (strongDualCotangentSymplecticForm_apply a b)
    have h := hX Y
    rw [mvfderiv_lagrangianEnergy_vertical hL (by simp) v u,
      ← mpullback_legendreMap_symplecticForm hL,
      SmoothForm.eval₂_mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl), hω, hY,
      CotangentBundle.continuousLinearMapAt_trivializationAt_self, hX1] at h
    simp only [map_zero, sub_zero] at h
    rw [Bundle.mfderiv_proj]
    exact h
  -- The fibre Hessian is symmetric, so `Hess (dπ X) = Hess v`, and it is injective.
  obtain ⟨e, he⟩ := hv
  refine e.injective ?_
  rw [← ContinuousLinearEquiv.coe_coe, he]
  ext u
  rw [fiberHessian_apply_comm hL (by simp), key, fiberHessian_apply_comm hL (by simp)]

namespace IsRegularLagrangian

variable (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
  {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
include hreg

/-- **The Lagrangian vector field is second order.** For a smooth regular Lagrangian, every
Hamiltonian vector field `X` of the energy for the Cartan two-form satisfies `dπ (X v) = v`. -/

theorem mfderiv_proj_eq_snd_of_isHamiltonianVectorField
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v (X v) = v.2 :=
  mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm hL (isRegularLagrangian_iff.1 hreg v)
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hX v)

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]

end IsRegularLagrangian

namespace IsHyperregularLagrangian

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]
  (h : IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
include hL

end IsHyperregularLagrangian

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

variable [I.Boundaryless]

/-- The Euler–Lagrange equations in the tangent-bundle chart at the current point of a local
integral curve of the Lagrangian vector field. -/

private theorem IsRegularLagrangian.eulerLagrange_extChartAt_self_of_isMIntegralCurveAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : IsMIntegralCurveAt γ X t) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent (γ t) (γ s)).1)
        (extChartAt I.tangent (γ t) (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent (γ t)).symm
          ((extChartAt I.tangent (γ t) (γ s)).1, u))) (extChartAt I.tangent (γ t) (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent (γ t)).symm
          (y, (extChartAt I.tangent (γ t) (γ t)).2))) (extChartAt I.tangent (γ t) (γ t)).1) t := by
  set Φ := extChartAt I.tangent (γ t)
  have hchart : HasDerivAt (fun s ↦ ((Φ (γ s)).1, (Φ (γ s)).2)) (X (γ t)) t :=
    Manifold.hasDerivAt_extChartAt_comp_curve hγ.hasMFDerivAt
  -- The base component of `X (γ t)` is `γ t` itself, which is its own fibre coordinate.
  have hX₁ : (X (γ t)).1 = (Φ (γ t)).2 := by
    have h := hreg.mfderiv_proj_eq_snd_of_isHamiltonianVectorField hL hX (γ t)
    rw [Bundle.mfderiv_proj] at h
    rw [Manifold.extChartAt_tangent_self_snd, ← h]
    -- `dπ` is the first projection of `E × E`, read on the tangent space of `TM`.
    rfl
  exact eulerLagrange_of_hasDerivAt_of_symplecticForm (L := L ∘ Φ.symm)
    (((hL (γ t)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hX₁ fun W ↦
    (eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap hL (γ t) _ W).symm.trans
      ((SmoothTwoForm.isHamiltonianVectorField_iff.1 hX (γ t) W).trans
        (DFunLike.congr_fun (mvfderiv_lagrangianEnergy_eq_fderiv hL (by simp) (γ t)) W))

/-- **Integral curves of the Lagrangian vector field solve the Euler–Lagrange equations in every
chart.** Let `L` be a smooth regular Lagrangian on a boundaryless manifold, and let `γ` be an
integral curve, defined near `t`, of a Hamiltonian vector field `X` of the energy for the Cartan
two-form. Read `γ` in the tangent-bundle chart at any `w₀` whose source contains `γ t`, with
coordinates `(q s, v s)`, and let `ℓ = L ∘ (chart at w₀)⁻¹` be the local Lagrangian. Then
`q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`. -/

theorem IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : IsMIntegralCurveAt γ X t) (w₀ : TangentBundle I M)
    (ht : γ t ∈ (extChartAt I.tangent w₀).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t := by
  -- The equations hold in the chart `Φ` at `γ t`. Near `t` the coordinates in `Φ` and in the chart
  -- `Ψ` at `w₀` are related by the tangent map of the change of base charts, which carries the
  -- equations from `Φ` to `Ψ`.
  obtain ⟨hq, hEL⟩ := hreg.eulerLagrange_extChartAt_self_of_isMIntegralCurveAt hL hX hγ
  set Ψ := extChartAt I.tangent w₀
  set Φ := extChartAt I.tangent (γ t)
  -- The changes of base charts between the two tangent charts, in both directions.
  set φ := extChartAt I (γ t).proj ∘ (extChartAt I w₀.proj).symm
  set ψ := extChartAt I w₀.proj ∘ (extChartAt I (γ t).proj).symm
  have htΦ : γ t ∈ Φ.source := mem_extChartAt_source _
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ Ψ.source ∧ γ s ∈ Φ.source :=
    hγ.hasMFDerivAt.continuousAt.eventually
      (Filter.inter_mem (extChartAt_source_mem_nhds' ht) (extChartAt_source_mem_nhds' htΦ))
  have hΦ : ∀ᶠ s in 𝓝 t, Φ (γ s) = (φ (Ψ (γ s)).1, fderiv ℝ φ (Ψ (γ s)).1 (Ψ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.1 hs.2
  have hΨ : ∀ᶠ s in 𝓝 t, Ψ (γ s) = (ψ (Φ (γ s)).1, fderiv ℝ ψ (Φ (γ s)).1 (Φ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.2 hs.1
  have hbase₀ : (γ t).proj ∈ (extChartAt I w₀.proj).source :=
    ((Bundle.mem_extChartAt_source_iff w₀ (γ t)).1 ht).2
  have hbase : (γ t).proj ∈ (extChartAt I (γ t).proj).source := mem_extChartAt_source _
  -- Both changes of base charts are smooth at the relevant points.
  have hψ : ContDiffAt ℝ ∞ ψ (Φ (γ t)).1 :=
    contDiffAt_ext_coord_change _ _ (PartialEquiv.mem_symm_trans_source _ hbase hbase₀)
  have hφ : ContDiffAt ℝ ∞ φ (Ψ (γ t)).1 :=
    contDiffAt_ext_coord_change _ _ (PartialEquiv.mem_symm_trans_source _ hbase₀ hbase)
  -- The base coordinate in the chart at `w₀` has velocity the fibre coordinate there.
  have hq₀ : HasDerivAt (fun s ↦ (Ψ (γ s)).1) (Ψ (γ t)).2 t := by
    have h := (hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hq rfl
    have hΨt := hΨ.self_of_nhds
    rw [hΨt]
    exact h.congr_of_eventuallyEq (hΨ.mono fun s hs ↦ congrArg Prod.fst hs)
  refine ⟨hq₀, ?_⟩
  -- The Euler–Lagrange equation in the chart at `γ t` transfers to the chart at `w₀` along the
  -- change of coordinates `φ`, whose tangent map relates the two local Lagrangians.
  refine eulerLagrange_of_comp (L := fun _ ↦ L ∘ Ψ.symm) (L' := fun _ ↦ L ∘ Φ.symm) hq₀
    (hφ.of_le (by norm_num)) ?_ ?_ ?_
  · filter_upwards [hev] with s hs
    exact (Manifold.extChartAt_tangent_symm_eventuallyEq hs.1 hs.2).fun_comp L
  · have hsmooth : ∀ᶠ y in 𝓝 (Φ (γ t)), ContDiffAt ℝ 2 (L ∘ Φ.symm) y :=
      ((hL (γ t)).contDiffAt_comp_extChartAt_symm.of_le (by norm_num)).eventually (by simp)
    filter_upwards
      [((continuousAt_extChartAt (γ t)).comp hγ.hasMFDerivAt.continuousAt).eventually hsmooth, hΦ]
      with s hs hs'
    rw [← hs']
    exact hs.differentiableAt (by norm_num)
  · have hEq : (fun s ↦ fderiv ℝ (fun u ↦ (L ∘ Φ.symm) (φ (Ψ (γ s)).1, u))
        (fderiv ℝ φ (Ψ (γ s)).1 (Ψ (γ s)).2)) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (fun u ↦ L (Φ.symm ((Φ (γ s)).1, u))) (Φ (γ s)).2 :=
      hΦ.mono fun s hs ↦ by simp only [hs, Function.comp_apply]
    have ht' := hΦ.self_of_nhds
    rw [Prod.ext_iff] at ht'
    simp only [ht'.1, ht'.2] at hEL
    exact hEL.congr_of_eventuallyEq hEq

end Chart

