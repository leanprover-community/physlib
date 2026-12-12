module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.CanonicalForm
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import PhyslibAlpha.Mathematics.LinearAlgebra.SymplecticForm
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.BilinearForm
public section


open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Legendre map** of a Lagrangian `L : E × E → ℝ` on a linear configuration space,
`(q, v) ↦ (q, ∂_v L(q, v))`, with values in the linear cotangent space `E × E'`. -/

noncomputable def linearLegendreMap (L : E × E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.1, fderiv ℝ (fun v ↦ L (x.1, v)) x.2)

@[simp]

theorem linearLegendreMap_fst (L : E × E → ℝ) (x : E × E) : (linearLegendreMap L x).1 = x.1 :=
  (rfl)

@[simp]

theorem linearLegendreMap_snd (L : E × E → ℝ) (x : E × E) :
    (linearLegendreMap L x).2 = fderiv ℝ (fun v ↦ L (x.1, v)) x.2 :=
  (rfl)

/-- **The Legendre map of a `C²` Lagrangian is differentiable.** Near a point where `L` is `C²`,
the momentum `∂_v L` is the restriction of `dL` to the velocity factor. -/

theorem differentiableAt_linearLegendreMap {L : E × E → ℝ} {x : E × E}
    (hL : ContDiffAt ℝ 2 L x) : DifferentiableAt ℝ (linearLegendreMap L) x := by
  have hmom : (fun y ↦ (linearLegendreMap L y).2) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ L y).comp (ContinuousLinearMap.inr ℝ E E) := by
    filter_upwards [hL.eventually (by simp)] with y hy
    rw [linearLegendreMap_snd]
    exact fderiv_slice_right (hy.differentiableAt (by norm_num))
  have hF : DifferentiableAt ℝ (fun y ↦ (linearLegendreMap L y).2) x :=
    (((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_comp
      (differentiableAt_const _)).congr_of_eventuallyEq hmom
  exact differentiableAt_fst.prodMk hF

/-- **The Euler–Lagrange equation of the Lagrangian vector field, pointwise.** Let `L` be `C²` at
`x = (q, v)` and let `X` be a vector with base component `X.1 = v` solving the Lagrangian equation
`ω(dFL X, dFL W) = dE_L(W)` for every `W`, where `ω` is the canonical symplectic form of `E × E'`.
Then the momentum changes along `X` by the force: `d(∂_v L)(X) = ∂_q L(q, v)`. -/

theorem snd_fderiv_linearLegendreMap_apply_eq_of_symplecticForm {L : E × E → ℝ} {x X : E × E}
    (hL : ContDiffAt ℝ 2 L x) (hX₁ : X.1 = x.2)
    (hX : ∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) x X)
      (fderiv ℝ (linearLegendreMap L) x W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) x W) :
    (fderiv ℝ (linearLegendreMap L) x X).2 = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 := by
  have hF : DifferentiableAt ℝ (fun y ↦ (linearLegendreMap L y).2) x :=
    (differentiableAt_linearLegendreMap hL).snd
  have hLd : DifferentiableAt ℝ L x := hL.differentiableAt (by norm_num)
  have hFL : HasFDerivAt (linearLegendreMap L)
      ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ (fun y ↦ (linearLegendreMap L y).2) x)) x :=
    hasFDerivAt_fst.prodMk hF.hasFDerivAt
  have hE : HasFDerivAt (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) _ x :=
    (hF.hasFDerivAt.clm_apply hasFDerivAt_snd).sub hLd.hasFDerivAt
  -- Pair `X` with the horizontal vector `(b, 0)`: the mixed second derivatives of `L` along `b`
  -- occur on both sides and cancel, as `X.1 = v`, leaving `d(∂_v L)(X) b = ∂_q L b`.
  ext b
  have h := hX (b, 0)
  rw [hFL.fderiv, hE.fderiv, strongDualCotangentSymplecticForm_apply] at h
  have hslice : fderiv ℝ L x (b, 0) = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 b := by
    rw [fderiv_slice_left hLd]
    simp only [coe_comp, Function.comp_apply, inl_apply]
  simp only [ContinuousLinearMap.prod_apply, coe_fst', coe_snd', sub_apply, add_apply, comp_apply,
    map_zero, flip_apply, hslice, hX₁] at h
  rw [hFL.fderiv]
  simp only [ContinuousLinearMap.prod_apply]
  linarith

/-- **Integral curves of the Lagrangian vector field satisfy the Euler–Lagrange equation.** Let
`L` be `C²` at `(q t, v t)`, and let the curve `s ↦ (q s, v s)` have velocity `X` at `t`, where
`X.1 = v t` and `X` solves the Lagrangian equation `ω(dFL X, dFL W) = dE_L(W)` for every `W`. Then
`q'(t) = v(t)` and `d/dt ∂_v L(q, v) = ∂_q L(q, v)` at `t`. -/

theorem eulerLagrange_of_hasDerivAt_of_symplecticForm {L : E × E → ℝ} {q v : ℝ → E} {X : E × E}
    {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t)) (hγ : HasDerivAt (fun s ↦ (q s, v s)) X t)
    (hX₁ : X.1 = v t)
    (hX : ∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) (q t, v t) X)
      (fderiv ℝ (linearLegendreMap L) (q t, v t) W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) (q t, v t) W) :
    HasDerivAt q (v t) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t := by
  refine ⟨hX₁ ▸ hγ.fst, ?_⟩
  have h : HasDerivAt (fun s ↦ linearLegendreMap L (q s, v s))
      (fderiv ℝ (linearLegendreMap L) (q t, v t) X) t :=
    (differentiableAt_linearLegendreMap hL).hasFDerivAt.comp_hasDerivAt_of_eq t hγ rfl
  rw [← snd_fderiv_linearLegendreMap_apply_eq_of_symplecticForm hL hX₁ hX]
  exact h.snd

variable [FiniteDimensional ℝ E]

section KineticSubPotential

open InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable [CompleteSpace F]

end KineticSubPotential

