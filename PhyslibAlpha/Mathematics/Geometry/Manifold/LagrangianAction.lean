/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.Variation
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.CurveLift
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ParametricIntegral
public import PhyslibAlpha.Mathematics.Calculus.LagrangianAction
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Parametric
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.ContMDiff.Atlas
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.ContMDiff.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Deriv
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LebesgueNumber

/-!

# The action of a Lagrangian on a manifold and Hamilton's principle

The action of a time-dependent Lagrangian along curves in a manifold and Hamilton's principle of
stationary action, read in charts.

## i. Overview

Let `M` be a smooth manifold without boundary. It is the configuration space of a mechanical
system. A possibly time-dependent Lagrangian is a function `L : ℝ → TM → ℝ` on its tangent bundle.
The action of a curve `γ : ℝ → M` between the times `a` and `b` is

`S(γ) = ∫_a^b L(t, γ'(t)) dt` (`Manifold.lagrangianAction`).

It is the integral of `L` along the velocity lift `t ↦ γ'(t) ∈ T_{γ t} M`. A curve is a
stationary point of the action among `C^n` variations (`Manifold.IsActionStationary`) when it is
`C^n` on `[a, b]` and the action of every `C^n` variation of `γ` with fixed endpoints
(`Manifold.IsFixedEndpointVariation`) has derivative zero at `s = 0`. This is the manifold
version of `IsActionStationary`, whose configuration space is a normed space.

The Euler–Lagrange equations of `L` are read in charts. For a point `w₀` of `TM` let `ψ` be the
extended chart of `M` at `w₀.proj` and `Φ` the chart of `TM` at `w₀`. The chart `Φ` reads a
tangent vector `v ∈ T_x M` as `(ψ x, Dψ_x v)`. The local Lagrangian is
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`. A curve `γ` is read as the chart curve `q = ψ ∘ γ`, whose velocity
lift reads as `(q, q')` (`Manifold.extChartAt_tangent_curveVelocityLift`). Along a curve that
stays in the source of `ψ` the action of `γ` is therefore the action of `q` for `ℓ`
(`Manifold.lagrangianAction_eq_lagrangianAction_extChartAt`). The Euler–Lagrange equations of `γ`
in the chart are those of `q` for `ℓ`:

`d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')`.

Hamilton's principle holds for `2 ≤ n ≤ ∞` and a Lagrangian `L` jointly `C²` along the velocity of
the curve. A stationary point of the action solves the Euler–Lagrange equations at every time
strictly between `a` and `b` in every chart whose source contains the curve at that time
(`Manifold.IsActionStationary.eulerLagrange_extChartAt`). The proof tests stationarity against the
chart variations `Manifold.chartVariation`. They push `γ` in a coordinate direction `e` with a bump
profile `φ` supported in a small parameter ball. Over that ball their actions are the actions of
the chart curves `q + s φ e`. Outside it they are the action of `γ`. The normed first variation
formula `Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction_modelSpace` and the
fundamental lemma `eulerLagrange_of_forall_integral_smul_eq_zero` then give the equations on the
ball.

Conversely a `C^n` curve that stays in the source of one chart and solves the Euler–Lagrange
equations of that chart strictly between `a` and `b` is a stationary point of the action
(`Manifold.isActionStationary_of_eulerLagrange_extChartAt`). Every fixed-endpoint variation stays
in the chart for `s` near `0` and reads there as a fixed-endpoint variation of `q`. For such curves
stationarity is equivalent to the Euler–Lagrange equations in the chart
(`Manifold.isActionStationary_iff_eulerLagrange_extChartAt`).

The equations are local. The necessary and the sufficient condition both hold for every curve
however many charts it crosses. A `C^n` curve that solves the Euler–Lagrange
equations at every time strictly between `a` and `b` in every chart whose source contains the curve
at that time is a stationary point of the action
(`Manifold.isActionStationary_of_forall_eulerLagrange_extChartAt`). Stationarity is equivalent to
these equations (`Manifold.isActionStationary_iff_forall_eulerLagrange_extChartAt`).

The proof uses the first variation of the manifold action. Along a `C²` variation `F` the action is
differentiable at `s = 0` with derivative the integral of the derivative at `s = 0` of the action
density `L(t, (F s)'(t))` (`Manifold.hasDerivAt_lagrangianAction`). Let `a ≤ c < d ≤ b` and let a
curve stay in one chart along `[c, d]`. If it is stationary between `a` and `d` and between `c` and
`b` then it is stationary between `a` and `b`. A cutoff `χ` in time and blending in the chart along
`[c, d]` split a variation `F` between `a` and `b` into two variations `G` and `H`. The variation
`G` equals `F` before `c` and the curve after `d`. The variation `H` equals the curve before `c` and
`F` after `d`. In the chart `ψ ∘ G + ψ ∘ H = ψ ∘ F + ψ ∘ γ`. So at every time the derivative of the
action density of `F` is the sum of those of `G` and `H`, whose integrals vanish by stationarity.
Covering `[a, b]` by overlapping intervals that each lie inside one chart and applying Hamilton's
principle in one chart then gives the sufficient condition.

## ii. Key results

- `Manifold.lagrangianAction` : The action `∫_a^b L(t, γ'(t)) dt` of a curve.
- `Manifold.lagrangianAction_eq_lagrangianAction_extChartAt` : The action of a curve in one chart
  is the action of its chart curve for the local Lagrangian.
- `Manifold.hasDerivAt_lagrangianAction` : The first variation of the action.
- `Manifold.IsActionStationary` : A stationary point of the action among `C^n` variations with
  fixed endpoints.
- `Manifold.isActionStationary_of_eulerLagrange_extChartAt` : A curve in one chart that solves the
  Euler–Lagrange equations of that chart is a stationary point of the action.
- `Manifold.IsActionStationary.eulerLagrange_extChartAt` : Stationary points of the action solve
  the Euler–Lagrange equations in every chart.
- `Manifold.isActionStationary_iff_eulerLagrange_extChartAt` : Hamilton's principle for curves in
  one chart.
- `Manifold.isActionStationary_of_forall_eulerLagrange_extChartAt` : A curve that solves the
  Euler–Lagrange equations in every chart is a stationary point of the action.
- `Manifold.isActionStationary_iff_forall_eulerLagrange_extChartAt` : Hamilton's principle for
  curves crossing any number of charts.

## iii. Table of contents

- A. The action
- B. Reading the action in a chart
- C. The first variation of the action
- D. Stationary points of the action
- E. Hamilton's principle in a chart
- F. Chart variations and the action
- G. Hamilton's principle
- H. Hamilton's principle along several charts

## iv. References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 12 and 19.
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 7.1 and 8.1.
- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Manifold`.

-/

@[expose] public section

open Bundle Filter Function Metric MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ## A. The action -/

variable (I) in
/-- The action of a time-dependent Lagrangian `L : ℝ → TM → ℝ` along a curve `γ` in `M` between
the times `a` and `b`: the integral `∫_a^b L(t, γ'(t)) dt` of `L` along the velocity lift
`t ↦ γ'(t) ∈ T_{γ t} M` (`Manifold.curveVelocityLift`). -/
def lagrangianAction (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L t (curveVelocityLift I γ t)

theorem lagrangianAction_def (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    lagrangianAction I L γ a b = ∫ t in a..b, L t (curveVelocityLift I γ t) :=
  (rfl)

@[simp]
theorem lagrangianAction_same (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a : ℝ) :
    lagrangianAction I L γ a a = 0 :=
  intervalIntegral.integral_same

theorem lagrangianAction_symm (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    lagrangianAction I L γ b a = -lagrangianAction I L γ a b :=
  intervalIntegral.integral_symm a b

/-- The action is additive over consecutive time intervals. -/
theorem lagrangianAction_add_lagrangianAction {L : ℝ → TangentBundle I M → ℝ} {γ : ℝ → M}
    {a b c : ℝ} (hab : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I γ t)) volume a b)
    (hbc : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I γ t)) volume b c) :
    lagrangianAction I L γ a b + lagrangianAction I L γ b c = lagrangianAction I L γ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-! ## B. Reading the action in a chart -/

/-- The action in a chart. If a curve `c` is differentiable at every time of `[a, b]` and
stays in the source of the extended chart `ψ` at `w₀.proj`, then its action is the action
(`lagrangianAction`) of the chart curve `ψ ∘ c` for the local Lagrangian
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, where `Φ` is the tangent-bundle chart at `w₀`. -/
theorem lagrangianAction_eq_lagrangianAction_extChartAt [IsManifold I 1 M]
    {L : ℝ → TangentBundle I M → ℝ} {c : ℝ → M} {a b : ℝ}
    (hc : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (w₀ : TangentBundle I M)
    (hsrc : ∀ t ∈ uIcc a b, c t ∈ (extChartAt I w₀.proj).source) :
    lagrangianAction I L c a b =
      _root_.lagrangianAction (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
        (extChartAt I w₀.proj ∘ c) a b := by
  rw [lagrangianAction_def, _root_.lagrangianAction_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Function.comp_apply, ← extChartAt_tangent_curveVelocityLift (hc t ht) w₀ (hsrc t ht),
    (extChartAt I.tangent w₀).left_inv (by simpa [extChartAt_source] using hsrc t ht)]

/-! ## C. The first variation of the action -/

/-- The first variation of the action. Let the uncurried family `(s, t) ↦ F s t` be `C²` at
every point of `{0} × [a, b]`, and let `L` be jointly `C¹` at `(t, (F 0)'(t))` for every
`t ∈ [a, b]`. Then the action of `F s` between `a` and `b` is differentiable at `s = 0`, with
derivative the integral over `[a, b]` of the derivative at `s = 0` of the action density
`L(t, (F s)'(t))`, which is interval integrable. The action density is jointly `C¹` in `(s, t)`
along `{0} × [a, b]`, since the velocities of the curves of a `C²` family form a `C¹` map into the
tangent bundle (`ContMDiffAt.contMDiffAt_curveVelocity_snd`). -/
theorem hasDerivAt_lagrangianAction [IsManifold I 1 M] {L : ℝ → TangentBundle I M → ℝ}
    {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hL : ∀ t ∈ uIcc a b, ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 1 (uncurry L)
      (t, curveVelocityLift I (F 0) t)) :
    IntervalIntegrable (fun t ↦ deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0) volume a b ∧
      HasDerivAt (fun s ↦ lagrangianAction I L (F s) a b)
        (∫ t in a..b, deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0) 0 := by
  -- The action density `D (s, t) = L(t, (F s)'(t))` is jointly `C¹` along `{0} × [a, b]`.
  set D : ℝ × ℝ → ℝ := fun z ↦ L z.2 (curveVelocityLift I (F z.1) z.2)
  have hDc : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 D (0, t) := fun t ht ↦ by
    have hv : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
        (fun z : ℝ × ℝ ↦ curveVelocityLift I (F z.1) z.2) (0, t) :=
      by simpa only [curveVelocityLift_apply] using
        (hF t ht).contMDiffAt_curveVelocity_snd (m := 1) (by norm_num)
    exact contMDiffAt_iff_contDiffAt.1 <| (hL t ht).comp (0, t)
      (contDiff_snd.contMDiff.contMDiffAt.prodMk hv)
  have hU : IsOpen {z : ℝ × ℝ | ContDiffAt ℝ 1 D z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨hint, hder⟩ := hasDerivAt_intervalIntegral_of_contDiffOn hU
    (fun z hz ↦ (hz : ContDiffAt ℝ 1 D z).contDiffWithinAt) (x₀ := 0) (a := a) (b := b)
    (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hDc t ht)
  have hcongr : EqOn (fun t ↦ fderiv ℝ D (0, t) (1, 0))
      (fun t ↦ deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0) (uIcc a b) := fun t ht ↦
    fderiv_apply_mk_one_zero ((hDc t ht).differentiableAt one_ne_zero)
  exact ⟨hint.congr fun t ht ↦ hcongr (uIoc_subset_uIcc ht),
    hder.congr_deriv (intervalIntegral.integral_congr hcongr)⟩

/-! ## D. Stationary points of the action -/

variable (I) in
/-- A curve `γ` in `M` is a stationary point of the action of `L` among `C^n` variations
between the times `a` and `b` when it is `C^n` at every point of `[a, b]` and every `C^n` variation
of `γ` with fixed endpoints (`Manifold.IsFixedEndpointVariation`) leaves the action
stationary to first order: the action of `F s` has derivative `0` at `s = 0`. This is the manifold
version of `IsActionStationary`. -/
structure IsActionStationary (n : WithTop ℕ∞) (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M)
    (a b : ℝ) : Prop where
  /-- A stationary point of the action among `C^n` variations is `C^n` on `[a, b]`. -/
  contMDiffAt : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t
  /-- The action of a `C^n` fixed-endpoint variation of a stationary point has derivative `0` at
  `s = 0`. -/
  hasDerivAt : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
    HasDerivAt (fun s ↦ lagrangianAction I L (F s) a b) 0 0

/-- Stationarity of the action does not depend on the order of the endpoints. -/
theorem IsActionStationary.symm {n : WithTop ℕ∞} {L : ℝ → TangentBundle I M → ℝ} {γ : ℝ → M}
    {a b : ℝ} (h : IsActionStationary I n L γ a b) : IsActionStationary I n L γ b a := by
  refine ⟨fun t ht ↦ h.contMDiffAt t (uIcc_comm b a ▸ ht), fun {F} hF0 hF ↦ ?_⟩
  have hF' : IsFixedEndpointVariation I n F a b :=
    ⟨fun t ht ↦ hF.contMDiffAt t (uIcc_comm a b ▸ ht), hF.eventually_apply_right,
      hF.eventually_apply_left⟩
  have hfun : (fun s ↦ lagrangianAction I L (F s) b a) = -fun s ↦ lagrangianAction I L (F s) a b :=
    funext fun s ↦ lagrangianAction_symm L (F s) a b
  simpa [hfun] using (h.hasDerivAt hF0 hF').neg

/-! ## E. Hamilton's principle in a chart -/

section Boundaryless

variable [I.Boundaryless] [IsManifold I ∞ M] {L : ℝ → TangentBundle I M → ℝ}

/-- A Lagrangian on `ℝ × TM`, read in a tangent-bundle chart, is `C²` at every point of the chart
target at which it is jointly `C²`. -/
theorem contDiffAt_uncurry_comp_extChartAt_tangent_symm (w₀ : TangentBundle I M) {t : ℝ}
    {y : E × E} (hy : y ∈ (extChartAt I.tangent w₀).target)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, (extChartAt I.tangent w₀).symm y)) :
    ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y)) (t, y) := by
  refine (hL.contDiffAt_comp_extChartAt_symm_of_mem_target (x := (t, w₀)) (w := (t, y))
    (by rw [extChartAt_prod, PartialEquiv.prod_target]; exact ⟨by simp, hy⟩)).congr_of_eventuallyEq
    (.of_forall fun z ↦ ?_)
  rw [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id]
  rfl

/-- Along a curve differentiable at `t` and passing through the source of the extended chart at
`w₀.proj` at time `t`, a Lagrangian jointly `C²` at the velocity, read in the tangent-bundle chart
at `w₀`, is `C²` at the coordinates of the velocity. -/
theorem contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt
    (w₀ : TangentBundle I M) {c : ℝ → M} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t)
    (hsrc : c t ∈ (extChartAt I w₀.proj).source)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I c t)) :
    ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
      (t, ((extChartAt I w₀.proj ∘ c) t, deriv (extChartAt I w₀.proj ∘ c) t)) := by
  have hsrc' := curveVelocityLift_mem_extChartAt_tangent_source w₀ hsrc
  have hmem := (extChartAt I.tangent w₀).map_source hsrc'
  rw [extChartAt_tangent_curveVelocityLift hc w₀ hsrc] at hmem
  refine contDiffAt_uncurry_comp_extChartAt_tangent_symm w₀ hmem ?_
  rwa [Function.comp_apply, ← extChartAt_tangent_curveVelocityLift hc w₀ hsrc,
    (extChartAt I.tangent w₀).left_inv hsrc']

/-- Hamilton's principle in a chart: sufficiency. For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every
point of `[a, b]`, staying in the source of the extended chart `ψ` at `w₀.proj`, and let `L` be
jointly `C²` at `(t, γ'(t))` for every `t ∈ [a, b]`. If the chart curve `q = ψ ∘ γ` solves the
Euler–Lagrange equations of the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, for the
tangent-bundle chart `Φ` at `w₀`, at every time strictly between `a` and `b`, then `γ` is a
stationary point of the action among `C^n` variations with fixed endpoints. -/
theorem isActionStationary_of_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (w₀ : TangentBundle I M) (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I w₀.proj).source)
    (hEL : ∀ t ∈ uIoo a b, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
        (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
      (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
        (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t) :
    IsActionStationary I n L γ a b := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := one_le_two.trans hn
  have : IsManifold I n M := IsManifold.of_le hn'
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (extChartAt I w₀.proj ∘ γ) t := fun t ht ↦
    (hγ t ht).contDiffAt_extChartAt_comp (hsrc t ht)
  have hL' := fun t ht ↦ contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
    (((hγ t ht).of_le h1n).mdifferentiableAt one_ne_zero) (hsrc t ht) (hL t ht)
  have hstat := (_root_.isActionStationary_iff_eulerLagrange hn hn' hq hL').2 hEL
  refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
  -- Read the variation in the chart: `Q s t = ψ (F s t)` is a fixed-endpoint variation of `q`.
  set Q : ℝ → ℝ → E := fun s t ↦ extChartAt I w₀.proj (F s t) with hQdef
  have hQ0 : Q 0 = extChartAt I w₀.proj ∘ γ := by
    rw [← hF0]
    rfl
  have hQ : Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) n Q a b :=
    ⟨fun t ht ↦ (contMDiffAt_extChartAt' (by simpa [hF0] using hsrc t ht)).comp (0, t)
        (hF.contMDiffAt t ht),
      hF.eventually_apply_left.mono fun s hs ↦ by simp only [hQdef, hs],
      hF.eventually_apply_right.mono fun s hs ↦ by simp only [hQdef, hs]⟩
  -- For `s` near `0`, every curve `F s` is differentiable on `[a, b]` and stays in the chart, so
  -- its action is the action of `Q s` for the local Lagrangian.
  have hP : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc a b,
      F s t ∈ (extChartAt I w₀.proj).source ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) t :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      (eventually_mdifferentiableAt_mem_extChartAt_source (hF.contMDiffAt t ht)
        (by positivity) (by simpa [hF0] using hsrc t ht)).mono fun z hz ↦ ⟨hz.2, hz.1⟩
  have hev : (fun s ↦ lagrangianAction I L (F s) a b) =ᶠ[𝓝 0]
      fun s ↦ _root_.lagrangianAction
        (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y)) (Q s) a b :=
    hP.mono fun s hs ↦ lagrangianAction_eq_lagrangianAction_extChartAt (fun t ht ↦ (hs t ht).2) w₀
      fun t ht ↦ (hs t ht).1
  exact (hstat.hasDerivAt hQ0 hQ).congr_of_eventuallyEq hev

/-! ## F. Chart variations and the action -/

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Let `a ≤ b` and let the closed ball of radius `δ > 0` about `t₀` lie in `(a, b)`. If a curve
`c` has the velocity of a curve `γ`, `C¹` on `[a, b]`, at every time of `[a, b]` outside the open
ball, `L` is continuous at the velocity of `γ` along `[a, b]`, and the action density of `c` agrees
on the closed ball with a function `g` continuous there, then the action of `c` between `a` and `b`
is the action of `γ` outside the ball plus the integral of `g` over the ball. -/
theorem lagrangianAction_eq_add_add_of_eqOn [IsManifold I 1 M] {c γ : ℝ → M}
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hsub : closedBall t₀ δ ⊆ uIoo a b)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hL : ∀ t ∈ uIcc a b, ContinuousAt (uncurry L) (t, curveVelocityLift I γ t))
    (hout : ∀ t ∈ uIcc a b, δ ≤ |t - t₀| → curveVelocityLift I c t = curveVelocityLift I γ t)
    {g : ℝ → ℝ} (hmid : EqOn (fun t ↦ L t (curveVelocityLift I c t)) g (uIcc (t₀ - δ) (t₀ + δ)))
    (hgc : ContinuousOn g (uIcc (t₀ - δ) (t₀ + δ))) :
    lagrangianAction I L c a b = lagrangianAction I L γ a (t₀ - δ) +
      (∫ t in (t₀ - δ)..(t₀ + δ), g t) + lagrangianAction I L γ (t₀ + δ) b := by
  have hmem : ∀ t ∈ closedBall t₀ δ, a < t ∧ t < b := fun t ht ↦ by
    have := hsub ht
    rwa [uIoo_of_le hab] at this
  have hlo := (hmem (t₀ - δ) (by rw [Real.closedBall_eq_Icc]; constructor <;> linarith)).1
  have hhi := (hmem (t₀ + δ) (by rw [Real.closedBall_eq_Icc]; constructor <;> linarith)).2
  have hlo' : t₀ - δ ∈ uIcc a b := by rw [uIcc_of_le hab]; constructor <;> linarith
  have hhi' : t₀ + δ ∈ uIcc a b := by rw [uIcc_of_le hab]; constructor <;> linarith
  -- Outside the ball the action density of `c` is the density of `γ`, which is continuous.
  have hf₀c : ContinuousOn (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc a b) := fun t ht ↦
    (ContinuousAt.comp (f := fun r ↦ (r, curveVelocityLift I γ r)) (x := t) (hL t ht)
      (continuousAt_id.prodMk
      ((hγ t ht).contMDiffAt_curveVelocityLift (m := 0) (by simp)).continuousAt)
      ).continuousWithinAt
  have hleft : EqOn (fun t ↦ L t (curveVelocityLift I c t))
      (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc a (t₀ - δ)) := fun t ht ↦ by
    rw [uIcc_of_le hlo.le] at ht
    simp only [hout t (uIcc_subset_uIcc left_mem_uIcc hlo' (by rwa [uIcc_of_le hlo.le]))
      (le_abs.2 (Or.inr (by linarith [ht.2])))]
  have hright : EqOn (fun t ↦ L t (curveVelocityLift I c t))
      (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc (t₀ + δ) b) := fun t ht ↦ by
    rw [uIcc_of_le hhi.le] at ht
    simp only [hout t (uIcc_subset_uIcc hhi' right_mem_uIcc (by rwa [uIcc_of_le hhi.le]))
      (le_abs.2 (Or.inl (by linarith [ht.1])))]
  -- Split the action at the ends of the ball.
  have hi₁ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume a (t₀ - δ) :=
    ((hf₀c.mono (uIcc_subset_uIcc left_mem_uIcc hlo')).congr hleft).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume (t₀ - δ)
      (t₀ + δ) := (hgc.congr hmid).intervalIntegrable
  have hi₃ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume (t₀ + δ) b :=
    ((hf₀c.mono (uIcc_subset_uIcc hhi' right_mem_uIcc)).congr hright).intervalIntegrable
  rw [← lagrangianAction_add_lagrangianAction (hi₁.trans hi₂) hi₃,
    ← lagrangianAction_add_lagrangianAction hi₁ hi₂]
  simp only [lagrangianAction_def]
  rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hmid,
    intervalIntegral.integral_congr hright]

/-- Let the closed ball of radius `δ` about `t₀` lie in `(a, b)`, with `γ` in the source of the
extended chart `ψ` at `w₀.proj` along it, let `γ` be `C^k` on `[a, b]` for some `k ≥ 1`, and let `L`
be jointly `C²` at the velocity of `γ` along `[a, b]`. Then along the closed ball the chart curve
`q = ψ ∘ γ` is `C^k`, and the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, for the
tangent-bundle chart `Φ` at `w₀`, is `C²` at `(t, q t, q' t)`. -/
theorem contDiffAt_chartCurve_and_localLagrangian {k : WithTop ℕ∞} [IsManifold I k M]
    (hk : 1 ≤ k) {γ : ℝ → M} {a b t₀ δ : ℝ} (w₀ : TangentBundle I M)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I k γ t)
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hsub : closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I w₀.proj).source) :
    ∀ t ∈ closedBall t₀ δ, ContDiffAt ℝ k (extChartAt I w₀.proj ∘ γ) t ∧
      ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
        (t, ((extChartAt I w₀.proj ∘ γ) t, deriv (extChartAt I w₀.proj ∘ γ) t)) := fun t ht ↦
  have htab := uIoo_subset_uIcc_self (hsub ht).1
  ⟨(hγ t htab).contDiffAt_extChartAt_comp (hsub ht).2,
    contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
      (((hγ t htab).of_le hk).mdifferentiableAt one_ne_zero) (hsub ht).2 (hL t htab)⟩

/-- The action of a chart variation. Let `a ≤ b`, let `γ` be `C¹` on `[a, b]` and let the
closed ball of radius `δ > 0` about `t₀` lie in `(a, b)`, with `γ` in the source of the extended
chart `ψ` at `w₀.proj` along it, and let `L` be jointly `C²` at the velocity of `γ` along `[a, b]`.
For a `C¹` profile `φ` supported in the open ball, the action of the chart variation `F s` of `γ`
with profile `φ` in the direction `e` is, for `s` near `0`, the action of `γ` outside the ball plus
the action of the displaced chart curve `r ↦ ψ (γ r) + (s φ(r)) • e` over the ball for the local
Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, where `Φ` is the tangent-bundle chart at `w₀`. -/
theorem lagrangianAction_chartVariation_eventuallyEq {γ : ℝ → M}
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (w₀ : TangentBundle I M)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hsub : closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I w₀.proj).source)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφU : tsupport φ ⊆ ball t₀ δ) (e : E) :
    (fun s ↦ lagrangianAction I L (chartVariation I γ w₀.proj (ball t₀ δ) φ e s) a b) =ᶠ[𝓝 0]
      fun s ↦ lagrangianAction I L γ a (t₀ - δ) +
        _root_.lagrangianAction (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
          (fun t ↦ extChartAt I w₀.proj (γ t) + (s * φ t) • e) (t₀ - δ) (t₀ + δ) +
        lagrangianAction I L γ (t₀ + δ) b := by
  set ψ := extChartAt I w₀.proj
  have hball : ∀ t ∈ closedBall t₀ δ, t ∈ uIcc a b ∧ γ t ∈ ψ.source := fun t ht ↦
    ⟨uIoo_subset_uIcc_self (hsub ht).1, (hsub ht).2⟩
  have hJ : ∀ t ∈ ball t₀ δ, γ t ∈ ψ.source := fun t ht ↦ (hball t (ball_subset_closedBall ht)).2
  have hcc : uIcc (t₀ - δ) (t₀ + δ) = closedBall t₀ δ := by
    rw [uIcc_of_le (by linarith), Real.closedBall_eq_Icc]
  -- The chart curve `q = ψ ∘ γ` is `C¹` along the ball, and the local Lagrangian is `C²` at its
  -- velocity.
  have hreg := contDiffAt_chartCurve_and_localLagrangian le_rfl w₀ hγ hL hsub
  -- For `s` near `0`, the displaced points stay in the chart target along the ball, and the action
  -- density of the displaced chart curve is continuous there.
  have hT := eventually_forall_add_smul_mem_extChartAt_target (isCompact_closedBall t₀ δ)
    (fun t ht ↦ (hreg t ht).1.continuousAt) (fun t ht ↦ (hball t ht).2) hφ.continuous e
  have hℓ := eventually_continuousOn_lagrangian_add_smul (isCompact_closedBall t₀ δ)
    (fun t ht ↦ (hreg t ht).1) (fun t ht ↦ (hreg t ht).2) hφ e
  filter_upwards [hT, hℓ] with s hs hsℓ
  set F := chartVariation I γ w₀.proj (ball t₀ δ) φ e s with hF
  set Q : ℝ → E := fun t ↦ ψ (γ t) + (s * φ t) • e
  -- Along the ball, the action density of `F s` is the density of `Q` for the local Lagrangian.
  have hin : ∀ t ∈ closedBall t₀ δ,
      extChartAt I.tangent w₀ (curveVelocityLift I F t) = (Q t, deriv Q t) := fun t ht ↦
    extChartAt_tangent_curveVelocityLift_chartVariation isOpen_ball hJ hφ hφU
      (((hγ t (hball t ht).1)).mdifferentiableAt one_ne_zero) (hball t ht).2 (hs t ht)
  have hmem : ∀ t ∈ closedBall t₀ δ, curveVelocityLift I F t ∈ (extChartAt I.tangent w₀).source :=
    fun t ht ↦ by
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff, curveVelocityLift_proj, hF,
        ← extChartAt_source I]
      by_cases htJ : t ∈ ball t₀ δ
      · rw [chartVariation_of_mem htJ]
        exact ψ.map_target (hs t ht)
      · rw [chartVariation_of_notMem htJ]
        exact (hball t ht).2
  have hmid : EqOn (fun t ↦ L t (curveVelocityLift I F t))
      (fun t ↦ L t ((extChartAt I.tangent w₀).symm (Q t, deriv Q t))) (uIcc (t₀ - δ) (t₀ + δ)) :=
    fun t ht ↦ by
      rw [hcc] at ht
      simp only [← hin t ht, (extChartAt I.tangent w₀).left_inv (hmem t ht)]
  have hgc : ContinuousOn (fun t ↦ L t ((extChartAt I.tangent w₀).symm (Q t, deriv Q t)))
      (uIcc (t₀ - δ) (t₀ + δ)) := by
    rw [hcc]
    exact hsℓ
  rw [_root_.lagrangianAction_def]
  exact lagrangianAction_eq_add_add_of_eqOn hab hδ (fun t ht ↦ (hsub ht).1) hγ
    (fun t ht ↦ (hL t ht).continuousAt)
    (fun t _ ht ↦ curveVelocityLift_chartVariation_of_notMem_tsupport hJ fun h' ↦ by
      have := hφU h'
      rw [mem_ball, Real.dist_eq] at this
      linarith) hmid hgc

/-! ## G. Hamilton's principle -/

/-- Hamilton's principle: stationary curves solve the Euler–Lagrange equations in every
chart. For `2 ≤ n ≤ ∞`, let `γ` be a stationary point of the action of `L` among `C^n`
variations with fixed endpoints between `a` and `b`, and let `L` be jointly `C²` at `(t, γ'(t))`
for every `t ∈ [a, b]`. Then at every time `t₀` strictly between `a` and `b`, and in every
tangent-bundle chart `Φ` at a point `w₀` such that `γ t₀` lies in the source of the extended chart
`ψ` at `w₀.proj`, the chart curve `q = ψ ∘ γ` solves the Euler–Lagrange equations
`d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')` at `t₀` for the local Lagrangian
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`. -/
theorem IsActionStationary.eulerLagrange_extChartAt {n : WithTop ℕ∞} {γ : ℝ → M} {a b : ℝ}
    (h : IsActionStationary I n L γ a b) (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b) (w₀ : TangentBundle I M)
    (hsrc : γ t₀ ∈ (extChartAt I w₀.proj).source) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
        (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
      (fderiv ℝ (fun y ↦ L t₀ ((extChartAt I.tangent w₀).symm
        (y, deriv (extChartAt I w₀.proj ∘ γ) t₀))) (extChartAt I w₀.proj (γ t₀))) t₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact H h.symm (fun t ht ↦ hL t (uIcc_comm b a ▸ ht)) (by rwa [uIoo_comm])
      (le_of_not_ge hab)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, (m : WithTop ℕ∞) = n :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn')
  set ψ := extChartAt I w₀.proj
  set ℓ : ℝ → E × E → ℝ := fun t y ↦ L t ((extChartAt I.tangent w₀).symm y)
  set q : ℝ → E := ψ ∘ γ
  have hγ := h.contMDiffAt
  have hγ₁ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := fun t ht ↦
    (hγ t ht).of_le (one_le_two.trans hn)
  -- A closed parameter ball around `t₀` inside `(a, b)` along which `γ` stays in the chart.
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source (I := I)
    ht₀ (hγ t₀ (uIoo_subset_uIcc_self ht₀)).continuousAt hsrc
  have hcc : uIcc (t₀ - δ) (t₀ + δ) = closedBall t₀ δ := by
    rw [uIcc_of_le (by linarith), Real.closedBall_eq_Icc]
  have hoo : uIoo (t₀ - δ) (t₀ + δ) = ball t₀ δ := by
    rw [uIoo_of_le (by linarith), Real.ball_eq_Ioo]
  have hreg := contDiffAt_chartCurve_and_localLagrangian one_le_two w₀
    (fun t ht ↦ (hγ t ht).of_le hn) hL hsub
  have hq₂ : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ), ContDiffAt ℝ 2 q t := fun t ht ↦
    (hreg t (hcc ▸ ht)).1
  have hL' : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ), ContDiffAt ℝ 2 (uncurry ℓ) (t, (q t, deriv q t)) :=
    fun t ht ↦ (hreg t (hcc ▸ ht)).2
  -- By the fundamental lemma, it suffices to test the Euler–Lagrange expression of `q` on the ball
  -- against `φ e`, for smooth `φ` supported in the ball.
  refine _root_.eulerLagrange_of_forall_integral_smul_eq_zero hq₂ hL' ?_ t₀
    (by rw [hoo]; exact mem_ball_self hδ)
  intro φ hφ hφU e
  rw [hoo] at hφU
  have hJ : ∀ t ∈ ball t₀ δ, γ t ∈ ψ.source := fun t ht ↦ (hsub (ball_subset_closedBall ht)).2
  -- The chart variation of `γ` with profile `φ` in the direction `e` has stationary action.
  have hvar : IsFixedEndpointVariation I m (chartVariation I γ w₀.proj (ball t₀ δ) φ e) a b :=
    isFixedEndpointVariation_chartVariation isOpen_ball (fun t ht ↦
      (hsub (ball_subset_closedBall ht)).1) hJ (hφ.of_le (by exact_mod_cast le_top)) hφU hγ
  have hd0 := h.hasDerivAt (chartVariation_zero hJ) hvar
  -- Over the ball its action is the action of the curves `q + s φ e`, whose first variation is
  -- the tested integral.
  have hφ0 : ∀ c ∉ ball t₀ δ, φ c = 0 := fun c hc ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hc (hφU h)
  exact ((((_root_.hasDerivAt_lagrangianAction_add_smul hq₂ hL' (hφ.of_le (by simp))
    (hφ0 _ (by simp [abs_of_pos hδ])) (hφ0 _ (by simp [abs_of_pos hδ])) e).const_add
      (lagrangianAction I L γ a (t₀ - δ))).add_const (lagrangianAction I L γ (t₀ + δ) b)
      ).congr_of_eventuallyEq (lagrangianAction_chartVariation_eventuallyEq hab hδ w₀ hγ₁ hL hsub
        (hφ.of_le (by simp)) hφU e)).unique hd0

/-- Hamilton's principle in a chart. For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every point of
`[a, b]`, staying in the source of the extended chart `ψ` at `w₀.proj`, and let `L` be jointly `C²`
at `(t, γ'(t))` for every `t ∈ [a, b]`. Then `γ` is a stationary point of the action of `L` among
`C^n` variations with fixed endpoints between `a` and `b` exactly when the chart curve `q = ψ ∘ γ`
solves the Euler–Lagrange equations of the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, for
the tangent-bundle chart `Φ` at `w₀`, at every time strictly between `a` and `b`. -/
theorem isActionStationary_iff_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (w₀ : TangentBundle I M) (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I w₀.proj).source) :
    IsActionStationary I n L γ a b ↔ ∀ t ∈ uIoo a b,
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
        (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t :=
  ⟨fun h _ ht ↦ h.eulerLagrange_extChartAt hn hn' hL ht w₀ (hsrc _ (uIoo_subset_uIcc_self ht)),
    isActionStationary_of_eulerLagrange_extChartAt hn hn' hL hγ w₀ hsrc⟩

/-! ## H. Hamilton's principle along several charts -/

variable (I) in
/-- The chart blend of a family `F` with a curve `γ`, with weight `μ`, in the extended chart `ψ` at
`x₀`: the family `(s, t) ↦ ψ⁻¹ (ψ (γ t) + μ t • (ψ (F s t) - ψ (γ t)))`. -/
def chartBlend (x₀ : M) (μ : ℝ → ℝ) (γ : ℝ → M) (F : ℝ → ℝ → M) (s t : ℝ) : M :=
  (extChartAt I x₀).symm
    (extChartAt I x₀ (γ t) + μ t • (extChartAt I x₀ (F s t) - extChartAt I x₀ (γ t)))

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem chartBlend_of_eq_one {x₀ : M} {μ : ℝ → ℝ} {γ : ℝ → M} {F : ℝ → ℝ → M}
    {s t : ℝ} (hμ : μ t = 1) (hF : F s t ∈ (extChartAt I x₀).source) :
    chartBlend I x₀ μ γ F s t = F s t := by
  rw [chartBlend, hμ, one_smul, add_sub_cancel, (extChartAt I x₀).left_inv hF]

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem chartBlend_of_eq_zero {x₀ : M} {μ : ℝ → ℝ} {γ : ℝ → M} {F : ℝ → ℝ → M}
    {s t : ℝ} (hμ : μ t = 0) (hγ : γ t ∈ (extChartAt I x₀).source) :
    chartBlend I x₀ μ γ F s t = γ t := by
  rw [chartBlend, hμ, zero_smul, add_zero, (extChartAt I x₀).left_inv hγ]

/-- The chart blend of a `C^n` family with its central curve, in a chart containing the central
curve at time `t`, is `C^n` at `(0, t)`. -/
theorem contMDiffAt_chartBlend {n : ℕ∞} {x₀ : M} {μ : ℝ → ℝ} (hμ : ContDiff ℝ n μ)
    {γ : ℝ → M} {F : ℝ → ℝ → M} {t : ℝ} (hF0 : F 0 t = γ t)
    (hsrc : γ t ∈ (extChartAt I x₀).source)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ chartBlend I x₀ μ γ F z.1 z.2) (0, t) := by
  have : IsManifold I n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hsrcC : γ t ∈ (chartAt H x₀).source := by simpa using hsrc
  set ψ := extChartAt I x₀
  have hc₀ : ContDiffAt ℝ n (ψ ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hsrcC).comp t hγ)
  have hc : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ ψ (γ z.2)) (0, t) :=
    ContDiffAt.comp (g := ψ ∘ γ) (0, t) hc₀ contDiffAt_snd
  have hcF : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ ψ (F z.1 z.2)) (0, t) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (by rwa [hF0])).comp (0, t) hF)
  have hμ' : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ μ z.2) (0, t) :=
    hμ.contDiffAt.comp (0, t) contDiffAt_snd
  have hg : ContDiffAt ℝ n
      (fun z : ℝ × ℝ ↦ ψ (γ z.2) + μ z.2 • (ψ (F z.1 z.2) - ψ (γ z.2))) (0, t) :=
    hc.add (hμ'.smul (hcF.sub hc))
  have hmem : ψ (γ t) + μ t • (ψ (F 0 t) - ψ (γ t)) ∈ ψ.target := by
    rw [hF0, sub_self, smul_zero, add_zero]
    exact ψ.map_source hsrc
  exact ((contMDiffOn_extChartAt_symm x₀ _ hmem).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hmem)).comp (0, t) (contMDiffAt_iff_contDiffAt.mpr hg)

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Families which agree near `(0, t)` have the same derivative at `s = 0` of the action density
at time `t`. -/
theorem deriv_lagrangian_eq_of_eventuallyEq {X Y : ℝ → ℝ → M} {t : ℝ}
    (h : (fun z : ℝ × ℝ ↦ X z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ Y z.1 z.2) :
    deriv (fun s ↦ L t (curveVelocityLift I (X s) t)) 0 =
      deriv (fun s ↦ L t (curveVelocityLift I (Y s) t)) 0 := by
  refine Filter.EventuallyEq.deriv_eq ?_
  rw [nhds_prod_eq] at h
  filter_upwards [h.curry] with s hs
  simp only [← curveVelocityLiftWithin_univ]
  rw [Filter.EventuallyEq.curveVelocityLiftWithin_eq (by rwa [nhdsWithin_univ])
    hs.self_of_nhds]

omit [I.Boundaryless] in
/-- Along a `C²` family `X` of curves through the source of the extended chart `ψ` at `w₀.proj`
at `(0, t)`, the coordinates `P s` of the velocity of `X s` at `t` in the tangent-bundle chart at
`w₀` are differentiable at `s = 0`, and the derivative of the action density at `s = 0` is the
derivative of the local Lagrangian at `P 0` applied to `P' 0`. -/
theorem deriv_lagrangian_eq_fderiv_extChartAt {X : ℝ → ℝ → M} {t : ℝ}
    (w₀ : TangentBundle I M) (hX : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ X z.1 z.2) (0, t))
    (hsrc : X 0 t ∈ (extChartAt I w₀.proj).source)
    (hL : DifferentiableAt ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm y))
      (extChartAt I.tangent w₀ (curveVelocityLift I (X 0) t))) :
    DifferentiableAt ℝ (fun s ↦ extChartAt I.tangent w₀ (curveVelocityLift I (X s) t)) 0 ∧
      deriv (fun s ↦ L t (curveVelocityLift I (X s) t)) 0 =
        fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm y))
          (extChartAt I.tangent w₀ (curveVelocityLift I (X 0) t))
          (deriv (fun s ↦ extChartAt I.tangent w₀ (curveVelocityLift I (X s) t)) 0) := by
  set Φ := extChartAt I.tangent w₀
  have hsrc' : ∀ {s : ℝ}, X s t ∈ (extChartAt I w₀.proj).source →
      curveVelocityLift I (X s) t ∈ Φ.source := fun h ↦ by
    simpa [Φ, extChartAt_source] using h
  -- The velocities `s ↦ (X s)'(t)` form a `C¹` curve, and `Φ` is smooth on its source.
  have hΞs : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 (fun s ↦ curveVelocityLift I (X s) t) 0 :=
    by simpa only [curveVelocityLift_apply] using
      hX.contMDiffAt_curveVelocity_snd_slice (m := 1) (by norm_num)
  have hP : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E) 1
      (fun s ↦ Φ (curveVelocityLift I (X s) t)) 0 :=
    (contMDiffAt_extChartAt' (x' := curveVelocityLift I (X 0) t) (x := w₀)
      (by simpa [extChartAt_source] using hsrc)).comp 0 hΞs
  have hPd : DifferentiableAt ℝ (fun s ↦ Φ (curveVelocityLift I (X s) t)) 0 :=
    (contMDiffAt_iff_contDiffAt.mp hP).differentiableAt one_ne_zero
  refine ⟨hPd, ?_⟩
  -- Near `s = 0` the curves `X s` pass through the chart source at `t`.
  have hcont : ContinuousAt (fun s ↦ X s t) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) (f := fun s : ℝ ↦ (s, t)) hX.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have hev : (fun s ↦ L t (curveVelocityLift I (X s) t)) =ᶠ[𝓝 0]
      (fun y ↦ L t (Φ.symm y)) ∘ fun s ↦ Φ (curveVelocityLift I (X s) t) := by
    filter_upwards [hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) w₀.proj).mem_nhds hsrc)] with s hs
    rw [Function.comp_apply, Φ.left_inv (hsrc' hs)]
  rw [hev.deriv_eq, fderiv_comp_deriv _ hL hPd]

variable (I) in
/-- The family equal to `F₁ s t` for `t ≤ c`, to `F₂ s t` for `t ≥ d`, and to the chart blend of
`F` with `γ`, with weight `μ`, in between. -/
def glueVariation (x₀ : M) (c d : ℝ) (μ : ℝ → ℝ) (γ : ℝ → M) (F₁ F₂ F : ℝ → ℝ → M)
    (s t : ℝ) : M :=
  if t ≤ c then F₁ s t else if d ≤ t then F₂ s t else chartBlend I x₀ μ γ F s t

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem glueVariation_eventuallyEq_left {x₀ : M} {c d : ℝ} {μ : ℝ → ℝ} {γ : ℝ → M}
    {F₁ F₂ F : ℝ → ℝ → M} {t : ℝ} (ht : t < c) :
    (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d μ γ F₁ F₂ F z.1 z.2) =ᶠ[𝓝 (0, t)]
      fun z ↦ F₁ z.1 z.2 := by
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds ht)] with z hz
  have hz' : z.2 < c := hz
  simp [glueVariation, le_of_lt hz']

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem glueVariation_eventuallyEq_right {x₀ : M} {c d : ℝ} {μ : ℝ → ℝ} {γ : ℝ → M}
    {F₁ F₂ F : ℝ → ℝ → M} {t : ℝ} (hcd : c < d) (ht : d < t) :
    (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d μ γ F₁ F₂ F z.1 z.2) =ᶠ[𝓝 (0, t)]
      fun z ↦ F₂ z.1 z.2 := by
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  have hz' : d < z.2 := hz
  simp [glueVariation, not_le.2 (hcd.trans hz'), le_of_lt hz']

omit [IsManifold I ∞ M] in
/-- Near `(0, t)`, the chart blend of a family `F` through the source of the extended chart `ψ`
at `(0, t)` with its central curve `γ` reads in the chart as the blend of the chart curves. -/
theorem eventually_extChartAt_chartBlend {x₀ : M} {μ : ℝ → ℝ} (hμ : Continuous μ)
    {γ : ℝ → M} {F : ℝ → ℝ → M} {t : ℝ} (hF0 : F 0 t = γ t)
    (hsrc : γ t ∈ (extChartAt I x₀).source)
    (hF : ContinuousAt (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) (hγ : ContinuousAt γ t) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), t), extChartAt I x₀ (chartBlend I x₀ μ γ F z.1 z.2) =
      extChartAt I x₀ (γ z.2) +
        μ z.2 • (extChartAt I x₀ (F z.1 z.2) - extChartAt I x₀ (γ z.2)) := by
  have hψ := continuousAt_extChartAt' (I := I) hsrc
  have hψγ : ContinuousAt (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2)) (0, t) :=
    ContinuousAt.comp (g := extChartAt I x₀ ∘ γ) (hψ.comp hγ) continuousAt_snd
  have hψF : ContinuousAt (fun z : ℝ × ℝ ↦ extChartAt I x₀ (F z.1 z.2)) (0, t) :=
    ContinuousAt.comp (g := extChartAt I x₀) (by rwa [hF0]) hF
  have harg := hψγ.add ((hμ.continuousAt.comp continuousAt_snd).smul (hψF.sub hψγ))
  have hmem : extChartAt I x₀ (γ t) + μ t • (extChartAt I x₀ (F 0 t) - extChartAt I x₀ (γ t)) ∈
      (extChartAt I x₀).target := by
    rw [hF0, sub_self, smul_zero, add_zero]
    exact (extChartAt I x₀).map_source hsrc
  filter_upwards [harg.preimage_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hmem)] with z hz
  exact (extChartAt I x₀).right_inv hz

/-- The derivative of the action density is additive in the chart. Let `X₁`, `X₂`, `X₃` be
`C²` families of curves with central curve `γ`, which pass through the source of the extended chart
`ψ` at time `t`, and whose chart curves satisfy `ψ ∘ X₁ + ψ ∘ X₂ = ψ ∘ X₃ + ψ ∘ γ` near `(0, t)`.
If `L` is `C²` at the velocity of `γ` at `t`, then the derivatives at `s = 0` of the action
densities at time `t` satisfy the same relation. -/
theorem deriv_lagrangian_add_eq {X₁ X₂ X₃ : ℝ → ℝ → M} {γ : ℝ → M} {t : ℝ} (x₀ : M)
    (h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ X₁ z.1 z.2) (0, t))
    (h₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ X₂ z.1 z.2) (0, t))
    (h₃ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ X₃ z.1 z.2) (0, t))
    (h0₁ : X₁ 0 = γ) (h0₂ : X₂ 0 = γ) (h0₃ : X₃ 0 = γ)
    (hsrc : γ t ∈ (extChartAt I x₀).source) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hsum : ∀ᶠ z in 𝓝 ((0 : ℝ), t), extChartAt I x₀ (X₁ z.1 z.2) + extChartAt I x₀ (X₂ z.1 z.2) =
      extChartAt I x₀ (X₃ z.1 z.2) + extChartAt I x₀ (γ z.2))
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t)) :
    deriv (fun s ↦ L t (curveVelocityLift I (X₁ s) t)) 0 +
        deriv (fun s ↦ L t (curveVelocityLift I (X₂ s) t)) 0 =
      deriv (fun s ↦ L t (curveVelocityLift I (X₃ s) t)) 0 := by
  set w₀ : TangentBundle I M := ⟨x₀, 0⟩
  set Φ := extChartAt I.tangent w₀
  have hsrcΦ : curveVelocityLift I γ t ∈ Φ.source := by
    simpa [Φ, w₀, extChartAt_source] using hsrc
  set ψ := extChartAt I x₀
  -- The local Lagrangian `y ↦ L(t, Φ⁻¹ y)` is differentiable at the coordinates of `γ'(t)`.
  have hℓ : DifferentiableAt ℝ (fun y ↦ L t (Φ.symm y)) (Φ (curveVelocityLift I γ t)) := by
    have h := contDiffAt_uncurry_comp_extChartAt_tangent_symm w₀ (Φ.map_source hsrcΦ)
      (by rwa [Φ.left_inv hsrcΦ])
    exact (h.differentiableAt two_ne_zero).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)
  obtain ⟨hP₁, hD₁⟩ := deriv_lagrangian_eq_fderiv_extChartAt w₀ h₁ (by rwa [h0₁])
    (by rwa [h0₁])
  obtain ⟨hP₂, hD₂⟩ := deriv_lagrangian_eq_fderiv_extChartAt w₀ h₂ (by rwa [h0₂])
    (by rwa [h0₂])
  obtain ⟨-, hD₃⟩ := deriv_lagrangian_eq_fderiv_extChartAt w₀ h₃ (by rwa [h0₃])
    (by rwa [h0₃])
  rw [hD₁, hD₂, hD₃, h0₁, h0₂, h0₃, ← map_add]
  congr 1
  -- Near `s = 0`, the chart coordinates `P s = (ψ (X s t), (ψ ∘ X s)'(t))` of the velocities add.
  have hK := (eventually_mdifferentiableAt_mem_extChartAt_source h₁ two_ne_zero
    (by rwa [h0₁])).and ((eventually_mdifferentiableAt_mem_extChartAt_source h₂ two_ne_zero
      (by rwa [h0₂])).and ((eventually_mdifferentiableAt_mem_extChartAt_source h₃ two_ne_zero
        (by rwa [h0₃])).and hsum))
  rw [nhds_prod_eq] at hK
  have hchart : ∀ {c : ℝ → M}, MDifferentiableAt 𝓘(ℝ, ℝ) I c t → c t ∈ ψ.source →
      DifferentiableAt ℝ (ψ ∘ c) t := fun {c} hc hct ↦
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact hct)).comp t hc)
  have hev : (fun s ↦ Φ (curveVelocityLift I (X₁ s) t) + Φ (curveVelocityLift I (X₂ s) t)) =ᶠ[𝓝 0]
      fun s ↦ Φ (curveVelocityLift I (X₃ s) t) + Φ (curveVelocityLift I γ t) := by
    filter_upwards [hK.curry] with s hs
    obtain ⟨⟨hd₁, hs₁⟩, ⟨hd₂, hs₂⟩, ⟨hd₃, hs₃⟩, -⟩ := hs.self_of_nhds
    rw [extChartAt_tangent_curveVelocityLift hd₁ w₀ hs₁,
      extChartAt_tangent_curveVelocityLift hd₂ w₀ hs₂,
      extChartAt_tangent_curveVelocityLift hd₃ w₀ hs₃,
      extChartAt_tangent_curveVelocityLift hγ w₀ hsrc]
    have hsum' : (fun r ↦ ψ (X₁ s r) + ψ (X₂ s r)) =ᶠ[𝓝 t] fun r ↦ ψ (X₃ s r) + ψ (γ r) :=
      hs.mono fun r hr ↦ hr.2.2.2
    refine Prod.ext hs.self_of_nhds.2.2.2 ?_
    simp only [Prod.snd_add]
    rw [← deriv_add (hchart hd₁ hs₁) (hchart hd₂ hs₂),
      ← deriv_add (hchart hd₃ hs₃) (hchart hγ hsrc)]
    exact hsum'.deriv_eq
  rw [← deriv_add hP₁ hP₂]
  exact hev.deriv_eq.trans (deriv_add_const _)

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- At `s = 0` the glued family is the common central curve `γ` of `F₁`, `F₂` and `F`, provided
that `γ` stays in the chart source strictly between `c` and `d`. -/
theorem glueVariation_zero {x₀ : M} {c d : ℝ} {μ : ℝ → ℝ} {γ : ℝ → M}
    {F₁ F₂ F : ℝ → ℝ → M} (h₁ : F₁ 0 = γ) (h₂ : F₂ 0 = γ) (hF : F 0 = γ)
    (hsrc : ∀ t ∈ Ioo c d, γ t ∈ (extChartAt I x₀).source) :
    glueVariation I x₀ c d μ γ F₁ F₂ F 0 = γ := funext fun t ↦ by
  rw [glueVariation]
  split_ifs with h h'
  · exact congrFun h₁ t
  · exact congrFun h₂ t
  · rw [chartBlend, hF, sub_self, smul_zero, add_zero,
      (extChartAt I x₀).left_inv (hsrc t ⟨not_le.1 h, not_le.1 h'⟩)]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Near `(0, t)`, the glued family is the chart blend when `F₁` agrees with the chart blend up to
`c` and `F₂` agrees with it from `d` on. -/
theorem glueVariation_eventuallyEq_chartBlend {x₀ : M} {c d : ℝ} {μ : ℝ → ℝ} {γ : ℝ → M}
    {F₁ F₂ F : ℝ → ℝ → M} {t : ℝ}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), t), (z.2 ≤ c → F₁ z.1 z.2 = chartBlend I x₀ μ γ F z.1 z.2) ∧
      (d ≤ z.2 → F₂ z.1 z.2 = chartBlend I x₀ μ γ F z.1 z.2)) :
    (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d μ γ F₁ F₂ F z.1 z.2) =ᶠ[𝓝 (0, t)]
      fun z ↦ chartBlend I x₀ μ γ F z.1 z.2 := by
  filter_upwards [h] with z hz
  rw [glueVariation]
  split_ifs with h₁ h₂
  exacts [hz.1 h₁, hz.2 h₂, rfl]

/-- The glued family is `C^n` at `(0, t)` when `F₁` is before `c`, `F₂` is after `d`, and along
`[c, d]` it agrees near `(0, t)` with the chart blend of a `C^n` family `F` with its central
curve. -/
theorem contMDiffAt_glueVariation {n : ℕ∞} {x₀ : M} {c d : ℝ} (hcd : c < d)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ n μ) {γ : ℝ → M} {F₁ F₂ F : ℝ → ℝ → M} (hF0 : F 0 = γ) {t : ℝ}
    (h₁ : t < c → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F₁ z.1 z.2) (0, t))
    (h₂ : d < t → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F₂ z.1 z.2) (0, t))
    (hmid : t ∈ Icc c d → γ t ∈ (extChartAt I x₀).source ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) ∧
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t ∧
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d μ γ F₁ F₂ F z.1 z.2) =ᶠ[𝓝 (0, t)]
        fun z ↦ chartBlend I x₀ μ γ F z.1 z.2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d μ γ F₁ F₂ F z.1 z.2) (0, t) := by
  rcases lt_or_ge t c with htc | htc
  · exact (h₁ htc).congr_of_eventuallyEq (glueVariation_eventuallyEq_left htc)
  rcases le_or_gt t d with htd | htd
  · obtain ⟨hsrc, hF, hγ, heq⟩ := hmid ⟨htc, htd⟩
    exact (contMDiffAt_chartBlend hμ (congrFun hF0 t) hsrc hF hγ).congr_of_eventuallyEq heq
  · exact (h₂ htd).congr_of_eventuallyEq (glueVariation_eventuallyEq_right hcd htd)

/-- The derivative of the action density splits along complementary chart blends. Let `G` and
`H` be `C²` families which agree near `(0, t)` with the chart blends, with weights `μ` and `1 - μ`,
of a `C²` family `F` with its central curve `γ`, in a chart containing `γ t`. If `G`, `H` and `F`
have central curve `γ` and `L` is `C²` at the velocity of `γ` at `t`, then the derivatives at
`s = 0` of the action densities of `G` and `H` at time `t` add up to that of `F`. -/
theorem deriv_lagrangian_add_eq_of_chartBlend {x₀ : M} {μ : ℝ → ℝ} (hμ : Continuous μ)
    {γ : ℝ → M} {F G H : ℝ → ℝ → M} {t : ℝ} (hF0 : F 0 = γ) (hG0 : G 0 = γ) (hH0 : H 0 = γ)
    (hsrc : γ t ∈ (extChartAt I x₀).source)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, t))
    (hH : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ H z.1 z.2) (0, t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hGb : (fun z : ℝ × ℝ ↦ G z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ chartBlend I x₀ μ γ F z.1 z.2)
    (hHb : (fun z : ℝ × ℝ ↦ H z.1 z.2) =ᶠ[𝓝 (0, t)]
      fun z ↦ chartBlend I x₀ (fun r ↦ 1 - μ r) γ F z.1 z.2)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t)) :
    deriv (fun s ↦ L t (curveVelocityLift I (G s) t)) 0 +
        deriv (fun s ↦ L t (curveVelocityLift I (H s) t)) 0 =
      deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0 := by
  have hTG := eventually_extChartAt_chartBlend (x₀ := x₀) hμ (congrFun hF0 t) hsrc hF.continuousAt
    hγ.continuousAt
  have hTH := eventually_extChartAt_chartBlend (x₀ := x₀) (μ := fun r ↦ 1 - μ r)
    (continuous_const.sub hμ) (congrFun hF0 t) hsrc hF.continuousAt hγ.continuousAt
  refine deriv_lagrangian_add_eq x₀ hG hH hF hG0 hH0 hF0 hsrc
    (hγ.mdifferentiableAt two_ne_zero) ?_ hL
  -- In the chart, the two blends add up to `ψ ∘ F + ψ ∘ γ`.
  filter_upwards [hGb, hHb, hTG, hTH] with z hzG hzH hzTG hzTH
  rw [hzG, hzH, hzTG, hzTH, sub_smul, one_smul]
  abel

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A family agreeing near `(0, t)` with its central curve `γ` has zero derivative at `s = 0` of the
action density at time `t`. -/
theorem deriv_lagrangian_eq_zero_of_eventuallyEq {γ : ℝ → M} {X : ℝ → ℝ → M} {t : ℝ}
    (h : (fun z : ℝ × ℝ ↦ X z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ γ z.2) :
    deriv (fun s ↦ L t (curveVelocityLift I (X s) t)) 0 = 0 := by
  rw [deriv_lagrangian_eq_of_eventuallyEq (Y := fun _ ↦ γ) h, deriv_const]

/-- For a cutoff `χ = 1` up to `c` and `χ = 0` from `d` on, the family `G` following a `C^m` family
`F` up to `c` and its central curve `γ` from `d` on, and the family `H` following `γ` up to `c` and
`F` from `d` on, are the chart blends of `F` with `γ` with weights `χ` and `1 - χ` near `(0, t)`
for every `t ∈ [c, d]`, and they are `C^m` along `{0} × [a, b]`. -/
theorem glueVariation_cutoff {m : ℕ∞} {γ : ℝ → M} {a c d b : ℝ} (hac : a ≤ c)
    (hcd : c < d) (hdb : d ≤ b) (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I m γ t) {x₀ : M}
    (hsrc : ∀ t ∈ Icc c d, γ t ∈ (extChartAt I x₀).source) {F : ℝ → ℝ → M} (hF0 : F 0 = γ)
    (hF : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I m (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ m χ) (hχ1 : ∀ t ≤ c, χ t = 1) (hχ0 : ∀ t, d ≤ t → χ t = 0) :
    (∀ t ∈ Icc c d, (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d χ γ F (fun _ ↦ γ) F z.1 z.2)
      =ᶠ[𝓝 (0, t)] fun z ↦ chartBlend I x₀ χ γ F z.1 z.2) ∧
    (∀ t ∈ Icc c d,
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d (fun r ↦ 1 - χ r) γ (fun _ ↦ γ) F F z.1 z.2)
        =ᶠ[𝓝 (0, t)] fun z ↦ chartBlend I x₀ (fun r ↦ 1 - χ r) γ F z.1 z.2) ∧
    (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I m
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d χ γ F (fun _ ↦ γ) F z.1 z.2) (0, t)) ∧
    ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I m
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d (fun r ↦ 1 - χ r) γ (fun _ ↦ γ) F F z.1 z.2)
        (0, t) := by
  have hcd' : ∀ {t}, t ∈ Icc c d → t ∈ Icc a b := fun ht ↦ ⟨hac.trans ht.1, ht.2.trans hdb⟩
  have hnear : ∀ t ∈ Icc c d, ∀ᶠ z in 𝓝 ((0 : ℝ), t),
      F z.1 z.2 ∈ (extChartAt I x₀).source ∧ γ z.2 ∈ (extChartAt I x₀).source := fun t ht ↦
    ((hF t (hcd' ht)).continuousAt.eventually
      (extChartAt_source_mem_nhds' (by simpa [hF0] using hsrc t ht))).and
      (((hγ t (hcd' ht)).continuousAt.comp continuousAt_snd).eventually
        (extChartAt_source_mem_nhds' (hsrc t ht)))
  have hGb : ∀ t ∈ Icc c d, (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d χ γ F (fun _ ↦ γ) F z.1 z.2)
      =ᶠ[𝓝 (0, t)] fun z ↦ chartBlend I x₀ χ γ F z.1 z.2 := fun t ht ↦
    glueVariation_eventuallyEq_chartBlend <| (hnear t ht).mono fun z hz ↦
      ⟨fun h ↦ (chartBlend_of_eq_one (hχ1 _ h) hz.1).symm,
        fun h ↦ (chartBlend_of_eq_zero (hχ0 _ h) hz.2).symm⟩
  have hHb : ∀ t ∈ Icc c d,
      (fun z : ℝ × ℝ ↦ glueVariation I x₀ c d (fun r ↦ 1 - χ r) γ (fun _ ↦ γ) F F z.1 z.2)
        =ᶠ[𝓝 (0, t)] fun z ↦ chartBlend I x₀ (fun r ↦ 1 - χ r) γ F z.1 z.2 := fun t ht ↦
    glueVariation_eventuallyEq_chartBlend <| (hnear t ht).mono fun z hz ↦
      ⟨fun h ↦ (chartBlend_of_eq_zero (by simp [hχ1 _ h]) hz.2).symm,
        fun h ↦ (chartBlend_of_eq_one (by simp [hχ0 _ h]) hz.1).symm⟩
  have hγs : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I m (fun z : ℝ × ℝ ↦ γ z.2) (0, t) :=
    fun t ht ↦ (hγ t ht).comp (0, t) contDiff_snd.contMDiff.contMDiffAt
  exact ⟨hGb, hHb, fun t ht ↦ contMDiffAt_glueVariation hcd hχ hF0 (fun _ ↦ hF t ht)
    (fun _ ↦ hγs t ht) fun htcd ↦ ⟨hsrc t htcd, hF t ht, hγ t ht, hGb t htcd⟩,
    fun t ht ↦ contMDiffAt_glueVariation hcd (contDiff_const.sub hχ) hF0 (fun _ ↦ hγs t ht)
      (fun _ ↦ hF t ht) fun htcd ↦ ⟨hsrc t htcd, hF t ht, hγ t ht, hHb t htcd⟩⟩

/-- Splitting a variation along a chart. Let `a ≤ c < d ≤ b`, let `γ` be `C^m` on `[a, b]`
with `2 ≤ m`, staying in the source of the extended chart at `x₀` along `[c, d]`, and let `L` be
`C²` at the velocity of `γ` along `[a, b]`. Then a `C^m` variation `F` of `γ` with fixed endpoints
between `a` and `b` is, to first order, the sum of a `C^m` variation `G` with fixed endpoints
between `a` and `d`, equal to `γ` after `d`, and a `C^m` variation `H` with fixed endpoints between
`c` and `b`, equal to `γ` before `c`: at every time of `[a, b]` the derivative at `s = 0` of the
action density of `F` is the sum of those of `G` and `H`. Both are fixed-endpoint variations
between `a` and `b` as well. Along `[c, d]` they are the chart blends of `F` with `γ` for a cutoff
`χ` and for `1 - χ`. -/
theorem exists_split_variation {m : ℕ∞} (hm : (2 : WithTop ℕ∞) ≤ m) {γ : ℝ → M}
    {a c d b : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hL : ∀ t ∈ Icc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I m γ t) (x₀ : M)
    (hsrc : ∀ t ∈ Icc c d, γ t ∈ (extChartAt I x₀).source) {F : ℝ → ℝ → M} (hF0 : F 0 = γ)
    (hF : IsFixedEndpointVariation I m F a b) :
    ∃ G H : ℝ → ℝ → M, G 0 = γ ∧ H 0 = γ ∧
      IsFixedEndpointVariation I m G a b ∧ IsFixedEndpointVariation I m H a b ∧
      IsFixedEndpointVariation I m G a d ∧ IsFixedEndpointVariation I m H c b ∧
      (∀ t, d < t → (fun z : ℝ × ℝ ↦ G z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ γ z.2) ∧
      (∀ t < c, (fun z : ℝ × ℝ ↦ H z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ γ z.2) ∧
      ∀ t ∈ Icc a b, deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0 =
        deriv (fun s ↦ L t (curveVelocityLift I (G s) t)) 0 +
          deriv (fun s ↦ L t (curveVelocityLift I (H s) t)) 0 := by
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  have hF' : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I m (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t ht ↦ hF.contMDiffAt t (uIcc_of_le hab ▸ ht)
  obtain ⟨χ, hχ, -, -, hχ0, hχ1, -⟩ := exists_contDiff_antitone_cutoff hcd zero_le_one
  obtain ⟨hGb, hHb, hGs, hHs⟩ := glueVariation_cutoff hac hcd hdb hγ hsrc hF0 hF'
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hχ1 hχ0
  set G := glueVariation I x₀ c d χ γ F (fun _ ↦ γ) F with hG
  set H := glueVariation I x₀ c d (fun t ↦ 1 - χ t) γ (fun _ ↦ γ) F F with hH
  have hsrc' : ∀ t ∈ Ioo c d, γ t ∈ (extChartAt I x₀).source := fun t ht ↦
    hsrc t (Ioo_subset_Icc_self ht)
  have hG0 : G 0 = γ := glueVariation_zero hF0 rfl hF0 hsrc'
  have hH0 : H 0 = γ := glueVariation_zero rfl hF0 hF0 hsrc'
  -- The endpoint conditions.
  have hsub : ∀ {α β : ℝ}, α ≤ β → Icc α β ⊆ Icc a b → uIcc α β ⊆ Icc a b :=
    fun hαβ h ↦ by rwa [uIcc_of_le hαβ]
  have hGa : ∀ᶠ s in 𝓝 0, G s a = G 0 a := hF.eventually_apply_left.mono fun s hs ↦ by
    simp [hG, glueVariation, hac, hs]
  have hHb' : ∀ᶠ s in 𝓝 0, H s b = H 0 b := hF.eventually_apply_right.mono fun s hs ↦ by
    simp [hH, glueVariation, not_le.2 (hcd.trans_le hdb), hdb, hs]
  have hGd : ∀ {β}, d ≤ β → ∀ s, G s β = G 0 β := fun hβ s ↦ by
    simp [hG, glueVariation, not_le.2 (hcd.trans_le hβ), hβ]
  have hHc : ∀ {α}, α ≤ c → ∀ s, H s α = H 0 α := fun hα s ↦ by simp [hH, glueVariation, hα]
  refine ⟨G, H, hG0, hH0, ⟨fun t ht ↦ hGs t (uIcc_of_le hab ▸ ht), hGa, .of_forall (hGd hdb)⟩,
    ⟨fun t ht ↦ hHs t (uIcc_of_le hab ▸ ht), .of_forall (hHc hac), hHb'⟩,
    ⟨fun t ht ↦ hGs t (hsub (hac.trans hcd.le) (Icc_subset_Icc_right hdb) ht), hGa,
      .of_forall (hGd le_rfl)⟩,
    ⟨fun t ht ↦ hHs t (hsub (hcd.le.trans hdb) (Icc_subset_Icc_left hac) ht),
      .of_forall (hHc le_rfl), hHb'⟩, fun t ht ↦ glueVariation_eventuallyEq_right hcd ht,
    fun t ht ↦ glueVariation_eventuallyEq_left ht, fun t ht ↦ ?_⟩
  -- Pointwise: off `[c, d]` one of `G`, `H` agrees with `F` and the other with `γ`; along `[c, d]`
  -- the two chart blends add up to `F` in the chart.
  rcases lt_or_ge t c with htc | htc
  · rw [deriv_lagrangian_eq_zero_of_eventuallyEq (X := H) (glueVariation_eventuallyEq_left htc),
      deriv_lagrangian_eq_of_eventuallyEq (X := G) (glueVariation_eventuallyEq_left htc), add_zero]
  rcases le_or_gt t d with htd | htd
  · exact (deriv_lagrangian_add_eq_of_chartBlend hχ.continuous hF0 hG0 hH0
      (hsrc t ⟨htc, htd⟩) ((hF' t ht).of_le hm) ((hGs t ht).of_le hm) ((hHs t ht).of_le hm)
      ((hγ t ht).of_le hm) (hGb t ⟨htc, htd⟩) (hHb t ⟨htc, htd⟩) (hL t ht)).symm
  · rw [deriv_lagrangian_eq_zero_of_eventuallyEq (X := G)
        (glueVariation_eventuallyEq_right hcd htd),
      deriv_lagrangian_eq_of_eventuallyEq (X := H) (glueVariation_eventuallyEq_right hcd htd),
      zero_add]

/-- Gluing stationary curves along a chart. Let `a ≤ c < d ≤ b`, let `γ` be a stationary point
of the action of `L` among `C^n` variations with fixed endpoints between `a` and `d`, and between
`c` and `b`, and let `γ` stay in the source of one extended chart along `[c, d]`. If `L` is `C²` at
the velocity of `γ` along `[a, b]`, then `γ` is a stationary point between `a` and `b`: the first
variation along a variation between `a` and `b` is the sum of the first variations along the two
variations of `exists_split_variation`, which vanish by stationarity. -/
theorem IsActionStationary.glue {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {γ : ℝ → M} {a c d b : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hL : ∀ t ∈ Icc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (h₁ : IsActionStationary I n L γ a d) (h₂ : IsActionStationary I n L γ c b) (x₀ : M)
    (hsrc : ∀ t ∈ Icc c d, γ t ∈ (extChartAt I x₀).source) :
    IsActionStationary I n L γ a b := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, (m : WithTop ℕ∞) = n :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn')
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  have hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I m γ t := fun t ht ↦ by
    rcases le_or_gt t d with htd | htd
    · exact h₁.contMDiffAt t (by rw [uIcc_of_le (hac.trans hcd.le)]; exact ⟨ht.1, htd⟩)
    · exact h₂.contMDiffAt t
        (by rw [uIcc_of_le (hcd.le.trans hdb)]; exact ⟨(hcd.trans htd).le, ht.2⟩)
  refine ⟨fun t ht ↦ hγ t (uIcc_of_le hab ▸ ht), fun {F} hF0 hF ↦ ?_⟩
  obtain ⟨G, H, hG0, hH0, hG, hH, hGd, hHc, hGγ, hHγ, hsum⟩ :=
    exists_split_variation hn hac hcd hdb hL hγ x₀ hsrc hF0 hF
  -- The first variation formula along each family, on a subinterval of `[a, b]`.
  have hA : ∀ {X : ℝ → ℝ → M} {α β : ℝ}, X 0 = γ → IsFixedEndpointVariation I m X α β →
      Icc α β ⊆ Icc a b → α ≤ β →
      IntervalIntegrable (fun t ↦ deriv (fun s ↦ L t (curveVelocityLift I (X s) t)) 0) volume
        α β ∧ HasDerivAt (fun s ↦ lagrangianAction I L (X s) α β)
          (∫ t in α..β, deriv (fun s ↦ L t (curveVelocityLift I (X s) t)) 0) 0 :=
    fun {X α β} hX0 hX hsub hαβ ↦ hasDerivAt_lagrangianAction
      (fun t ht ↦ (hX.contMDiffAt t ht).of_le hn)
      (fun t ht ↦ by rw [hX0]; exact (hL t (hsub (uIcc_of_le hαβ ▸ ht))).of_le one_le_two)
  have hsub : ∀ {α β : ℝ}, α ≤ β → Icc α β ⊆ Icc a b → uIcc α β ⊆ uIcc a b :=
    fun hαβ h ↦ by rwa [uIcc_of_le hαβ, uIcc_of_le hab]
  obtain ⟨hGi, -⟩ := hA hG0 hG subset_rfl hab
  obtain ⟨hHi, -⟩ := hA hH0 hH subset_rfl hab
  -- Stationarity on `[a, d]` and `[c, b]`, and agreement with `γ` after `d` and before `c`.
  have hIG : ∫ t in a..b, deriv (fun s ↦ L t (curveVelocityLift I (G s) t)) 0 = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hGi.mono_set (hsub (hac.trans hcd.le) (Icc_subset_Icc_right hdb)))
      (hGi.mono_set (hsub hdb (Icc_subset_Icc_left (hac.trans hcd.le)))),
      (hA hG0 hGd (Icc_subset_Icc_right hdb) (hac.trans hcd.le)).2.unique (h₁.hasDerivAt hG0 hGd),
      intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ by
        rw [uIoc_of_le hdb] at ht
        exact deriv_lagrangian_eq_zero_of_eventuallyEq (hGγ t ht.1)), add_zero]
  have hIH : ∫ t in a..b, deriv (fun s ↦ L t (curveVelocityLift I (H s) t)) 0 = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hHi.mono_set (hsub hac (Icc_subset_Icc_right (hcd.le.trans hdb))))
      (hHi.mono_set (hsub (hcd.le.trans hdb) (Icc_subset_Icc_left hac))),
      (hA hH0 hHc (Icc_subset_Icc_left hac) (hcd.le.trans hdb)).2.unique (h₂.hasDerivAt hH0 hHc),
      intervalIntegral.integral_zero_ae, zero_add]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := c))]
      with t htc ht
    rw [uIoc_of_le hac] at ht
    exact deriv_lagrangian_eq_zero_of_eventuallyEq (hHγ t (lt_of_le_of_ne ht.2 htc))
  -- Hence the first variation of the action along `F` vanishes.
  convert (hA hF0 hF subset_rfl hab).2 using 1
  rw [intervalIntegral.integral_congr fun t ht ↦ hsum t (uIcc_of_le hab ▸ ht),
    intervalIntegral.integral_add hGi hHi, hIG, hIH, add_zero]

/-- Stationarity from short intervals. Let `a ≤ b` and `δ > 0`, and let `L` be `C²` at the
velocity of `γ` along `[a, b]`. Suppose that around every time of `[a, b]` the curve stays in one
extended chart source at all times at distance less than `δ`, and that `γ` is
stationary between `α` and `β` whenever `a ≤ α ≤ β ≤ b` and `β - α < δ`. Then `γ` is stationary
between `a` and `b`: by induction, between `a` and `min b (a + (k + 1) δ / 2)` for every `k`, gluing
along the chart around `a + (k + 1) δ / 2`. -/
theorem IsActionStationary.of_forall_sub_lt {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {γ : ℝ → M} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hL : ∀ t ∈ Icc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hcover : ∀ t ∈ Icc a b, ∃ x₀ : M, ∀ t', dist t' t < δ → γ t' ∈ (extChartAt I x₀).source)
    (hloc : ∀ α β, a ≤ α → α ≤ β → β ≤ b → β - α < δ → IsActionStationary I n L γ α β) :
    IsActionStationary I n L γ a b := by
  have hstep : ∀ k : ℕ, IsActionStationary I n L γ a (min b (a + (k + 1) * (δ / 2))) := by
    intro k
    induction k with
    | zero =>
      refine hloc a _ le_rfl (le_min hab (by linarith)) (min_le_left _ _) ?_
      have := min_le_right b (a + ((0 : ℕ) + 1) * (δ / 2))
      push_cast at this ⊢
      linarith
    | succ k ih =>
      set e := min b (a + (k + 1) * (δ / 2)) with he
      by_cases heb : b ≤ a + (k + 1) * (δ / 2)
      · rw [he, min_eq_left heb] at ih
        rwa [min_eq_left (by push_cast; linarith)]
      have he' : e = a + (k + 1) * (δ / 2) := min_eq_right (le_of_not_ge heb)
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      set e' := min b (a + ((k + 1 : ℕ) + 1) * (δ / 2)) with he''
      have he'e : e' = min b (e + δ / 2) := by rw [he'', he']; push_cast; ring_nf
      have hee' : e < e' := by
        rw [he'e]
        exact lt_min (by linarith) (by linarith)
      have he'b : e' ≤ b := min_le_left _ _
      have he'le : e' ≤ e + δ / 2 := by rw [he'e]; exact min_le_right _ _
      -- Glue along the chart around `e`, on the overlap `[e - δ / 4, e]`.
      obtain ⟨x₀, hx₀⟩ := hcover e ⟨by rw [he']; nlinarith, by rw [he']; linarith⟩
      refine IsActionStationary.glue hn hn' (c := e - δ / 4) (by rw [he']; nlinarith)
        (by linarith) hee'.le (fun t ht ↦ hL t ⟨ht.1, ht.2.trans he'b⟩) ih
        (hloc _ _ (by rw [he']; nlinarith) (by linarith) he'b (by linarith)) x₀ fun t ht ↦
          hx₀ t ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (δ / 2))
  have hkb : b ≤ a + (k + 1) * (δ / 2) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith
  simpa [min_eq_left hkb] using hstep k

/-- Hamilton's principle: sufficiency. For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every point of
`[a, b]` and let `L` be jointly `C²` at `(t, γ'(t))` for every `t ∈ [a, b]`. If `γ` solves the
Euler–Lagrange equations at every time `t` strictly between `a` and `b`, in every tangent-bundle
chart `Φ` at a point `w₀` such that `γ t` lies in the source of the extended chart `ψ` at `w₀.proj`,
then `γ` is a stationary point of the action among `C^n` variations with fixed endpoints. The curve
may cross any number of charts. -/
theorem isActionStationary_of_forall_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hEL : ∀ t ∈ uIoo a b, ∀ w₀ : TangentBundle I M, γ t ∈ (extChartAt I w₀.proj).source →
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
        (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t) :
    IsActionStationary I n L γ a b := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H (fun t ht ↦ hL t (uIcc_comm a b ▸ ht)) (fun t ht ↦ hγ t (uIcc_comm a b ▸ ht))
      (fun t ht ↦ hEL t (uIoo_comm a b ▸ ht)) (le_of_not_ge hab)).symm
  rw [uIcc_of_le hab] at hL hγ
  obtain ⟨δ, hδ, hcover⟩ := isCompact_Icc.exists_forall_dist_lt_mem_extChartAt_source (I := I)
    fun t ht ↦ (hγ t ht).continuousAt
  -- Along every interval of length less than `δ`, Hamilton's principle in one chart applies.
  refine IsActionStationary.of_forall_sub_lt hn hn' hab hδ hL hcover
    fun α β haα hαβ hβb hlen ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hcover α ⟨haα, hαβ.trans hβb⟩
  have hsub : ∀ t ∈ uIcc α β, t ∈ Icc a b := fun t ht ↦ by
    rw [uIcc_of_le hαβ] at ht
    exact ⟨haα.trans ht.1, ht.2.trans hβb⟩
  have hmem : ∀ t ∈ uIcc α β, γ t ∈ (extChartAt I x₀).source := fun t ht ↦ by
    refine hx₀ t ?_
    rw [uIcc_of_le hαβ] at ht
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  exact isActionStationary_of_eulerLagrange_extChartAt hn hn' (fun t ht ↦ hL t (hsub t ht))
    (fun t ht ↦ hγ t (hsub t ht)) ⟨x₀, 0⟩ hmem fun t ht ↦ hEL t
      (by
        rw [uIoo_of_le hab]
        rw [uIoo_of_le hαβ] at ht
        exact ⟨haα.trans_lt ht.1, ht.2.trans_le hβb⟩)
      _ (hmem t (uIoo_subset_uIcc_self ht))

/-- Hamilton's principle. For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every point of `[a, b]` and let
`L` be jointly `C²` at `(t, γ'(t))` for every `t ∈ [a, b]`. Then `γ` is a stationary point of the
action of `L` among `C^n` variations with fixed endpoints between `a` and `b` exactly when it solves
the Euler–Lagrange equations at every time `t` strictly between `a` and `b`, in every
tangent-bundle chart `Φ` at a point `w₀` such that `γ t` lies in the source of the extended chart
at `w₀.proj`. -/
theorem isActionStationary_iff_forall_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsActionStationary I n L γ a b ↔
      ∀ t ∈ uIoo a b, ∀ w₀ : TangentBundle I M, γ t ∈ (extChartAt I w₀.proj).source →
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
            (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
          (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
            (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t :=
  ⟨fun h _ ht w₀ hsrc ↦ h.eulerLagrange_extChartAt hn hn' hL ht w₀ hsrc,
    isActionStationary_of_forall_eulerLagrange_extChartAt hn hn' hL hγ⟩

end Boundaryless

end Manifold
