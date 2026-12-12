/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.CanonicalForm
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Bilinear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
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
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!

# The Euler–Lagrange equations on a linear configuration space

The Euler–Lagrange equations of a Lagrangian on a normed space, their symplectic form and their
behaviour under changes of coordinates.

## i. Overview

A Lagrangian `L : E × E → ℝ` on a real normed space `E` is a function of positions `q` and
velocities `v`. Its Legendre map `linearLegendreMap L` sends `(q, v)` to `(q, ∂_v L(q, v))` in the
linear cotangent space `E × E'`, which carries the canonical symplectic form
`strongDualCotangentSymplecticForm`. This is the chart description of the Legendre map
`TM → T*M` of a Lagrangian on a manifold.

A vector solves the Lagrangian equation `ω(dFL X, dFL W) = dE_L(W)` exactly when the momentum
changes along it by the force. Hence integral curves of the Lagrangian vector field are the
solutions of the Euler–Lagrange equations.

Under a change of coordinates `φ : E → F` the momentum and the Euler–Lagrange expression transform
as covectors. A curve whose image under `φ` solves the Euler–Lagrange equations of the transformed
Lagrangian solves those of the original one, with no invertibility of `Dφ` needed.

A quadratic Lagrangian `½ G(q)(v, v)` with symmetric `G` has momentum `G(q)(v, ·)` and force
`½ DG(·)(v, v)`. This is the chart form of the kinetic energy of a metric.

## ii. Key results

- `linearLegendreMap` : the Legendre map `(q, v) ↦ (q, ∂_v L(q, v))` into `E × E'`.
- `symplecticForm_fderiv_linearLegendreMap_apply_eq_iff` : the Lagrangian equation is the force
  law `d(∂_v L)(X) = ∂_q L(q, v)`.
- `symplecticForm_fderiv_linearLegendreMap_apply_eq_sub_iff` : with an external force `f` the
  Lagrangian equation is the force law `d(∂_v L)(X) = ∂_q L(q, v) + f`.
- `eulerLagrange_of_hasDerivAt_of_symplecticForm` : integral curves of the Lagrangian vector
  field satisfy the Euler–Lagrange equations.
- `symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange` : solutions of the
  Euler–Lagrange equations solve the Lagrangian equation.
- `momentum_eq_comp_of_comp` : the momentum transforms as a covector.
- `force_eq_of_comp` : the transformation law of the force.
- `eulerLagrange_of_comp` : the Euler–Lagrange equations pull back along changes of coordinates.
- `snd_fderiv_linearLegendreMap_of_eventuallyEq_quadratic` : the rate of change of the momentum
  `G(q)(v, ·)` of a quadratic Lagrangian `½ G(q)(v, v)`.

## iii. Table of contents

- A. The Euler–Lagrange equations and Hamilton's equations
- B. Covariance of the Euler–Lagrange equations under changes of coordinates
- C. Quadratic Lagrangians

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange` and
  `TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance`.

-/

/-! ## A. The Euler–Lagrange equations and Hamilton's equations -/

public section

open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Legendre map of a Lagrangian `L : E × E → ℝ` on a linear configuration space,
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

/-- The Legendre map of a `C²` Lagrangian is differentiable. Near a point where `L` is `C²`,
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

/-- The Lagrangian equation with an external force is the force law, pointwise. Let `L` be `C²` at
`x = (q, v)`, let `f` be a covector and let `X` be a vector with base component `X.1 = v`. Then `X`
solves the forced Lagrangian equation `ω(dFL X, dFL W) = dE_L(W) - f(W.1)` for every `W`, where `ω`
is the canonical symplectic form of `E × E'`, exactly when the momentum changes along `X` by the
total force: `d(∂_v L)(X) = ∂_q L(q, v) + f`. -/
theorem symplecticForm_fderiv_linearLegendreMap_apply_eq_sub_iff {L : E × E → ℝ} {x X : E × E}
    (hL : ContDiffAt ℝ 2 L x) (hX₁ : X.1 = x.2) (f : E →L[ℝ] ℝ) :
    (∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) x X)
      (fderiv ℝ (linearLegendreMap L) x W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) x W - f W.1) ↔
      (fderiv ℝ (linearLegendreMap L) x X).2 = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 + f := by
  have hF : DifferentiableAt ℝ (fun y ↦ (linearLegendreMap L y).2) x :=
    (differentiableAt_linearLegendreMap hL).snd
  have hLd : DifferentiableAt ℝ L x := hL.differentiableAt (by norm_num)
  have hFL : HasFDerivAt (linearLegendreMap L)
      ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ (fun y ↦ (linearLegendreMap L y).2) x)) x :=
    hasFDerivAt_fst.prodMk hF.hasFDerivAt
  have hE : HasFDerivAt (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) _ x :=
    (hF.hasFDerivAt.clm_apply hasFDerivAt_snd).sub hLd.hasFDerivAt
  constructor
  · -- Pair `X` with the horizontal vector `(b, 0)`: the mixed second derivatives of `L` along `b`
    -- occur on both sides and cancel, as `X.1 = v`, leaving `d(∂_v L)(X) b = ∂_q L b + f b`.
    intro hX
    ext b
    have h := hX (b, 0)
    rw [hFL.fderiv, hE.fderiv, strongDualCotangentSymplecticForm_apply] at h
    have hslice : fderiv ℝ L x (b, 0) = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 b := by
      rw [fderiv_slice_left hLd]
      simp only [coe_comp, Function.comp_apply, inl_apply]
    simp only [ContinuousLinearMap.prod_apply, coe_fst', coe_snd', sub_apply, add_apply,
      comp_apply, map_zero, flip_apply, hslice, hX₁] at h
    rw [hFL.fderiv]
    simp only [ContinuousLinearMap.prod_apply, add_apply]
    linarith
  · -- `dL(W)` splits into the force `∂_q L(W.1)` and the momentum `∂_v L(W.2)`; the momentum term
    -- cancels in `dE_L(W)`, and the force terms match the pairing of `dFL X` with `W.1`.
    intro hX W
    have hsplit : fderiv ℝ L x W =
        fderiv ℝ (fun q ↦ L (q, x.2)) x.1 W.1 + (linearLegendreMap L x).2 W.2 :=
      fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLd W
    rw [hFL.fderiv] at hX
    simp only [ContinuousLinearMap.prod_apply] at hX
    rw [hFL.fderiv, hE.fderiv, strongDualCotangentSymplecticForm_apply]
    simp only [ContinuousLinearMap.prod_apply, coe_fst', sub_apply, add_apply, comp_apply,
      flip_apply, coe_snd', hX, hX₁, hsplit]
    ring

/-- The Lagrangian equation is the force law, pointwise. Let `L` be `C²` at `x = (q, v)` and
let `X` be a vector with base component `X.1 = v`. Then `X` solves the Lagrangian equation
`ω(dFL X, dFL W) = dE_L(W)` for every `W`, where `ω` is the canonical symplectic form of `E × E'`,
exactly when the momentum changes along `X` by the force: `d(∂_v L)(X) = ∂_q L(q, v)`. -/
theorem symplecticForm_fderiv_linearLegendreMap_apply_eq_iff {L : E × E → ℝ} {x X : E × E}
    (hL : ContDiffAt ℝ 2 L x) (hX₁ : X.1 = x.2) :
    (∀ W, strongDualCotangentSymplecticForm (fderiv ℝ (linearLegendreMap L) x X)
      (fderiv ℝ (linearLegendreMap L) x W) =
        fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) x W) ↔
      (fderiv ℝ (linearLegendreMap L) x X).2 = fderiv ℝ (fun q ↦ L (q, x.2)) x.1 := by
  simpa using symplecticForm_fderiv_linearLegendreMap_apply_eq_sub_iff hL hX₁ 0

/-- Integral curves of the Lagrangian vector field satisfy the Euler–Lagrange equation. Let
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
  rw [← (symplecticForm_fderiv_linearLegendreMap_apply_eq_iff hL hX₁).1 hX]
  exact h.snd

/-- Solutions of the Euler–Lagrange equation solve the Lagrangian equation. Let `L` be `C²` at
`(q t, v t)`, and let the curve `s ↦ (q s, v s)` have velocity `X` at `t`. If `q'(t) = v(t)` and
`d/dt ∂_v L(q, v) = ∂_q L(q, v)` at `t`, then `X.1 = v t` and `X` solves the Lagrangian equation
`ω(dFL X, dFL W) = dE_L(W)` for every `W`. -/
theorem symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange {L : E × E → ℝ}
    {q v : ℝ → E} {X : E × E} {t : ℝ} (hL : ContDiffAt ℝ 2 L (q t, v t))
    (hγ : HasDerivAt (fun s ↦ (q s, v s)) X t) (hq : HasDerivAt q (v t) t)
    (hEuler : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t) :
    X.1 = v t ∧ ∀ W, strongDualCotangentSymplecticForm
        (fderiv ℝ (linearLegendreMap L) (q t, v t) X)
        (fderiv ℝ (linearLegendreMap L) (q t, v t) W) =
      fderiv ℝ (fun y ↦ (linearLegendreMap L y).2 y.2 - L y) (q t, v t) W := by
  have hX₁ : X.1 = v t := HasDerivAt.unique hγ.fst hq
  -- The momentum along the curve is the second component of its Legendre lift.
  have h : HasDerivAt (fun s ↦ linearLegendreMap L (q s, v s))
      (fderiv ℝ (linearLegendreMap L) (q t, v t) X) t :=
    (differentiableAt_linearLegendreMap hL).hasFDerivAt.comp_hasDerivAt_of_eq t hγ rfl
  exact ⟨hX₁, (symplecticForm_fderiv_linearLegendreMap_apply_eq_iff hL hX₁).2
    (HasDerivAt.unique h.snd hEuler)⟩

variable [FiniteDimensional ℝ E]

end

/-! ## B. Covariance of the Euler–Lagrange equations under changes of coordinates -/

public section

open ContinuousLinearMap Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The momentum transforms as a covector. Let `φ : E → F` be a map of configuration spaces,
and let `ℓ` and `ℓ'` be Lagrangians on `E` and `F` with `ℓ(q, u) = ℓ'(φ q, Dφ_q u)` for velocities
`u` near `v`, where `u ↦ ℓ'(φ q, u)` is differentiable at `Dφ_q v`. Then the momentum of `ℓ` at
`(q, v)` is the momentum of `ℓ'` at `(φ q, Dφ_q v)` composed with `Dφ_q`. -/
theorem momentum_eq_comp_of_comp {ℓ : E × E → ℝ} {ℓ' : F × F → ℝ} {φ : E → F} {x : E × E}
    (hL : (fun u ↦ ℓ (x.1, u)) =ᶠ[𝓝 x.2] fun u ↦ ℓ' (φ x.1, fderiv ℝ φ x.1 u))
    (hL' : DifferentiableAt ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)) :
    fderiv ℝ (fun u ↦ ℓ (x.1, u)) x.2 =
      (fderiv ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)).comp (fderiv ℝ φ x.1) := by
  rw [hL.fderiv_eq]
  exact (hL'.hasFDerivAt.comp x.2 (fderiv ℝ φ x.1).hasFDerivAt).fderiv

/-- The transformation law of the force. Let `φ : E → F` be differentiable at `q`, with
`Dφ` differentiable at `q`, and let `ℓ` and `ℓ'` be Lagrangians on `E` and `F` with
`ℓ(y, v) = ℓ'(φ y, Dφ_y v)` for positions `y` near `q`, where `ℓ'` is differentiable at
`(φ q, Dφ_q v)`. Then the force of `ℓ` at `(q, v)` is

`∂_q ℓ(q, v) = ∂_q ℓ'(φ q, Dφ_q v) ∘ Dφ_q + ∂_v ℓ'(φ q, Dφ_q v) ∘ D²φ_q(·, v)`. -/
theorem force_eq_of_comp {ℓ : E × E → ℝ} {ℓ' : F × F → ℝ} {φ : E → F} {x : E × E}
    (hL : (fun y ↦ ℓ (y, x.2)) =ᶠ[𝓝 x.1] fun y ↦ ℓ' (φ y, fderiv ℝ φ y x.2))
    (hL' : DifferentiableAt ℝ ℓ' (φ x.1, fderiv ℝ φ x.1 x.2)) (hφ : DifferentiableAt ℝ φ x.1)
    (hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x.1) :
    fderiv ℝ (fun y ↦ ℓ (y, x.2)) x.1 =
      (fderiv ℝ (fun y ↦ ℓ' (y, fderiv ℝ φ x.1 x.2)) (φ x.1)).comp (fderiv ℝ φ x.1) +
        (fderiv ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)).comp
          ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2) := by
  -- The map `y ↦ (φ y, Dφ_y v)` has derivative `a ↦ (Dφ_q a, D²φ_q a v)` at `q`.
  have hT : HasFDerivAt (fun y ↦ (φ y, fderiv ℝ φ y x.2))
      ((fderiv ℝ φ x.1).prod ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2)) x.1 :=
    hφ.hasFDerivAt.prodMk ((hDφ.hasFDerivAt.clm_apply (hasFDerivAt_const x.2 x.1)).congr_fderiv
      (by simp))
  have hd : HasFDerivAt (fun y ↦ ℓ' (φ y, fderiv ℝ φ y x.2))
      ((fderiv ℝ ℓ' (φ x.1, fderiv ℝ φ x.1 x.2)).comp
        ((fderiv ℝ φ x.1).prod ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2))) x.1 :=
    hL'.hasFDerivAt.comp x.1 hT
  rw [hL.fderiv_eq, hd.fderiv]
  ext a
  simp [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hL']

variable {L : ℝ → E × E → ℝ} {L' : ℝ → F × F → ℝ} {φ : E → F} {q v : ℝ → E} {t : ℝ}

/-- The Euler–Lagrange expression transforms as a covector. Let `q` have velocity `v t` at `t`,
let `φ : E → F` be `C²` at `q t`, and let the Lagrangians be related by
`L(s, y, u) = L'(s, φ y, Dφ_y u)` near `(q s, v s)` for times `s` near `t`, with `L' s`
differentiable at `(φ (q s), Dφ_{q s} (v s))`. If the momentum `∂_v L'` along the image curve
`(φ ∘ q, Dφ_q v)` has derivative `P` at `t`, then the momentum `∂_v L` along `(q, v)` has
derivative `∂_q L(t, q, v) + (P - ∂_q L'(t, φ q, Dφ_q v)) ∘ Dφ_q` at `t`. -/
theorem hasDerivAt_momentum_of_comp (hq : HasDerivAt q (v t) t) (hφ : ContDiffAt ℝ 2 φ (q t))
    (hL : ∀ᶠ s in 𝓝 t, L s =ᶠ[𝓝 (q s, v s)] fun y ↦ L' s (φ y.1, fderiv ℝ φ y.1 y.2))
    (hL' : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (L' s) (φ (q s), fderiv ℝ φ (q s) (v s)))
    {P : StrongDual ℝ F}
    (hp : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s))) P t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t) +
        (P - fderiv ℝ (fun y ↦ L' t (y, fderiv ℝ φ (q t) (v t))) (φ (q t))).comp
          (fderiv ℝ φ (q t))) t := by
  have hφd : DifferentiableAt ℝ φ (q t) := hφ.differentiableAt (by norm_num)
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) (q t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ φ (q t) := hφ.isSymmSndFDerivAt (by simp)
  -- Near `t`, the momentum of `L` is that of `L'` composed with `Dφ_{q s}`.
  have hmom : (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s)) =ᶠ[𝓝 t] fun s ↦
      (fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s))).comp
        (fderiv ℝ φ (q s)) := by
    filter_upwards [hL, hL'] with s hs hs'
    exact momentum_eq_comp_of_comp (ℓ := L s) (ℓ' := L' s) (φ := φ) (x := (q s, v s))
      (hs.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))
      (hs'.comp (fderiv ℝ φ (q s) (v s)) (hasFDerivAt_prodMk_right _ _).differentiableAt)
  have hA : HasDerivAt (fun s ↦ fderiv ℝ φ (q s)) (fderiv ℝ (fderiv ℝ φ) (q t) (v t)) t :=
    hDφ.hasFDerivAt.comp_hasDerivAt t hq
  have hforce := force_eq_of_comp (ℓ := L t) (ℓ' := L' t) (φ := φ) (x := (q t, v t))
    (hL.self_of_nhds.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds))
    hL'.self_of_nhds hφd hDφ
  refine ((hp.clm_comp hA).congr_of_eventuallyEq hmom).congr_deriv ?_
  rw [hforce]
  ext w
  simp [hsymm (v t) w]
  ring

/-- Euler–Lagrange equations pull back along changes of coordinates. Let `q` have velocity
`v t` at `t`, let `φ : E → F` be `C²` at `q t`, and let the Lagrangians be related by
`L(s, y, u) = L'(s, φ y, Dφ_y u)` near `(q s, v s)` for times `s` near `t`, with `L' s`
differentiable at `(φ (q s), Dφ_{q s} (v s))`. If the image curve `φ ∘ q` with velocity field
`Dφ_q v` satisfies the Euler–Lagrange equation of `L'` at `t`, then `q` with velocity field `v`
satisfies the Euler–Lagrange equation of `L` at `t`. No invertibility of `Dφ` is needed. -/
theorem eulerLagrange_of_comp (hq : HasDerivAt q (v t) t) (hφ : ContDiffAt ℝ 2 φ (q t))
    (hL : ∀ᶠ s in 𝓝 t, L s =ᶠ[𝓝 (q s, v s)] fun y ↦ L' s (φ y.1, fderiv ℝ φ y.1 y.2))
    (hL' : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (L' s) (φ (q s), fderiv ℝ φ (q s) (v s)))
    (hEuler : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s)))
      (fderiv ℝ (fun y ↦ L' t (y, fderiv ℝ φ (q t) (v t))) (φ (q t))) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t := by
  simpa using hasDerivAt_momentum_of_comp hq hφ hL hL' hEuler

end

/-! ## C. Quadratic Lagrangians -/

public section

open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The momentum of a quadratic Lagrangian. Let `L` agree near `x` with the quadratic form
`½ G(q)(v, v)` of a family `G` of bilinear forms that are symmetric near `x.1`. Near `x` the
Legendre map of `L` then sends `(q, v)` to `(q, G(q)(v, ·))`. -/
theorem linearLegendreMap_eventuallyEq_of_eventuallyEq_quadratic {ℓ : E × E → ℝ}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E × E}
    (hsymm : ∀ᶠ q in 𝓝 x.1, ∀ u w, G q u w = G q w u)
    (hℓ : ℓ =ᶠ[𝓝 x] fun y ↦ 2⁻¹ * G y.1 y.2 y.2) :
    linearLegendreMap ℓ =ᶠ[𝓝 x] fun y ↦ (y.1, G y.1 y.2) := by
  filter_upwards [hℓ.eventuallyEq_nhds, continuousAt_fst.eventually hsymm] with y hy hsy
  refine Prod.ext rfl ?_
  rw [linearLegendreMap_snd]
  -- Along the velocities at `y.1` the Lagrangian is the quadratic form of `G y.1`.
  have hslice : (fun u ↦ ℓ (y.1, u)) =ᶠ[𝓝 y.2] fun u ↦ 2⁻¹ * G y.1 u u :=
    (Continuous.prodMk_right y.1).continuousAt.eventually hy
  rw [hslice.fderiv_eq, ((G y.1).hasFDerivAt_apply_self y.2).const_mul 2⁻¹ |>.fderiv]
  ext w
  simp only [smul_apply, add_apply, flip_apply, smul_eq_mul, hsy w y.2]
  ring

/-- The rate of change of the momentum of a quadratic Lagrangian. Let `L` agree near `x = (q, v)`
with the quadratic form `½ G(q)(v, v)` of a family `G` of bilinear forms that are symmetric near `q`
and differentiable at `q`. Along `X` the momentum then changes by `DG(X.1)(v, ·) + G(q)(X.2, ·)`. -/
theorem snd_fderiv_linearLegendreMap_of_eventuallyEq_quadratic {ℓ : E × E → ℝ}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E × E} (hG : DifferentiableAt ℝ G x.1)
    (hsymm : ∀ᶠ q in 𝓝 x.1, ∀ u w, G q u w = G q w u)
    (hℓ : ℓ =ᶠ[𝓝 x] fun y ↦ 2⁻¹ * G y.1 y.2 y.2) (X : E × E) :
    (fderiv ℝ (linearLegendreMap ℓ) x X).2 = fderiv ℝ G x.1 X.1 x.2 + G x.1 X.2 := by
  have hP : HasFDerivAt (fun y : E × E ↦ G y.1 y.2)
      ((fderiv ℝ G x.1 ∘L ContinuousLinearMap.fst ℝ E E).flip x.2 +
        G x.1 ∘L ContinuousLinearMap.snd ℝ E E) x := by
    rw [add_comm]
    exact (hG.hasFDerivAt.comp x hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (p := x))
  rw [(linearLegendreMap_eventuallyEq_of_eventuallyEq_quadratic hsymm hℓ).fderiv_eq,
    (hasFDerivAt_fst.prodMk hP).fderiv]
  simp

/-- The force of a quadratic Lagrangian. Let `L` agree near `x = (q, v)` with the quadratic form
`½ G(q)(v, v)` of a family `G` of bilinear forms differentiable at `q`. Its derivative in the
position is then `w ↦ ½ DG(w)(v, v)`. -/
theorem fderiv_slice_left_apply_of_eventuallyEq_quadratic {ℓ : E × E → ℝ}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E × E} (hG : DifferentiableAt ℝ G x.1)
    (hℓ : ℓ =ᶠ[𝓝 x] fun y ↦ 2⁻¹ * G y.1 y.2 y.2) (w : E) :
    fderiv ℝ (fun q ↦ ℓ (q, x.2)) x.1 w = 2⁻¹ * fderiv ℝ G x.1 w x.2 x.2 := by
  have hslice : (fun q ↦ ℓ (q, x.2)) =ᶠ[𝓝 x.1] fun q ↦ 2⁻¹ * G q x.2 x.2 :=
    (Continuous.prodMk_left x.2).continuousAt.eventually hℓ
  rw [hslice.fderiv_eq,
    (((hG.hasFDerivAt.clm_apply (hasFDerivAt_const x.2 x.1)).clm_apply
      (hasFDerivAt_const x.2 x.1)).const_mul 2⁻¹).fderiv]
  simp

end
