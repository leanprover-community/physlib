/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Einstein.OfRiemann
public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!

# `f(R)` gravity and the Starobinsky model

Field equations, trace dynamics, Starobinsky potential, and Einstein-frame slow-roll plateau in
`f(R)` gravity on `SpaceTime d` with a `CoordinateMetric d` and a `RiemannTensor d`.

## i. Overview

Metric `f(R)` gravity replaces the Einstein–Hilbert Lagrangian `R` by a nonlinear function
`f(R)`, yielding fourth-order metric equations containing a propagating scalar mode `φ = f'(R)`
with mass squared `1 / (3 f''(R))`.

This module defines `FRTheory` (a potential `f` together with its derivative `df = f'`), isolates
the algebraic curvature equations from the fourth-order derivative terms
`-∇_i ∇_j f'(R) + g_{ij} □f'(R)` (which vanish whenever `f'` is constant, i.e., for
constant-scalar or General Relativity solutions), and formalises:

- the algebraic part `FRTheory.algebraicFieldEqn` of the `f(R)` field equation and its reduction to
  `G + Λ g` when `FRTheory.generalRelativity Λ` is chosen (`linear_is_einstein`);
- the `(1 + d)`-dimensional trace identity
  `f'(R) R - ((d+1)/2) f(R) + d □f'` (`trace_algebraicFieldEqn`) and its four-dimensional
  `3 □f'` specialisation (`trace_algebraicFieldEqn_four`);
- Starobinsky's `R + α R²` model (`FRTheory.starobinsky α`), its Legendre potential
  `(φ - 1)² / (8 α)`, and the Einstein-frame plateau `U(φ) = (1 - 1/φ)² / (8 α) → 1 / (8 α)` as
  `φ → ∞`.

## ii. Key results

- `FRTheory`, `FRTheory.generalRelativity`, `FRTheory.starobinsky` : `f(R)` gravity model
  specified by `f` and `df`, with General Relativity and Starobinsky instances.
- `FRTheory.algebraicFieldEqnComp`, `linear_is_einstein` : algebraic `f(R)` equations and recovery
  of `G + Λ g`.
- `metricTraceComp`, `trace_algebraicFieldEqnComp`, `trace_algebraicFieldEqn`,
  `trace_algebraicFieldEqn_four` : metric trace and trace equation showing the propagating scalar
  mode.
- `starobinskyPotential`, `starobinsky_scalar_inversion`, `starobinskyPotential_eq`,
  `starobinsky_nonconstant_deriv` : Starobinsky `R + α R²` potential and scalar degree of freedom.
- `FRTheory.einsteinFrameMetric`, `einsteinFramePotential`, `starobinsky_einsteinFrame_form`,
  `starobinsky_plateau` : Jordan-to-Einstein conformal rescaling, Einstein-frame potential, and
  asymptotic slow-roll plateau.

## iii. Table of contents

- A. Field equations and trace identity
- B. Starobinsky `R + α R²` model and Einstein-frame plateau

## iv. References

* Hans A. Buchdahl, *Non-Linear Lagrangians and Cosmological Theory*, *Monthly Notices of the Royal
  Astronomical Society* 150, pp. 1-8 (1970), Sec. 2 (https://doi.org/10.1093/mnras/150.1.1).
  [ref: Buchdahl1970]
* Alexei A. Starobinsky, *A New Type of Isotropic Cosmological Models Without Singularity*, *Physics
  Letters B* 91, pp. 99-102 (1980), pp. 99-100 (https://doi.org/10.1016/0370-2693(80)90670-X).
  [ref: Starobinsky1980]
* Thomas P. Sotiriou and Valerio Faraoni, *f(R) Theories of Gravity*, *Reviews of Modern Physics*
  82, pp. 451-497 (2010), Sec. II (https://arxiv.org/pdf/0805.1726#page=3) and Sec. III
  (https://arxiv.org/pdf/0805.1726#page=13). [ref: SotiriouFaraoni2010]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace FRGravity

open CoordinateMetric TensorSpecies Tensor realLorentzTensor
open scoped realLorentzTensor

/-!

## A. Field equations and trace identity

Evaluating the variational derivative of `f(R)` produces `T.algebraicFieldEqnComp` plus covariant
second derivatives of `T.df`; taking the metric trace isolates the dynamical scalar mode.

-/

/-- A metric `f(R)` gravity theory specified by the scalar-curvature Lagrangian `f(R)` and its
first derivative `df(R) = f'(R)`. -/
structure FRTheory where
  /-- Scalar-curvature Lagrangian function `f(R)`. -/
  f : ℝ → ℝ
  /-- First derivative `f'(R)` entering the field equations. -/
  df : ℝ → ℝ
  /-- The stored derivative agrees with the derivative of `f` at every curvature. -/
  deriv_eq : ∀ R, HasDerivAt f (df R) R

/-- General Relativity with cosmological constant `Λ`, realized as `f(R) = R - 2 Λ`. -/
def FRTheory.generalRelativity (Λ : ℝ) : FRTheory where
  f S := S - 2 * Λ
  df _ := 1
  deriv_eq R := by
    simpa using (hasDerivAt_id R).sub_const (2 * Λ)

/-- Starobinsky quadratic gravity `f(R) = R + α R²`. -/
def FRTheory.starobinsky (α : ℝ) : FRTheory where
  f S := S + α * S ^ 2
  df S := 1 + 2 * α * S
  deriv_eq R := by
    have h := (hasDerivAt_id R).add ((hasDerivAt_pow 2 R).const_mul α)
    convert h using 1
    · ext S
      simp only [Pi.add_apply, id]
    · ring

@[simp]
lemma FRTheory.starobinsky_f (α S : ℝ) : (FRTheory.starobinsky α).f S = S + α * S ^ 2 := rfl

@[simp]
lemma FRTheory.starobinsky_df (α S : ℝ) : (FRTheory.starobinsky α).df S = 1 + 2 * α * S := rfl

/-- Standard-basis Ricci scalar of `R` with respect to the inverse metric of `C` at `x`. -/
noncomputable def ricciScalarAt {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (R : RiemannTensor d) : ℝ :=
  ricciScalarOfRiemann (C.ginvComp x) R

/-- Contravariant metric trace `g^{μν} A_{μν}` of a rank-2 component array at `x`. -/
noncomputable def metricTraceComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (A : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x μ ν * A μ ν

/-- `metricTraceComp` is additive over pointwise sums. -/
lemma metricTraceComp_add {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (A B : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    metricTraceComp C x (fun μ ν => A μ ν + B μ ν) =
      metricTraceComp C x A + metricTraceComp C x B := by
  simp only [metricTraceComp, mul_add, Finset.sum_add_distrib]

/-- `metricTraceComp` is linear over pointwise differences. -/
lemma metricTraceComp_sub {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (A B : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    metricTraceComp C x (fun μ ν => A μ ν - B μ ν) =
      metricTraceComp C x A - metricTraceComp C x B := by
  simp only [metricTraceComp, mul_sub, Finset.sum_sub_distrib]

/-- `metricTraceComp` pulls out a scalar factor. -/
lemma metricTraceComp_smul {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) (c : ℝ)
    (A : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    metricTraceComp C x (fun μ ν => c * A μ ν) = c * metricTraceComp C x A := by
  simp only [metricTraceComp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The metric trace of the metric components `C.gComp x` is the spacetime dimension `d + 1`. -/
lemma metricTraceComp_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) :
    metricTraceComp C x (fun μ ν => C.gComp x μ ν) = (d : ℝ) + 1 := by
  simpa [metricTraceComp, mul_comm] using C.sum_ginvComp_mul_gComp hx

/-- The metric trace of the Ricci components of `R` is `ricciScalarAt C x R`. -/
lemma metricTraceComp_ricciOfRiemannComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (R : RiemannTensor d) :
    metricTraceComp C x (fun μ ν => ricciOfRiemannComp (C.ginvComp x) R μ ν) =
      ricciScalarAt C x R := rfl

/-- The metric trace of a scalar multiple of the metric components is `c * (d + 1)`. -/
lemma metricTraceComp_mul_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (c : ℝ) :
    metricTraceComp C x (fun μ ν => c * C.gComp x μ ν) = c * ((d : ℝ) + 1) := by
  rw [metricTraceComp_smul, metricTraceComp_gComp C hx]

/-- The algebraic metric-formalism `f(R)` field equation tensor
`f'(R) Ric_{ij} - (1/2) f(R) g_{ij}` evaluated on a spacetime metric and Riemann curvature tensor
(exact when `f'(R)` is constant so `-∇_i ∇_j f' + g_{ij} □f'` vanishes). -/
noncomputable def FRTheory.algebraicFieldEqnComp (T : FRTheory) {d : ℕ}
    (C : CoordinateMetric d) (x : SpaceTime d) (R : RiemannTensor d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  T.df (ricciScalarAt C x R) * ricciOfRiemannComp (C.ginvComp x) R μ ν
    - (1 / 2) * T.f (ricciScalarAt C x R) * C.gComp x μ ν

/-- The algebraic `f(R)` field equation as a covariant real Lorentz tensor on `SpaceTime d`. -/
noncomputable def FRTheory.algebraicFieldEqn (T : FRTheory) {d : ℕ}
    (C : CoordinateMetric d) (x : SpaceTime d) (R : RiemannTensor d) : ℝT[d, .down, .down] :=
  covTensorOfComp (T.algebraicFieldEqnComp C x R)

/-- The components of `T.algebraicFieldEqn` are `T.algebraicFieldEqnComp`. -/
@[simp] lemma FRTheory.algebraicFieldEqn_comp (T : FRTheory) {d : ℕ}
    (C : CoordinateMetric d) (x : SpaceTime d) (R : RiemannTensor d)
    (μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr (T.algebraicFieldEqn C x R) ![μ, ν] =
      T.algebraicFieldEqnComp C x R μ ν := by
  simp [FRTheory.algebraicFieldEqn, covTensorOfComp_basis_repr]

/-- `f(R) = R - 2 Λ` reduces exactly to general relativity with cosmological constant `Λ`, whose
equations read `G + Λ g = 0`. -/
lemma linear_is_einstein {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (R : RiemannTensor d) (Λ : ℝ) :
    (FRTheory.generalRelativity Λ).algebraicFieldEqnComp C x R
      = fun μ ν => einsteinOfRiemannComp (C.gComp x) (C.ginvComp x) R μ ν
          + Λ * C.gComp x μ ν := by
  funext μ ν
  simp only [FRTheory.algebraicFieldEqnComp, FRTheory.generalRelativity, ricciScalarAt,
    einsteinOfRiemannComp_def]
  ring

/-- Trace of the algebraic `f(R)` field equation tensor `T.algebraicFieldEqnComp C x R` in
`1 + d` dimensions, yielding `f'(R) R - ((d + 1) / 2) f(R)`. -/
lemma trace_algebraicFieldEqnComp (T : FRTheory) {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (R : RiemannTensor d) :
    metricTraceComp C x (T.algebraicFieldEqnComp C x R) =
      T.df (ricciScalarAt C x R) * ricciScalarAt C x R
        - (1 / 2) * T.f (ricciScalarAt C x R) * ((d : ℝ) + 1) := by
  have hfun : T.algebraicFieldEqnComp C x R =
      fun μ ν => T.df (ricciScalarAt C x R) * ricciOfRiemannComp (C.ginvComp x) R μ ν
        - ((1 / 2) * T.f (ricciScalarAt C x R)) * C.gComp x μ ν := rfl
  rw [hfun, metricTraceComp_sub, metricTraceComp_smul, metricTraceComp_mul_g C hx,
    metricTraceComp_ricciOfRiemannComp]

/-- Trace of the full metric-formalism `f(R)` field equation tensor including `g_{ij} □f' -
∇_i ∇_j f'` in `1 + d` dimensions, yielding `f'(R) R - ((d + 1)/2) f(R) + d □f'`. -/
lemma trace_algebraicFieldEqn (T : FRTheory) {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (R : RiemannTensor d) (box : ℝ)
    (d2 : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (hbox : metricTraceComp C x d2 = box) :
    metricTraceComp C x (fun μ ν =>
        T.algebraicFieldEqnComp C x R μ ν + (C.gComp x μ ν * box - d2 μ ν))
      = T.df (ricciScalarAt C x R) * ricciScalarAt C x R
        - (1 / 2) * T.f (ricciScalarAt C x R) * ((d : ℝ) + 1) + (d : ℝ) * box := by
  have hbox_mul : (fun μ ν => C.gComp x μ ν * box) = fun μ ν => box * C.gComp x μ ν := by
    funext μ ν; ring
  rw [metricTraceComp_add, trace_algebraicFieldEqnComp T C hx R, metricTraceComp_sub,
    hbox_mul, metricTraceComp_mul_g C hx, hbox]
  ring

/-- Four-dimensional trace of the `f(R)` field equation tensor, yielding
`f'(R) R - 2 f(R) + 3 □f'`. -/
lemma trace_algebraicFieldEqn_four (T : FRTheory) (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hx : x ∈ C.domain) (R : RiemannTensor 3) (box : ℝ)
    (d2 : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ) (hbox : metricTraceComp C x d2 = box) :
    metricTraceComp C x (fun μ ν =>
        T.algebraicFieldEqnComp C x R μ ν + (C.gComp x μ ν * box - d2 μ ν))
      = T.df (ricciScalarAt C x R) * ricciScalarAt C x R
        - 2 * T.f (ricciScalarAt C x R) + 3 * box := by
  rw [trace_algebraicFieldEqn T C hx R box d2 hbox]
  push_cast
  ring

/-!

## B. Starobinsky `R + α R²` model and Einstein-frame plateau

Legendre-transforming `FRTheory.starobinsky α` and rescaling to the Einstein frame produces a flat
exponential-approach slow-roll inflationary plateau `U(φ) → 1 / (8 α)`.

-/

/-- The Starobinsky Legendre potential `V(φ) = (φ - 1)² / (8 α)` associated with
`f(R) = R + α R²` and `φ = f'(R) = 1 + 2 α R`. -/
noncomputable def starobinskyPotential (α φ : ℝ) : ℝ := (φ - 1) ^ 2 / (8 * α)

/-- Evaluating `(FRTheory.starobinsky α).df` at `(φ - 1) / (2 * α)` recovers `φ`. -/
lemma starobinsky_scalar_inversion (α φ : ℝ) (hα : α ≠ 0) :
    (FRTheory.starobinsky α).df ((φ - 1) / (2 * α)) = φ := by
  have h2 : (2 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  rw [FRTheory.starobinsky_df]
  field_simp
  ring

/-- The Legendre transform `(φ R(φ) - f(R(φ))) / 2` for `FRTheory.starobinsky α` equals the
quadratic Starobinsky potential `(φ - 1)² / (8 α)`. -/
lemma starobinskyPotential_eq (α φ : ℝ) (hα : α ≠ 0) :
    (φ * ((φ - 1) / (2 * α)) - (FRTheory.starobinsky α).f ((φ - 1) / (2 * α))) / 2 =
      starobinskyPotential α φ := by
  have h2 : (2 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have h8 : (8 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  rw [FRTheory.starobinsky_f, starobinskyPotential]
  field_simp
  ring

/-- For nonzero `α`, `(FRTheory.starobinsky α).df` is non-constant, so `R + α R²` propagates an
extra scalar degree of freedom beyond general relativity. -/
lemma starobinsky_nonconstant_deriv (α : ℝ) (hα : α ≠ 0) :
    ∃ S : ℝ, (FRTheory.starobinsky α).df S ≠ 1 :=
  ⟨(2 - 1) / (2 * α), by rw [starobinsky_scalar_inversion α 2 hα]; norm_num⟩

/-- The Einstein-frame metric `g̃ = f'(R) g` obtained by conformally rescaling a Jordan-frame
coordinate metric `C` by the scalar degree of freedom `x ↦ T.df (R x)`. -/
noncomputable def FRTheory.einsteinFrameMetric (T : FRTheory) {d : ℕ}
    (C : CoordinateMetric d) (R : SpaceTime d → ℝ) : CoordinateMetric d :=
  Metrics.Conformal.conformal C (fun x => T.df (R x))

/-- The Einstein-frame potential `U(φ) = V(φ) / φ²` under conformal rescaling `g̃ = φ g` in 4D,
preserving `√(-g) V(φ) = √(-g̃) U(φ)` when `V` is the normalized Jordan-frame potential
`(φ R - f) / 2`. -/
noncomputable def einsteinFramePotential (V : ℝ → ℝ) (φ : ℝ) : ℝ := V φ / φ ^ 2

/-- In the Einstein frame, the Starobinsky potential equals `(φ - 1) ^ 2 / (8 * α * φ ^ 2)`. -/
lemma starobinsky_einsteinFrame (α φ : ℝ) (hα : α ≠ 0) (hφ : φ ≠ 0) :
    einsteinFramePotential (starobinskyPotential α) φ = (φ - 1) ^ 2 / (8 * α * φ ^ 2) := by
  have h8 : (8 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have hφ2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  simp only [einsteinFramePotential, starobinskyPotential]
  field_simp

/-- The Einstein-frame Starobinsky potential factors into the plateau form
`(1 / (8 * α)) * (1 - 1 / φ) ^ 2`. -/
lemma starobinsky_einsteinFrame_form (α φ : ℝ) (hα : α ≠ 0) (hφ : φ ≠ 0) :
    einsteinFramePotential (starobinskyPotential α) φ = (1 / (8 * α)) * (1 - 1 / φ) ^ 2 := by
  rw [starobinsky_einsteinFrame α φ hα hφ]
  have h8 : (8 : ℝ) * α * φ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 2 hφ)
  field_simp

/-- As the scalar field `φ → ∞`, the Einstein-frame Starobinsky potential approaches the slow-roll
plateau `1 / (8 * α)`. -/
lemma starobinsky_plateau (α : ℝ) (hα : α ≠ 0) :
    Filter.Tendsto (fun φ : ℝ => einsteinFramePotential (starobinskyPotential α) φ) Filter.atTop
      (nhds (1 / (8 * α))) := by
  have hinv : Filter.Tendsto (fun φ : ℝ => 1 / φ) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h1 : Filter.Tendsto (fun φ : ℝ => 1 - 1 / φ) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hsq : Filter.Tendsto (fun φ : ℝ => (1 - 1 / φ) ^ 2) Filter.atTop (nhds 1) := by
    simpa only [one_pow] using h1.pow 2
  have hmul : Filter.Tendsto (fun φ : ℝ => (1 / (8 * α)) * (1 - 1 / φ) ^ 2)
      Filter.atTop (nhds ((1 / (8 * α)) * 1)) := tendsto_const_nhds.mul hsq
  have heq : (fun φ : ℝ => einsteinFramePotential (starobinskyPotential α) φ)
      =ᶠ[Filter.atTop] fun φ : ℝ => (1 / (8 * α)) * (1 - 1 / φ) ^ 2 := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun b hb => hb⟩] with φ hφ
    exact starobinsky_einsteinFrame_form α φ hα (by linarith)
  refine Filter.Tendsto.congr' heq.symm ?_
  simpa only [mul_one] using hmul

end FRGravity

end GeneralRelativity.Modified
