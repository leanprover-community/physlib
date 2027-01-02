/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Physlib.Relativity.MinkowskiMatrix
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Conformal.NullVector
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.Common.RestAether
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Tensor–Vector–Scalar gravity (TeVeS)

The TeVeS disformal physical metric, its signature, and its null structure.

## i. Overview

TeVeS couples matter to a physical (Jordan) metric `g̃` built disformally from an Einstein
metric `g`, a scalar field `φ`, and a unit timelike vector field `U`. In the `+---` signature,
with rest-frame aether `U` of Minkowski norm `1`, the disformal metric is

`g̃ = e^{-2φ} (g - U ⊗ U) + e^{2φ} U ⊗ U`.

In an orthonormal frame where `g = η = diag(1, -1, -1, -1)` and `U = ∂_t`, this reduces to
`diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`.

On `SpaceTime 3` this module encodes that configuration as a `CoordinateMetric 3`. It proves
that the physical metric remains symmetric and Lorentzian (`g̃_{00} > 0`, `g̃_{ii} < 0`) for
every scalar field `φ`. It preserves the conformal spatial metric `e^{-2φ} δ` and admits an
explicit two-sided inverse. The final section gives the null cone and coordinate light speed
of the physical metric.

## ii. Key results

- `TeVeSMetric`, `TeVeSMetric.metric`, `TeVeSMetric.metricTensor`, `TeVeSMetric.metricInv` :
  TeVeS disformal metric data, physical metric as a `CoordinateMetric 3`, and the covariant
  metric and contravariant inverse as real Lorentz tensor fields.
- `TeVeSMetric.symm`, `TeVeSMetric.metricTensor_symm`, `TeVeSMetric.lorentzian`,
  `TeVeSMetric.spatial` : symmetry, preserved Lorentzian signature, and spatial conformal
  rescaling.
- `TeVeSMetric.quadraticForm`, `TeVeSMetric.null_iff`,
  `TeVeSMetric.coordinateLightSpeedSq`, `TeVeSMetric.null_coordinateLightSpeedSq` : the TeVeS
  null cone and coordinate light speed squared `e^{4φ}` of the disformal physical metric.

## iii. Table of contents

- A. The TeVeS physical metric and its inverse
- B. Signature, spatial rescaling, and inverse
- C. Null structure and coordinate light speed

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. The TeVeS physical metric and its inverse

In the aether rest frame, the disformal coupling reverses the scalar conformal exponent between the
timelike aether direction and the orthogonal spatial hypersurface.
-/

/-- Data determining the TeVeS disformal physical (Jordan) metric in an aether rest frame
for a scalar field `φ` on `SpaceTime 3`. -/
structure TeVeSMetric where
  /-- Scalar field `φ` on spacetime. -/
  φ : SpaceTime 3 → ℝ

/-- Covariant components of the TeVeS physical metric in the aether rest frame:
`g̃ = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def TeVeSMetric.metricComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (2 * T.φ x) else -Real.exp (-2 * T.φ x)
  else 0

/-- Contravariant components of the inverse TeVeS physical metric:
`diag(e^{-2φ}, -e^{2φ}, -e^{2φ}, -e^{2φ})`. -/
noncomputable def TeVeSMetric.metricInvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (-2 * T.φ x) else -Real.exp (2 * T.φ x)
  else 0

/-- The TeVeS physical (Jordan) metric in a frame where the unit timelike vector is `∂_t` and
the Einstein metric is `η`:
`g̃ = e^{-2φ}(g - U ⊗ U) + e^{2φ} U ⊗ U = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def TeVeSMetric.metric (T : TeVeSMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun x => TeVeSMetric.metricComp T x)
    (fun x => TeVeSMetric.metricInvComp T x)
    Set.univ
    (fun x μ ν => by
      simp only [TeVeSMetric.metricComp]
      by_cases h : μ = ν
      · subst ν; simp
      · simp [h, Ne.symm h])
    (fun x _ μ ν => by
      by_cases hμν : μ = ν
      · subst ν
        rw [Finset.sum_eq_single μ]
        · by_cases hμ : μ = Sum.inl 0
          · have e1 : TeVeSMetric.metricComp T x μ μ = Real.exp (2 * T.φ x) := by
              simp [TeVeSMetric.metricComp, hμ]
            have e2 : TeVeSMetric.metricInvComp T x μ μ = Real.exp (-2 * T.φ x) := by
              simp [TeVeSMetric.metricInvComp, hμ]
            rw [e1, e2, ← Real.exp_add]
            have hzero : 2 * T.φ x + -2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
          · have e1 : TeVeSMetric.metricComp T x μ μ = -Real.exp (-2 * T.φ x) := by
              simp [TeVeSMetric.metricComp, hμ]
            have e2 : TeVeSMetric.metricInvComp T x μ μ = -Real.exp (2 * T.φ x) := by
              simp [TeVeSMetric.metricInvComp, hμ]
            rw [e1, e2, neg_mul_neg, ← Real.exp_add]
            have hzero : -2 * T.φ x + 2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
        · intro ρ _ hρ
          simp [TeVeSMetric.metricComp, Ne.symm hρ]
        · intro h
          exact absurd (Finset.mem_univ μ) h
      · have hzero : ∀ ρ : Fin 1 ⊕ Fin 3,
            TeVeSMetric.metricComp T x μ ρ * TeVeSMetric.metricInvComp T x ρ ν = 0 := by
          intro ρ
          by_cases hμρ : μ = ρ
          · subst ρ
            simp [TeVeSMetric.metricComp, TeVeSMetric.metricInvComp, hμν]
          · simp [TeVeSMetric.metricComp, TeVeSMetric.metricInvComp, hμρ]
        rw [Finset.sum_congr rfl (fun ρ _ => hzero ρ), Finset.sum_const_zero]
        simp [hμν])

/-- The covariant TeVeS physical metric `g̃_{μν}` as a real Lorentz tensor field. -/
noncomputable def TeVeSMetric.metricTensor (T : TeVeSMetric) (x : SpaceTime 3) :
    ℝT[3, .down, .down] :=
  T.metric.g x

/-- The inverse TeVeS physical metric `g̃⁻¹` as a tensor field on `SpaceTime 3`. -/
noncomputable def TeVeSMetric.metricInv (T : TeVeSMetric) (x : SpaceTime 3) :
    ℝT[3, .up, .up] :=
  T.metric.ginv x

/-- Covariant components of the TeVeS physical metric are `TeVeSMetric.metricComp`. -/
@[simp] lemma TeVeSMetric.metric_gComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = TeVeSMetric.metricComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Contravariant components of the TeVeS inverse metric are `TeVeSMetric.metricInvComp`. -/
@[simp] lemma TeVeSMetric.metric_ginvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.ginvComp x μ ν = TeVeSMetric.metricInvComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Standard-basis components of `TeVeSMetric.metricTensor` are `TeVeSMetric.metricComp`. -/
@[simp] lemma TeVeSMetric.metricTensor_basis_repr_apply (T : TeVeSMetric) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr (T.metricTensor x) b =
      TeVeSMetric.metricComp T x (b 0) (b 1) := by
  simp only [TeVeSMetric.metricTensor, CoordinateMetric.g_basis_repr_apply,
    TeVeSMetric.metric_gComp]

/-- Standard-basis components of `TeVeSMetric.metricInv` are `TeVeSMetric.metricInvComp`. -/
@[simp] lemma TeVeSMetric.metricInv_basis_repr_apply (T : TeVeSMetric) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.up, .up]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.up, .up]).repr (T.metricInv x) b =
      TeVeSMetric.metricInvComp T x (b 0) (b 1) := by
  rw [TeVeSMetric.metricInv, CoordinateMetric.ginv_basis_repr_apply]
  exact TeVeSMetric.metric_ginvComp T x (b 0) (b 1)

/-- Symmetry of the TeVeS physical metric components. -/
lemma TeVeSMetric.symm (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = T.metric.gComp x ν μ :=
  T.metric.gComp_symm x μ ν

/-- The TeVeS physical metric tensor is symmetric in its two indices. -/
lemma TeVeSMetric.metricTensor_symm (T : TeVeSMetric) (x : SpaceTime 3) :
    {T.metricTensor x | μ ν = T.metricTensor x | ν μ}ᵀ :=
  T.metric.symm x

/-!
## B. Signature, spatial rescaling, and inverse

Positivity of the real exponential guarantees preserved Lorentzian signature and exact
invertibility for every scalar field `φ`.
-/

/-- The TeVeS physical metric remains Lorentzian for every scalar field `φ`: one positive temporal
entry and three negative spatial entries. -/
lemma TeVeSMetric.lorentzian (T : TeVeSMetric) (x : SpaceTime 3) :
    0 < T.metric.gComp x (Sum.inl 0) (Sum.inl 0) ∧
      ∀ i : Fin 3, T.metric.gComp x (Sum.inr i) (Sum.inr i) < 0 := by
  have h1 : 0 < Real.exp (2 * T.φ x) := Real.exp_pos _
  have h2 : 0 < Real.exp (-(2 * T.φ x)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · simp [TeVeSMetric.metricComp, h1]
  · intro i
    simp [TeVeSMetric.metricComp, h2]

/-- The spatial block of the TeVeS physical metric is the conformal rescaling `-e^{-2φ} δ`. -/
lemma TeVeSMetric.spatial (T : TeVeSMetric) (x : SpaceTime 3) (i : Fin 3) :
    T.metric.gComp x (Sum.inr i) (Sum.inr i) = -Real.exp (-2 * T.φ x) := by
  simp [TeVeSMetric.metricComp]

/-!
## C. Null structure and coordinate light speed

The TeVeS physical metric is not conformal to `η` in the presence of a nonconstant scalar field:
its null cone satisfies `e^{2φ} (v^t)² = e^{-2φ} |v|²`, so the coordinate light speed is `e^{2φ}`
in the aether rest frame. This contrasts with Nordström's conformal `φ² η`, where the null cone is
unchanged.
-/

/-- The metric quadratic form of the TeVeS physical metric in the aether rest frame:
`e^{2φ} (v^t)² - e^{-2φ} |v|²`. -/
lemma TeVeSMetric.quadraticForm (T : TeVeSMetric) (x : SpaceTime 3)
    (v : Fin 1 ⊕ Fin 3 → ℝ) :
    (∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        T.metric.gComp x μ ν * v μ * v ν) =
      Real.exp (2 * T.φ x) * v (Sum.inl 0) ^ 2 -
        Real.exp (-2 * T.φ x) * (∑ i : Fin 3, v (Sum.inr i) ^ 2) := by
  simp [TeVeSMetric.metric_gComp, TeVeSMetric.metricComp, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  ring

/-- Null vectors of the TeVeS physical metric in the aether rest frame satisfy
`e^{2φ} (v^t)² = e^{-2φ} |v|²`. -/
lemma TeVeSMetric.null_iff (T : TeVeSMetric) (x : SpaceTime 3)
    (v : Fin 1 ⊕ Fin 3 → ℝ) :
    IsNullVector T.metric x v ↔
      Real.exp (2 * T.φ x) * v (Sum.inl 0) ^ 2 =
        Real.exp (-2 * T.φ x) * (∑ i : Fin 3, v (Sum.inr i) ^ 2) := by
  rw [isNullVector_iff, TeVeSMetric.quadraticForm T x v]
  constructor <;> intro h <;> linarith

/-- The coordinate light speed squared `e^{4φ}` of the TeVeS physical metric in the aether rest
frame. -/
noncomputable def TeVeSMetric.coordinateLightSpeedSq (T : TeVeSMetric) (x : SpaceTime 3) : ℝ :=
  Real.exp (4 * T.φ x)

/-- Evaluation of the TeVeS coordinate light speed squared. -/
lemma TeVeSMetric.coordinateLightSpeedSq_eq (T : TeVeSMetric) (x : SpaceTime 3) :
    TeVeSMetric.coordinateLightSpeedSq T x = Real.exp (4 * T.φ x) := rfl

/-- The coordinate light speed squared is positive. -/
lemma TeVeSMetric.coordinateLightSpeedSq_pos (T : TeVeSMetric) (x : SpaceTime 3) :
    0 < TeVeSMetric.coordinateLightSpeedSq T x :=
  Real.exp_pos _

/-- For a null vector of the TeVeS physical metric, the spatial norm squared equals
`e^{4φ} (v^t)²`. -/
lemma TeVeSMetric.null_spatial_sq (T : TeVeSMetric) (x : SpaceTime 3)
    (v : Fin 1 ⊕ Fin 3 → ℝ) (hv : IsNullVector T.metric x v) :
    (∑ i : Fin 3, v (Sum.inr i) ^ 2) =
      TeVeSMetric.coordinateLightSpeedSq T x * v (Sum.inl 0) ^ 2 := by
  have h := (TeVeSMetric.null_iff T x v).mp hv
  rw [TeVeSMetric.coordinateLightSpeedSq_eq]
  have hratio : Real.exp (2 * T.φ x) / Real.exp (-2 * T.φ x) =
      Real.exp (4 * T.φ x) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hpos : Real.exp (-2 * T.φ x) ≠ 0 := (Real.exp_pos _).ne'
  calc
    (∑ i : Fin 3, v (Sum.inr i) ^ 2)
        = (Real.exp (-2 * T.φ x) * (∑ i : Fin 3, v (Sum.inr i) ^ 2)) /
            Real.exp (-2 * T.φ x) := by
          field_simp [hpos]
    _ = (Real.exp (2 * T.φ x) * v (Sum.inl 0) ^ 2) /
            Real.exp (-2 * T.φ x) := by
          rw [h]
    _ = (Real.exp (2 * T.φ x) / Real.exp (-2 * T.φ x)) *
            v (Sum.inl 0) ^ 2 := by
          ring
    _ = Real.exp (4 * T.φ x) * v (Sum.inl 0) ^ 2 := by
          rw [hratio]

/-- For a null vector with nonzero time component, the ratio `|v|² / (v^t)²` is the coordinate
light speed squared `e^{4φ}`. -/
lemma TeVeSMetric.null_coordinateLightSpeedSq (T : TeVeSMetric) (x : SpaceTime 3)
    (v : Fin 1 ⊕ Fin 3 → ℝ) (hv : IsNullVector T.metric x v)
    (h0 : v (Sum.inl 0) ≠ 0) :
    (∑ i : Fin 3, v (Sum.inr i) ^ 2) / v (Sum.inl 0) ^ 2 =
      TeVeSMetric.coordinateLightSpeedSq T x := by
  rw [TeVeSMetric.null_spatial_sq T x v hv]
  field_simp [pow_ne_zero 2 h0]

end TeVeS

end Modified

end GeneralRelativity
