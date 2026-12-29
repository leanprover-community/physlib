/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Einstein.TraceEquation

/-!

# Einstein field equation with matter

The four-dimensional field equation with stress-energy and a cosmological constant.

## i. Overview

For a metric `g` and covariant stress-energy components `T_{μν}` in the same chart, the field
equation is `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}`. Here `G_{μν}` is the Einstein tensor,
`Λ` is the cosmological constant, `G` is Newton's constant and `c` is the speed of light.
The equation is imposed at a point in the metric's domain. A solution on a region satisfies
it at every point of that region. Domain membership ensures the metric is invertible there.
The Lorentzian signature and differentiability of a spacetime metric are separate conditions.

The source is given by its components in this chart. At interior points of the metric domain,
the equation forces these components to be symmetric if the metric is twice continuously
differentiable and Newton's constant is nonzero.

In four dimensions the traces of the Einstein tensor and the metric are `-R` and `4`.
Thus only the trace of the matter source contributes to the scalar curvature at fixed `Λ`.
These contractions use the inverse metric and require no derivatives of the matter fields.
Substituting the scalar curvature back into the field equation expresses the Ricci tensor in
terms of the trace-reversed source `T_{μν} - (T/2) g_{μν}` and the cosmological constant.

## ii. Key results

- `CoordinateMetric.EinsteinFieldEquationAt` imposes the field equation on all components.
- `CoordinateMetric.EinsteinFieldEquationAt.apply_eq_swap` gives the symmetry of the source
  under the regularity and nonzero coupling assumptions above.
- `CoordinateMetric.EinsteinFieldEquationAt.ricciScalar_eq` gives `R = 4 Λ - (8 π G / c⁴) T`,
  where `T` is the metric trace of the stress-energy tensor.
- `CoordinateMetric.einsteinFieldEquationAt_iff_ricciComp_eq` gives the equivalent trace-reversed
  form of the field equation.
- `CoordinateMetric.ricciScalar_eq_of_ricciComp_eq` recovers the scalar curvature directly
  from the trace-reversed Ricci equation.
- `CoordinateMetric.einsteinFieldEquationAt_iff_ricciComp_eq_of_vacuum` recovers the
  Einstein-space condition `R_{μν} = Λ g_{μν}` when the source vanishes at the point.
- `CoordinateMetric.EinsteinFieldEquationAt.einsteinComponentEquation_scaleUnit` and
  `CoordinateMetric.EinsteinFieldEquationAt.einsteinTraceEquation_scaleUnit` show that changing
  units preserves each component equation and the scalar trace equation.

## iii. Table of contents

- A. The field equation and source symmetry
- B. Stress-energy trace and scalar curvature
- C. Trace reversal and vacuum
- D. Changing units

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity* (1997), chapter 4,
  [equation (4.52)](https://arxiv.org/pdf/gr-qc/9712019#page=119) and
  [equation (4.74)](https://arxiv.org/pdf/gr-qc/9712019#page=125). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.CoordinateMetric

open Dimension

/-! ## A. The field equation and source symmetry -/

/-- At a point of the metric domain, the Einstein field equation relates the Einstein tensor
`G_{μν}` to the stress-energy components `T_{μν}` by `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}`.
The cosmological constant `Λ` has dimension `L⁻²` and Newton's constant `G` has dimension
`L³ M⁻¹ T⁻²`. Their values, the speed of light `c` and the chart components must use the same
system of units. Section D treats changes of units for each component and for the trace. -/
def EinsteinFieldEquationAt (C : CoordinateMetric 3) (c : SpeedOfLight)
    (Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ) (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (T : SpaceTime 3 → (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ) (x : SpaceTime 3) : Prop :=
  x ∈ C.domain ∧ ∀ i j, C.einsteinComp x i j + Λ.val * C.gComp x i j =
    8 * Real.pi * G.val / (c : ℝ) ^ 4 * T x i j

variable {C : CoordinateMetric 3} {c : SpeedOfLight}
  {Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ} {G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ}
  {T : SpaceTime 3 → (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ} {x : SpaceTime 3}

/-- At an interior point of the metric domain, the Einstein field equation forces the
stress-energy components to be symmetric if the metric is twice continuously differentiable
there and Newton's constant `G` is nonzero. -/
lemma EinsteinFieldEquationAt.apply_eq_swap (h : C.EinsteinFieldEquationAt c Λ G T x)
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hG : G.val ≠ 0) (i j : Fin 1 ⊕ Fin 3) : T x i j = T x j i := by
  have hκ : 8 * Real.pi * G.val / (c : ℝ) ^ 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) hG) (pow_ne_zero _ c.val_ne_zero)
  apply mul_left_cancel₀ hκ
  rw [← h.2 i j, ← h.2 j i, C.einsteinComp_symm hdom hg i j, C.gComp_symm x i j]

/-! ## B. Stress-energy trace and scalar curvature -/

/-- The trace of the four-dimensional field equation fixes the scalar curvature at the point. -/
lemma EinsteinFieldEquationAt.ricciScalar_eq (h : C.EinsteinFieldEquationAt c Λ G T x) :
    C.ricciScalar x = 4 * Λ.val - 8 * Real.pi * G.val / (c : ℝ) ^ 4 * C.stressEnergyTrace T x := by
  have hG (i j) : C.einsteinComp x i j =
      8 * Real.pi * G.val / (c : ℝ) ^ 4 * T x i j + -Λ.val * C.gComp x i j := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq (h.2 i j)
  have ht := C.einsteinComp_trace_three h.1
  simp_rw [hG] at ht
  rw [C.sum_ginvComp_mul_add_gComp h.1 (T x)] at ht
  rw [← C.stressEnergyTrace_def] at ht
  linear_combination ht

/-- For a trace-free source, the Einstein field equation gives a scalar curvature equal to
four times the cosmological constant. -/
lemma EinsteinFieldEquationAt.ricciScalar_eq_of_stressEnergyTrace_eq_zero
    (h : C.EinsteinFieldEquationAt c Λ G T x) (hT : C.stressEnergyTrace T x = 0) :
    C.ricciScalar x = 4 * Λ.val := by
  rw [h.ricciScalar_eq, hT, mul_zero, sub_zero]

/-! ## C. Trace reversal and vacuum -/

/-- Contracting the trace-reversed Ricci equation in four dimensions gives the scalar
curvature in terms of the cosmological constant and the stress-energy trace. -/
lemma ricciScalar_eq_of_ricciComp_eq (hx : x ∈ C.domain)
    (h : ∀ i j, C.ricciComp x i j = 8 * Real.pi * G.val / (c : ℝ) ^ 4 *
      (T x i j - C.stressEnergyTrace T x / 2 * C.gComp x i j) + Λ.val * C.gComp x i j) :
    C.ricciScalar x = 4 * Λ.val - 8 * Real.pi * G.val / (c : ℝ) ^ 4 * C.stressEnergyTrace T x := by
  have hr (i j) : C.ricciComp x i j = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * T x i j +
      (Λ.val - 8 * Real.pi * G.val / (c : ℝ) ^ 4 * C.stressEnergyTrace T x / 2) *
        C.gComp x i j := by
    rw [h]
    ring
  have ht := C.ricciScalar_def x
  simp_rw [hr] at ht
  rw [C.sum_ginvComp_mul_add_gComp hx (T x), ← C.stressEnergyTrace_def] at ht
  linear_combination ht

/-- In four dimensions the Einstein field equation is equivalent to the Ricci equation with
trace-reversed stress-energy and a cosmological term. -/
lemma einsteinFieldEquationAt_iff_ricciComp_eq (hx : x ∈ C.domain) :
    C.EinsteinFieldEquationAt c Λ G T x ↔
      ∀ i j, C.ricciComp x i j = 8 * Real.pi * G.val / (c : ℝ) ^ 4 *
        (T x i j - C.stressEnergyTrace T x / 2 * C.gComp x i j) + Λ.val * C.gComp x i j := by
  constructor
  · intro h i j
    have he := h.2 i j
    rw [einsteinComp_def, h.ricciScalar_eq] at he
    linear_combination he
  · intro h
    refine ⟨hx, fun i j => ?_⟩
    rw [einsteinComp_def, ricciScalar_eq_of_ricciComp_eq hx h, h]
    ring

/-- At a vacuum point the field equation holds exactly when the Ricci tensor equals the
cosmological constant times the metric. -/
lemma einsteinFieldEquationAt_iff_ricciComp_eq_of_vacuum (hx : x ∈ C.domain)
    (hT : ∀ i j, T x i j = 0) :
    C.EinsteinFieldEquationAt c Λ G T x ↔ ∀ i j, C.ricciComp x i j = Λ.val * C.gComp x i j := by
  rw [einsteinFieldEquationAt_iff_ricciComp_eq hx]
  simp [stressEnergyTrace_def, hT]

/-!

## D. Changing units

For a fixed index pair, supply the dimension of the metric component in this chart.
The corresponding Einstein and stress-energy components have that dimension times inverse
area and pressure, respectively. The inverse metric removes the dependence on the index pair
in the trace. Both results keep the chart fixed and convert the measured values at the point.

-/

open UnitDependent

/-- Each component of a solution still satisfies the field equation after converting from
units `u` to units `v`, for any dimension `D` of the chosen metric component. -/
lemma EinsteinFieldEquationAt.einsteinComponentEquation_scaleUnit
    (h : C.EinsteinFieldEquationAt c Λ G T x) (D : Dimension LTMCTDimensionBase)
    (i j : Fin 1 ⊕ Fin 3) (u v : LTMCTUnitChoices) :
    EinsteinComponentEquation D (scaleUnit u v ⟨C.einsteinComp x i j⟩)
      (scaleUnit u v ⟨C.gComp x i j⟩) (scaleUnit u v Λ) (scaleUnit u v G)
      (scaleUnit u v c) (scaleUnit u v ⟨T x i j⟩) := by
  have hc : EinsteinComponentEquation D ⟨C.einsteinComp x i j⟩ ⟨C.gComp x i j⟩
      Λ G c ⟨T x i j⟩ := h.2 i j
  rw [← einsteinComponentEquation_isDimensionallyCorrect D v u] at hc
  exact hc

/-- A solution in units `u` still satisfies the trace equation after converting the scalars to
units `v`. -/
lemma EinsteinFieldEquationAt.einsteinTraceEquation_scaleUnit
    (h : C.EinsteinFieldEquationAt c Λ G T x) (u v : LTMCTUnitChoices) :
    EinsteinTraceEquation (scaleUnit u v ⟨C.ricciScalar x⟩) (scaleUnit u v Λ)
      (scaleUnit u v G) (scaleUnit u v c) (scaleUnit u v ⟨C.stressEnergyTrace T x⟩) := by
  have ht : EinsteinTraceEquation ⟨C.ricciScalar x⟩ Λ G c ⟨C.stressEnergyTrace T x⟩ :=
    h.ricciScalar_eq
  rw [← einsteinTraceEquation_isDimensionallyCorrect v u] at ht
  exact ht

end GeneralRelativity.CoordinateMetric
