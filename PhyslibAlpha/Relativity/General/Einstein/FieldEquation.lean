/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein

/-!

# Einstein field equation with matter

The four-dimensional field equation with stress-energy and a cosmological constant.

## i. Overview

For a metric `g` and covariant stress-energy components `T_{μν}` in the same chart, the field
equation is `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}`. Here `G_{μν}` is the Einstein tensor,
`Λ` is the cosmological constant, `G` is Newton's constant and `c` is the speed of light.
The equation is imposed at a point in the metric's domain. A solution on a region satisfies
it at every point of that region.

In four dimensions the traces of the Einstein tensor and the metric are `-R` and `4`.
Thus only the trace of the matter source contributes to the scalar curvature at fixed `Λ`.
These contractions use the inverse metric and require no derivatives of the matter fields.

## ii. Key results

- `CoordinateMetric.EinsteinFieldEquationAt` imposes the field equation on all components.
- `CoordinateMetric.EinsteinFieldEquationAt.ricciScalar_eq` gives `R = 4 Λ - (8 π G / c⁴) T`,
  where `T` is the metric trace of the stress-energy tensor.

## iii. Table of contents

- A. Stress-energy and the field equation
- B. Scalar curvature

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity* (1997), chapter 4,
  [equation (4.52)](https://arxiv.org/pdf/gr-qc/9712019#page=119) and
  [equation (4.74)](https://arxiv.org/pdf/gr-qc/9712019#page=125). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.CoordinateMetric

/-! ## A. Stress-energy and the field equation -/

/-- The trace `g^{μν} T_{μν}` of the covariant stress-energy components in a metric chart. -/
noncomputable def stressEnergyTrace {d : ℕ} (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ) (x : SpaceTime d) : ℝ :=
  ∑ i, ∑ j, C.ginvComp x i j * T x i j

/-- The Einstein field equation with source `T` and cosmological constant `Λ` holds at a regular
chart point when every component satisfies `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}`. -/
def EinsteinFieldEquationAt (C : CoordinateMetric 3) (c : SpeedOfLight) (Λ G : ℝ)
    (T : SpaceTime 3 → (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ) (x : SpaceTime 3) : Prop :=
  x ∈ C.domain ∧ ∀ i j, C.einsteinComp x i j + Λ * C.gComp x i j =
    8 * Real.pi * G / (c : ℝ) ^ 4 * T x i j

/-! ## B. Scalar curvature -/

variable {C : CoordinateMetric 3} {c : SpeedOfLight} {Λ G : ℝ}
  {T : SpaceTime 3 → (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ} {x : SpaceTime 3}

/-- The trace of the four-dimensional field equation fixes the scalar curvature at the point. -/
lemma EinsteinFieldEquationAt.ricciScalar_eq (h : C.EinsteinFieldEquationAt c Λ G T x) :
    C.ricciScalar x = 4 * Λ - 8 * Real.pi * G / (c : ℝ) ^ 4 * C.stressEnergyTrace T x := by
  have hG (i j) : C.einsteinComp x i j =
      8 * Real.pi * G / (c : ℝ) ^ 4 * T x i j + -Λ * C.gComp x i j := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq (h.2 i j)
  have ht := C.einsteinComp_trace_three h.1
  simp_rw [hG] at ht
  rw [C.sum_ginvComp_mul_add_gComp h.1 (T x)] at ht
  rw [stressEnergyTrace]
  linear_combination ht

/-- A trace-free matter source leaves the scalar curvature equal to `4 Λ`. -/
lemma EinsteinFieldEquationAt.ricciScalar_eq_of_trace_eq_zero
    (h : C.EinsteinFieldEquationAt c Λ G T x) (hT : C.stressEnergyTrace T x = 0) :
    C.ricciScalar x = 4 * Λ := by
  rw [h.ricciScalar_eq, hT, mul_zero, sub_zero]

end GeneralRelativity.CoordinateMetric
