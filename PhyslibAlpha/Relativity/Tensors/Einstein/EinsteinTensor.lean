/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Tensors.Ricci.RicciScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The Einstein tensor and the vacuum equations

`G_{ij} = Ric_{ij} - (1/2) R g_{ij}`, with trace identity and four-dimensional vacuum
equivalences.

## i. Overview

This module defines the Einstein tensor `einstein`, proves its symmetry and trace identity
`g^{ij} G_{ij} = (1 - n / 2) R`, and proves the four-dimensional equivalences between the
vacuum Einstein equations `G = 0` and Ricci flatness `Ric = 0`, as well as between the
cosmological Einstein-space equation `G + Λ g = 0` and `Ric = Λ g`.

## ii. Key results

- `einstein` : the Einstein tensor `G_{ij} = Ric_{ij} - (1/2) R g_{ij}`.
- `einstein_symm`, `einstein_flat` : symmetry and vanishing for flat curvature.
- `metricTrace_einstein` : `g^{ij} G_{ij} = (1 - n/2) R`; in 4D the trace of `G` is `-R`.
- `vacuum_iff_ricci_flat` : in 4D, `G = 0 ↔ Ric = 0`.
- `einsteinSpace_iff` : in 4D, `G + Λ g = 0 ↔ Ric = Λ g`.

## iii. Table of contents

- A. The Einstein tensor and its trace identity
- B. Four-dimensional vacuum and Einstein-space equations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2) & Ch. 4 (Sec. 4.2).
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 15 & Ch. 17.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 & Ch. 4
  (https://arxiv.org/pdf/gr-qc/9712019#page=78). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors GeneralRelativity.Tensors.Ricci GeneralRelativity.Tensors.Riemann
    GeneralRelativity.Metrics

namespace GeneralRelativity.Tensors.Einstein

variable {n : ℕ}

/-!

## A. The Einstein tensor and its trace identity

Subtracting half the scalar curvature trace guarantees divergence-free dynamics and yields the
dimension-dependent trace identity `(1 - n/2) R`.

-/

/-- The Einstein tensor `G_{ij} = Ric_{ij} - (1/2) R g_{ij}`. -/
noncomputable def einstein (M : MetricTensor n) (R : RiemannTensor n) : Tensor2 n :=
  fun i j => ricci M R i j - (1 / 2) * ricciScalarOfRiemannTensor M R * M.g i j

/-- The Einstein tensor is symmetric. -/
lemma einstein_symm (M : MetricTensor n) (R : RiemannTensor n) : IsSymm (einstein M R) := by
  ext i j
  simp only [Matrix.transpose_apply, einstein]
  rw [(ricci_symm M R).apply i j, M.symm.apply i j]

/-- The Einstein tensor of the flat Riemann curvature tensor vanishes identically. -/
@[simp]
lemma einstein_flat (M : MetricTensor n) : einstein M (RiemannTensor.flat n) = 0 := by
  ext i j
  simp [einstein]

/-- Metric trace of the Einstein tensor: `g^{ij} G_{ij} = (1 - n/2) R`. -/
lemma metricTrace_einstein (M : MetricTensor n) (R : RiemannTensor n) :
    metricTrace M (einstein M R) = (1 - (n : ℝ) / 2) * ricciScalarOfRiemannTensor M R := by
  have hsub := metricTrace_sub_fun M (ricci M R) (fun i j => ((1 / 2) * ricciScalarOfRiemannTensor
      M R) * M.g i j)
  have hmul := metricTrace_mul_g M ((1 / 2) * ricciScalarOfRiemannTensor M R)
  have heq : einstein M R =
      fun i j => ricci M R i j - ((1 / 2) * ricciScalarOfRiemannTensor M R) * M.g i j := rfl
  rw [heq, hsub, hmul, ← ricciScalarOfRiemannTensor_eq_metricTrace]
  ring

/-!

## B. Four-dimensional vacuum and Einstein-space equations

In four spacetime dimensions, vanishing Einstein tensor forces scalar and Ricci flatness, while
`G + Λ g = 0` is equivalent to `Ric = Λ g`.

-/

/-- In four dimensions, `G = 0` forces the scalar curvature to vanish. -/
lemma ricciScalarOfRiemannTensor_eq_zero_of_einstein_eq_zero (M : MetricTensor 4) (R :
    RiemannTensor 4)
    (h : einstein M R = 0) : ricciScalarOfRiemannTensor M R = 0 := by
  have htr : metricTrace M (einstein M R) = 0 := by
    rw [h, metricTrace_zero]
  rw [metricTrace_einstein] at htr
  norm_num at htr
  linarith

/-- In four dimensions the vacuum Einstein equation `G = 0` is equivalent to Ricci flatness. -/
lemma vacuum_iff_ricci_flat (M : MetricTensor 4) (R : RiemannTensor 4) :
    einstein M R = 0 ↔ ricci M R = 0 := by
  constructor
  · intro h
    have hS := ricciScalarOfRiemannTensor_eq_zero_of_einstein_eq_zero M R h
    ext i j
    have hij : ricci M R i j - (1 / 2) * ricciScalarOfRiemannTensor M R * M.g i j = 0 := by
      have hc := congrFun (congrFun h i) j
      simpa [einstein] using hc
    rw [hS] at hij
    simpa using hij
  · intro h
    ext i j
    have hS : ricciScalarOfRiemannTensor M R = 0 := by simp [ricciScalarOfRiemannTensor, h]
    simp [einstein, h, hS]

/-- In four dimensions, the Einstein equation with cosmological constant `G + Λ g = 0` is
equivalent to the Einstein-space condition `Ric = Λ g` (with `R = 4 Λ`). -/
lemma einsteinSpace_iff (M : MetricTensor 4) (R : RiemannTensor 4) (Λ : ℝ) :
    (∀ i j, einstein M R i j + Λ * M.g i j = 0) ↔
      (∀ i j, ricci M R i j = Λ * M.g i j) := by
  constructor
  · intro h
    have htr : metricTrace M (fun i j => einstein M R i j + Λ * M.g i j) = 0 := by
      simp [metricTrace, h]
    rw [metricTrace_add_fun (A := einstein M R) (B := fun i j => Λ * M.g i j),
      metricTrace_einstein, metricTrace_mul_g] at htr
    have hS : ricciScalarOfRiemannTensor M R = 4 * Λ := by linarith
    intro i j
    have hij := h i j
    simp only [einstein, hS] at hij
    linarith
  · intro h i j
    have hS : ricciScalarOfRiemannTensor M R = 4 * Λ := by
      have htr : ricciScalarOfRiemannTensor M R = metricTrace M (fun a b => Λ * M.g a b) := by
        simp only [ricciScalarOfRiemannTensor, metricTrace, h]
      rw [htr, metricTrace_mul_g]
      ring
    simp only [einstein, h i j, hS]
    ring

end GeneralRelativity.Tensors.Einstein
