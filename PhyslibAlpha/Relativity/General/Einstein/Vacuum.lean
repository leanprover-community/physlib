/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Einstein.Trace

/-!

# Vacuum and Einstein-space equations

The four-dimensional consequences of the trace of the Einstein tensor.

## i. Overview

In four dimensions the trace of the Einstein tensor is minus the Ricci scalar
(`sum_ginvComp_mul_einsteinComp_three`), so a vanishing Einstein tensor forces the scalar curvature
to vanish and therefore forces Ricci flatness. Running the implication backwards, a Ricci-flat
metric has vanishing Einstein tensor, because the Ricci scalar is then zero as well. The same trace
identity with a cosmological term shows that `G_{σν} + Λ g_{σν} = 0` is equivalent to the
Einstein-space condition `Ric_{σν} = Λ g_{σν}`, with the scalar curvature then fixed at `R = 4 Λ`.

## ii. Key results

- `CoordinateMetric.ricciScalar_eq_zero_of_einsteinComp_eq_zero` : in four dimensions `G = 0`
  forces `R = 0`.
- `CoordinateMetric.einsteinComp_eq_zero_iff_ricciComp_eq_zero` : in four dimensions the vacuum
  Einstein equation is equivalent to Ricci flatness.
- `CoordinateMetric.einsteinComp_add_lambda_gComp_eq_zero_iff` : in four dimensions
  `G + Λ g = 0` is equivalent to `Ric = Λ g`.

## iii. Table of contents

- A. The trace with a cosmological term
- B. Four-dimensional vacuum and Einstein space

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4, The Field Equations
  (https://arxiv.org/pdf/gr-qc/9712019#page=110). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. The trace with a cosmological term

Adding `Λ g_{σν}` to the Einstein components adds `Λ (1 + d)` to the trace, because the trace of
the metric components is the spacetime dimension.

-/

/-- The inverse-metric contraction of `G_{σν} + Λ g_{σν}`:
`∑ σ ν, g^{σν} (G_{σν} + Λ g_{σν}) = (1 - (1 + d)/2) R + Λ (1 + d)`. -/
lemma sum_ginvComp_mul_einsteinComp_add {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (Λ : ℝ) :
    (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * (C.einsteinComp x σ ν + Λ * C.gComp x σ ν)) =
      (1 - ((d : ℝ) + 1) / 2) * C.ricciScalar x + Λ * ((d : ℝ) + 1) := by
  have hsplit : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * (C.einsteinComp x σ ν + Λ * C.gComp x σ ν)) =
      (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.einsteinComp x σ ν)
        + ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * (Λ * C.gComp x σ ν) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hconst : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * (Λ * C.gComp x σ ν)) =
      Λ * (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.gComp x σ ν) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [hsplit, hconst, C.sum_ginvComp_mul_einsteinComp hdom, C.sum_ginvComp_mul_gComp hdom]

/-!

## B. Four-dimensional vacuum and Einstein space

With `d = 3` the trace of the Einstein tensor is `-R` and the trace of the metric is `4`, which
turns the trace identity into the vacuum and Einstein-space equivalences.

-/

/-- In four dimensions, `G = 0` forces the scalar curvature to vanish. -/
lemma ricciScalar_eq_zero_of_einsteinComp_eq_zero (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hdom : C.domain ∈ nhds x) (h : ∀ σ ν, C.einsteinComp x σ ν = 0) :
    C.ricciScalar x = 0 := by
  have htr := C.sum_ginvComp_mul_einsteinComp_three hdom
  have hzero : (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
      C.ginvComp x σ ν * C.einsteinComp x σ ν) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ν _ => ?_
    simp [h σ ν]
  rw [hzero] at htr
  linarith

/-- In four dimensions the vacuum Einstein equation `G = 0` is equivalent to Ricci flatness. -/
lemma einsteinComp_eq_zero_iff_ricciComp_eq_zero (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hdom : C.domain ∈ nhds x) :
    (∀ σ ν, C.einsteinComp x σ ν = 0) ↔ (∀ σ ν, C.ricciComp x σ ν = 0) := by
  constructor
  · intro h σ ν
    have hR := C.ricciScalar_eq_zero_of_einsteinComp_eq_zero hdom h
    have hG := h σ ν
    simp only [einsteinComp_def, hR] at hG
    simpa using hG
  · intro h σ ν
    have hR : C.ricciScalar x = 0 := by
      simp [ricciScalar_def, h]
    simp [einsteinComp_def, h σ ν, hR]

/-- In four dimensions, the Einstein equation with cosmological constant `G + Λ g = 0` is
equivalent to the Einstein-space condition `Ric = Λ g` (with scalar curvature `R = 4 Λ`). -/
lemma einsteinComp_add_lambda_gComp_eq_zero_iff (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hdom : C.domain ∈ nhds x) (Λ : ℝ) :
    (∀ σ ν, C.einsteinComp x σ ν + Λ * C.gComp x σ ν = 0) ↔
      (∀ σ ν, C.ricciComp x σ ν = Λ * C.gComp x σ ν) := by
  constructor
  · intro h
    have htr := C.sum_ginvComp_mul_einsteinComp_add (d := 3) hdom Λ
    have hzero : (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        C.ginvComp x σ ν * (C.einsteinComp x σ ν + Λ * C.gComp x σ ν)) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ν _ => ?_
      simp [h σ ν]
    rw [hzero] at htr
    have hR : C.ricciScalar x = 4 * Λ := by
      norm_num at htr
      linarith
    intro σ ν
    have hG := h σ ν
    simp only [einsteinComp_def, hR] at hG
    linarith
  · intro h
    have hR : C.ricciScalar x = 4 * Λ := by
      have hsum : (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
            C.ginvComp x σ ν * C.ricciComp x σ ν) =
          Λ * (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
            C.ginvComp x σ ν * C.gComp x σ ν) := by
        simp only [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [C.ricciScalar_def, hsum, C.sum_ginvComp_mul_gComp hdom]
      norm_num
      ring
    intro σ ν
    simp only [einsteinComp_def, hR, h σ ν]
    ring

end CoordinateMetric

end GeneralRelativity
