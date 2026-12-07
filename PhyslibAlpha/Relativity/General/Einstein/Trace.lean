/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein

/-!

# Trace of the Einstein tensor

The contraction of the Einstein tensor against the inverse metric.

## i. Overview

Contracting `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` against the inverse metric and using
`g^{σν} g_{σν} = 1 + d` leaves `g^{σν} G_{σν} = (1 - (1 + d)/2) R`, so in `(1 + d)` dimensions the
trace of the Einstein tensor is a fixed multiple of the Ricci scalar and vanishes with it. This is
the identity behind the vacuum equivalence `G_{σν} = 0 ↔ R = 0` in four dimensions, where the factor
is `-1` and the trace is `-R`.

## ii. Key results

- `CoordinateMetric.sum_ginvComp_mul_einsteinComp` : `∑ σ ν, g^{σν} G_{σν} = (1 - (1 + d)/2) R`.
- `CoordinateMetric.sum_ginvComp_mul_einsteinComp_three` : in four dimensions the trace is `-R`.
- `CoordinateMetric.sum_ginvComp_mul_einsteinComp_add` : the trace of `G_{σν} + Λ g_{σν}`, which
  adds `Λ (1 + d)` to the trace above.

## iii. Table of contents

- A. The trace of the Einstein tensor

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

## A. The trace of the Einstein tensor

The trace uses `ricciScalar` for the Ricci term and the metric-inverse contraction identity
`g^{σν} g_{σν} = 1 + d` for the metric term.

-/

/-- The inverse-metric contraction of the Einstein components of a coordinate metric is
`(1 - (1 + d)/2)` times its Ricci scalar: `∑ σ ν, g^{σν} G_{σν} = (1 - (1 + d)/2) R`. -/
lemma sum_ginvComp_mul_einsteinComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) :
    (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.einsteinComp x σ ν) =
      (1 - ((d : ℝ) + 1) / 2) * C.ricciScalar x := by
  calc (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.einsteinComp x σ ν)
      = ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          (C.ginvComp x σ ν * C.ricciComp x σ ν
            - ((1 / 2) * C.ricciScalar x) * (C.ginvComp x σ ν * C.gComp x σ ν)) := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [einsteinComp_def]
        ring
    _ = (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * C.ricciComp x σ ν)
          - ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            ((1 / 2) * C.ricciScalar x) * (C.ginvComp x σ ν * C.gComp x σ ν) := by
        simp only [Finset.sum_sub_distrib]
    _ = C.ricciScalar x
          - ((1 / 2) * C.ricciScalar x) *
            ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
              C.ginvComp x σ ν * C.gComp x σ ν := by
        rw [← C.ricciScalar_def]
        simp only [Finset.mul_sum]
    _ = C.ricciScalar x - ((1 / 2) * C.ricciScalar x) * ((d : ℝ) + 1) := by
        rw [C.sum_ginvComp_mul_gComp (mem_of_mem_nhds hdom)]
    _ = (1 - ((d : ℝ) + 1) / 2) * C.ricciScalar x := by ring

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
  rw [hsplit, hconst, C.sum_ginvComp_mul_einsteinComp hdom,
    C.sum_ginvComp_mul_gComp (mem_of_mem_nhds hdom)]

/-- In four dimensions the inverse-metric contraction of the Einstein components is minus the
Ricci scalar: `∑ σ ν, g^{σν} G_{σν} = -R`. -/
lemma sum_ginvComp_mul_einsteinComp_three (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hdom : C.domain ∈ nhds x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        C.ginvComp x σ ν * C.einsteinComp x σ ν) = -C.ricciScalar x := by
  have h := C.sum_ginvComp_mul_einsteinComp (d := 3) hdom
  norm_num at h
  exact h

end CoordinateMetric

end GeneralRelativity
