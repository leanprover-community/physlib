/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TraceReversed
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Lorenz gauge

## i. Overview

The divergence `∂^i h̄_{ij}` of a trace-reversed perturbation is a vector, and in the Lorenz
(harmonic, de Donder) gauge it vanishes. That condition is what makes the linearized Einstein
equations a wave equation: away from the source the trace-reversed perturbation then satisfies
`□h̄_{ij} = 0` rather than a coupled system. The gauge is reachable because a pure-gauge shift
`δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ` shifts the divergence by a flat d'Alembertian of `ξ`, which can be
solved for any prescribed divergence. The module defines the divergence of a trace-reversed
perturbation and the gauge condition itself; the flat wave operator to which the condition
simplifies the field equations is `minkowskiDalembertian`, in the spacetime derivative tree.

## ii. Key results

- `lorenzDivergence` : the divergence `∂^i h̄_{ij}` of the trace-reversed perturbation.
- `lorenzDivergence_def` : the divergence as a double contraction of the perturbation gradient with
  the flat inverse metric.
- `IsLorenzGauge` : the Lorenz gauge condition `∂^i h̄_{ij} = 0`, whose vanishing simplifies the
  field equations to a wave equation.

## iii. Table of contents

- A. Lorenz gauge

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-!

## A. Lorenz gauge

Contracting the derivatives of the trace-reversed perturbation with the flat inverse metric gives
the Lorenz gauge divergence `∂^j h̄_{ij}`, whose vanishing is the Lorenz (de Donder) gauge
condition. In this gauge the linearized Einstein equations reduce to a wave equation for `h̄`.

-/

/-- The Lorenz gauge divergence `∂^i h̄_{ij} = η^{ik} ∂_k h̄_{ij}` of a trace-reversed
perturbation, the flat-inverse-metric contraction of the gradient of `h̄`. -/
noncomputable def lorenzDivergence (P : MetricPerturbation d) (x : SpaceTime d)
    (j : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin d, ∑ k : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x i k *
      ∂_ k (fun z => (P.traceReversed).hComp z i j) x

/-- The divergence is a double contraction of the gradient of the trace-reversed perturbation with
the flat inverse metric, `∂^i h̄_{ij} = η^{ik} ∂_k h̄_{ij}`. -/
lemma lorenzDivergence_def (P : MetricPerturbation d) (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) :
    lorenzDivergence P x j =
      ∑ i : Fin 1 ⊕ Fin d, ∑ k : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i k *
          ∂_ k (fun z => (P.traceReversed).hComp z i j) x := rfl

/-- The Lorenz gauge condition `∂^j h̄_{ij} = 0`. -/
def IsLorenzGauge (P : MetricPerturbation d) (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) : Prop :=
  lorenzDivergence P x j = 0

end Metrics.Linearized

end GeneralRelativity