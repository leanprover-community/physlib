/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Basic

/-!

# Trace-reversed metric perturbations

Minkowski trace `h = η^{ab} h_{ab}` and trace reversal `h̄_{ij} = h_{ij} - (2/(d+1)) η_{ij} h`
for linearized gravity.

## i. Overview

Around Minkowski spacetime, a weak-field metric perturbation `h` has Minkowski trace
`perturbationTrace P x = η^{ab} h_{ab}(x)` and trace-reversed perturbation
`P.traceReversed` with components `h̄_{ij} = h_{ij} - (2/(d+1)) η_{ij} h`. Trace reversal is an
involution, flips the sign of the trace, preserves symmetry, and preserves `C²` regularity.

## ii. Key results

- `perturbationTrace` : Minkowski trace of a metric perturbation.
- `perturbationTrace_def` : the trace as a double contraction with the flat inverse metric.
- `perturbationTrace_sub_const_mul_gComp` : the cross contraction `η^{ij}η_{ij} = d + 1`.
- `MetricPerturbation.traceReversed` : the trace-reversed perturbation.
- `MetricPerturbation.hComp_traceReversed` : component formula for trace reversal.
- `MetricPerturbation.traceReversed_trace` : trace reversal negates the trace.
- `MetricPerturbation.traceReversed_involutive` : trace reversal is an involution.
- `MetricPerturbation.traceReversed_symm` : trace reversal preserves symmetry.
- `MetricPerturbation.IsC2At.traceReversed` : `C²` regularity preservation.

## iii. Table of contents

- A. Trace reversal on metric perturbations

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

## A. Trace reversal on metric perturbations

Trace-reversing a metric perturbation diagonalizes the principal part of the linearized Einstein
equations into the flat d'Alembertian.

-/

/-- Minkowski trace `h = η^{ab} h_{ab}` of a metric perturbation. -/
noncomputable def perturbationTrace (P : MetricPerturbation d) (x : SpaceTime d) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x i j * P.hComp x i j

/-- The Minkowski trace at a point is the double contraction of the components with the flat inverse
metric. -/
lemma perturbationTrace_def (P : MetricPerturbation d) (x : SpaceTime d) :
    perturbationTrace P x =
      ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j * P.hComp x i j := rfl

/-- The trace-reversed perturbation `h̄_{ij} = h_{ij} - (2/(d+1)) η_{ij} h`, where `h` is the
Minkowski trace of `h`. -/
noncomputable def MetricPerturbation.traceReversed (P : MetricPerturbation d) :
    MetricPerturbation d where
  h x := CoordinateMetric.covTensorOfComp (fun i j =>
    P.hComp x i j - (2 / ((d : ℝ) + 1)) *
      (CoordinateMetric.minkowski d).gComp x i j * perturbationTrace P x)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    rw [P.hComp_symm x μ ν, CoordinateMetric.gComp_symm (CoordinateMetric.minkowski d) x μ ν])

/-- The components of a trace-reversed metric perturbation. -/
lemma MetricPerturbation.hComp_traceReversed (P : MetricPerturbation d) (x : SpaceTime d)
    (i j : Fin 1 ⊕ Fin d) :
    (P.traceReversed).hComp x i j =
      P.hComp x i j - (2 / ((d : ℝ) + 1)) *
        (CoordinateMetric.minkowski d).gComp x i j * perturbationTrace P x := by
  simp [MetricPerturbation.traceReversed, MetricPerturbation.hComp,
    CoordinateMetric.covTensorOfComp_basis_repr]

/-- The contraction of a modified perturbation `h_{ij} - c η_{ij} h` with the flat inverse metric is
`(1 - c(d+1)) h`: the modification enters only through the cross contraction
`η^{ij}η_{ij} = d + 1`. -/
lemma perturbationTrace_sub_const_mul_gComp (P : MetricPerturbation d) (x : SpaceTime d) (c : ℝ) :
    (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j *
          (P.hComp x i j -
            c * (CoordinateMetric.minkowski d).gComp x i j * perturbationTrace P x)) =
      (1 - c * ((d : ℝ) + 1)) * perturbationTrace P x := by
  have hcross : ∀ H : ℝ, (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
      (CoordinateMetric.minkowski d).ginvComp x i j *
        (c * (CoordinateMetric.minkowski d).gComp x i j * H)) = c * H * ((d : ℝ) + 1) := by
    have hsum : (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j *
          (CoordinateMetric.minkowski d).gComp x i j) = (d : ℝ) + 1 :=
      CoordinateMetric.sum_ginvComp_mul_gComp (CoordinateMetric.minkowski d) (by trivial)
    intro H
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsplit : (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
      (CoordinateMetric.minkowski d).ginvComp x i j *
        (P.hComp x i j -
          c * (CoordinateMetric.minkowski d).gComp x i j * perturbationTrace P x)) =
      (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j * P.hComp x i j) -
      (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j *
          (c * (CoordinateMetric.minkowski d).gComp x i j * perturbationTrace P x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← perturbationTrace_def, hcross (perturbationTrace P x)]
  ring

/-- Trace of the trace-reversed perturbation is the negative of the original trace. -/
lemma MetricPerturbation.traceReversed_trace (P : MetricPerturbation d) (x : SpaceTime d) :
    perturbationTrace (P.traceReversed) x = -perturbationTrace P x := by
  rw [perturbationTrace_def]
  simp only [MetricPerturbation.hComp_traceReversed]
  rw [perturbationTrace_sub_const_mul_gComp]
  have hd : (2 / ((d : ℝ) + 1)) * ((d : ℝ) + 1) = 2 := by field_simp
  rw [hd]
  ring

/-- Trace reversal is an involution. -/
lemma MetricPerturbation.traceReversed_involutive (P : MetricPerturbation d) :
    (P.traceReversed).traceReversed = P := by
  refine MetricPerturbation.ext fun x => ?_
  apply (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr.injective
  ext b
  have hb : b = ![b 0, b 1] := by ext k; fin_cases k <;> rfl
  have hcomp : ∀ i j, ((P.traceReversed).traceReversed).hComp x i j = P.hComp x i j := by
    intro i j
    rw [MetricPerturbation.hComp_traceReversed, MetricPerturbation.traceReversed_trace]
    simp [MetricPerturbation.hComp_traceReversed]
  rw [hb]
  simpa [MetricPerturbation.hComp] using hcomp (b 0) (b 1)

/-- Symmetry is preserved by trace reversal. -/
lemma MetricPerturbation.traceReversed_symm (P : MetricPerturbation d) (x : SpaceTime d)
    (i j : Fin 1 ⊕ Fin d) :
    (P.traceReversed).hComp x i j = (P.traceReversed).hComp x j i := by
  rw [MetricPerturbation.hComp_traceReversed, MetricPerturbation.hComp_traceReversed,
    P.hComp_symm x i j, CoordinateMetric.gComp_symm (CoordinateMetric.minkowski d) x i j]

/-- A `C²` metric perturbation has a `C²` Minkowski trace. -/
lemma contDiffAt_perturbationTrace (P : MetricPerturbation d) {x : SpaceTime d}
    (hP : P.IsC2At x) :
    ContDiffAt ℝ 2 (fun y => perturbationTrace P y) x := by
  dsimp [perturbationTrace]
  refine ContDiffAt.sum (s := Finset.univ) (fun i _ => ?_)
  refine ContDiffAt.sum (s := Finset.univ) (fun j _ => ?_)
  have hconst : ContDiffAt ℝ 2 (fun y => (CoordinateMetric.minkowski d).ginvComp y i j) x := by
    have hc : (fun y => (CoordinateMetric.minkowski d).ginvComp y i j) =
        fun _ => (CoordinateMetric.minkowski d).ginvComp x i j := by
      funext y
      exact CoordinateMetric.minkowski_ginvComp_eq x y i j
    rw [hc]
    exact contDiffAt_const
  exact hconst.mul (hP i j)

/-- A `C²` metric perturbation has a `C²` trace-reversed perturbation. -/
lemma contDiffAt_traceReversed (P : MetricPerturbation d) (i j : Fin 1 ⊕ Fin d) {x : SpaceTime d}
    (hP : P.IsC2At x) :
    ContDiffAt ℝ 2 (fun y => (P.traceReversed).hComp y i j) x := by
  simp_rw [MetricPerturbation.hComp_traceReversed]
  have hcomp : ContDiffAt ℝ 2 (fun y => P.hComp y i j) x := hP i j
  have htrace : ContDiffAt ℝ 2 (fun y => perturbationTrace P y) x :=
    contDiffAt_perturbationTrace P hP
  have hg : ContDiffAt ℝ 2 (fun y => (CoordinateMetric.minkowski d).gComp y i j) x := by
    have hc : (fun y => (CoordinateMetric.minkowski d).gComp y i j) =
        fun _ => (CoordinateMetric.minkowski d).gComp x i j := by
      funext y
      rfl
    rw [hc]
    exact contDiffAt_const
  have hcg : ContDiffAt ℝ 2
      (fun y => (2 / ((d : ℝ) + 1)) * (CoordinateMetric.minkowski d).gComp y i j) x :=
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ => (2 / ((d : ℝ) + 1))) x).mul hg
  exact hcomp.sub (hcg.mul htrace)

/-- Trace reversal preserves pointwise `C²` regularity. -/
lemma MetricPerturbation.IsC2At.traceReversed {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) : (P.traceReversed).IsC2At x := by
  intro i j
  exact contDiffAt_traceReversed P i j hP

end Metrics.Linearized

end GeneralRelativity