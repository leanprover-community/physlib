/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Rajan, Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Einstein.OfRiemann

/-!

# Einstein tensor of a coordinate metric

Components of the Einstein tensor of a spacetime coordinate metric field.

## i. Overview

Subtracting half the Ricci scalar times the metric from the Ricci tensor, `G_{σν} = Ric_{σν} -
(1/2) R g_{σν}`, gives the Einstein tensor of a metric, whose vanishing is the vacuum Einstein
equation. In coordinates both terms are components of the same metric, so the whole tensor is read
off `ricciComp` and `ricciScalar` and needs no curvature data beyond the Christoffel symbols and
their derivatives. A metric that is constant in a neighbourhood of a point has vanishing Einstein
components there. This file sits in the `CoordinateMetric` hierarchy, alongside
`CoordinateMetric/Ricci.lean` and `CoordinateMetric/RicciScalar.lean`, and records the components as
an `EinsteinTensor`, the symmetric all-covariant form used across the library.

## ii. Key results

- `CoordinateMetric.einsteinComp` : Einstein components `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of a
  coordinate metric.
- `CoordinateMetric.einsteinComp_eq_einsteinOfRiemannComp` : the components as the trace reversal
  `Ric_{σν} - (1/2) R g_{σν}` of the packaged `RiemannTensor`.
- `CoordinateMetric.einsteinComp_symm` : symmetry `G_{σν} = G_{νσ}` of the Einstein components.
- `CoordinateMetric.einsteinTensor` : the Einstein tensor packaged as an `EinsteinTensor`, with
  `CoordinateMetric.einsteinTensor_comp` identifying its components with `einsteinComp`.
- `CoordinateMetric.einsteinTensor_def`, `CoordinateMetric.einsteinTensor_tensor` : the packaged
  tensor read through `einsteinTensorOfRiemann` and its underlying tensor.
- `CoordinateMetric.einsteinComp_const` : vanishing Einstein components for a locally constant
  metric.
- `CoordinateMetric.einsteinComp_null_contraction` : for a `g`-null vector `k`, the Einstein
  quadratic form agrees with the Ricci quadratic form, `G(k,k) = Ric(k,k)`.
- `CoordinateMetric.einsteinComp_trace`, `CoordinateMetric.einsteinComp_trace_three` : the trace of
  the Einstein tensor, `g^{σν}G_{σν} = (1 - (d + 1)/2) R`, which in four dimensions is `-R`.

## iii. Table of contents

- A. Einstein tensor of a metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4, The Field Equations
  (https://arxiv.org/pdf/gr-qc/9712019#page=110). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Einstein tensor of a metric

Every result below concerns this difference, so it needs no curvature data beyond `ricciComp` and
`ricciScalar` of the same coordinate metric.

-/

/-- Covariant components of the Einstein tensor of a metric on `SpaceTime d`:
`G_{σν} = Ric_{σν} - (1/2) R g_{σν}`, the trace reversal of the Ricci tensor. -/
noncomputable def einsteinComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  C.ricciComp x σ ν - (1 / 2) * C.ricciScalar x * C.gComp x σ ν

/-- The Einstein components as the trace-reversed Ricci components
`G_{σν} = Ric_{σν} - (1/2) R g_{σν}`. -/
lemma einsteinComp_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    C.einsteinComp x σ ν = C.ricciComp x σ ν - (1 / 2) * C.ricciScalar x * C.gComp x σ ν := rfl

/-- The Einstein components are the trace reversal `Ric_{σν} - (1/2) R g_{σν}` of the packaged
Riemann tensor, with the same inverse metric:
`G_{σν} = ricciOfRiemannComp g^{·} R - (1/2) R g_{σν}`. -/
lemma einsteinComp_eq_einsteinOfRiemannComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    C.einsteinComp x σ ν =
      einsteinOfRiemannComp (C.gComp x) (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) σ ν := by
  simp only [einsteinComp_def, einsteinOfRiemannComp_def,
    C.ricciComp_eq_ricciOfRiemannComp hdom hgC2,
    C.ricciScalar_eq_ricciScalarOfRiemann hdom hgC2]

/-- Symmetry of the Einstein components: `G_{σν} = G_{νσ}`. Symmetry of the Ricci components and
of the metric are the two inputs. -/
lemma einsteinComp_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    C.einsteinComp x σ ν = C.einsteinComp x ν σ := by
  simp only [einsteinComp_def, C.ricciComp_symm hdom hgC2, C.gComp_symm x σ ν]

/-- The Einstein tensor of a regular `C²` coordinate metric, packaged as an `EinsteinTensor` so
that the abstract Einstein API applies to it. -/
noncomputable def einsteinTensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) : EinsteinTensor d :=
  einsteinTensorOfRiemann (C.gComp x) (C.ginvComp x) (C.gComp_symm x)
    (C.ginvComp_symm (mem_of_mem_nhds hdom)) (C.toRiemannTensorOfC2 hdom hgC2)

/-- The packaged coordinate Einstein tensor is `einsteinTensorOfRiemann` applied to the metric, its
inverse and its packaged Riemann tensor. -/
lemma einsteinTensor_def {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.einsteinTensor hdom hgC2 =
      einsteinTensorOfRiemann (C.gComp x) (C.ginvComp x) (C.gComp_symm x)
        (C.ginvComp_symm (mem_of_mem_nhds hdom)) (C.toRiemannTensorOfC2 hdom hgC2) := rfl

/-- The underlying tensor of the packaged coordinate Einstein tensor is the trace reversal of the
inverse metric with the packaged Riemann tensor. -/
lemma einsteinTensor_tensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    (C.einsteinTensor hdom hgC2).tensor =
      einsteinTensorOfRiemannTensor (C.gComp x) (C.ginvComp x)
        (C.toRiemannTensorOfC2 hdom hgC2) := rfl

/-- The components of the packaged coordinate Einstein tensor are `einsteinComp`. -/
lemma einsteinTensor_comp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    (C.einsteinTensor hdom hgC2).comp σ ν = C.einsteinComp x σ ν := by
  rw [C.einsteinTensor_def, einsteinTensorOfRiemann_comp,
    ← C.einsteinComp_eq_einsteinOfRiemannComp hdom hgC2]

/-- If the metric is constant in a neighborhood of a spacetime point, its Einstein components
vanish there. -/
lemma einsteinComp_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (σ ν : Fin 1 ⊕ Fin d) :
    C.einsteinComp x σ ν = 0 := by
  simp [einsteinComp_def, C.ricciComp_const x hg, C.ricciScalar_const x hg]

/-- The trace of the Einstein tensor: contracting `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` with the
inverse metric and using the trace `∑ σ ν, g^{σν} g_{σν} = d + 1` of the metric leaves
`∑ σ ν, g^{σν} G_{σν} = (1 - (d + 1)/2) R`. -/
lemma einsteinComp_trace {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) :
    (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.einsteinComp x σ ν) =
      (1 - ((d : ℝ) + 1) / 2) * C.ricciScalar x := by
  have hstep : ∀ σ ν : Fin 1 ⊕ Fin d,
      C.ginvComp x σ ν * C.einsteinComp x σ ν =
        C.ginvComp x σ ν * C.ricciComp x σ ν -
          (1 / 2) * C.ricciScalar x * (C.ginvComp x σ ν * C.gComp x σ ν) := by
    intro σ ν
    rw [C.einsteinComp_def]
    ring
  calc (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.einsteinComp x σ ν)
      = ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          (C.ginvComp x σ ν * C.ricciComp x σ ν -
            (1 / 2) * C.ricciScalar x * (C.ginvComp x σ ν * C.gComp x σ ν)) := by
        refine Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ν _ => hstep σ ν
    _ = (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.ricciComp x σ ν) -
        (1 / 2) * C.ricciScalar x *
          (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * C.gComp x σ ν) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = C.ricciScalar x - (1 / 2) * C.ricciScalar x * ((d : ℝ) + 1) := by
        rw [C.ricciScalar_def, C.sum_ginvComp_mul_gComp hx]
    _ = (1 - ((d : ℝ) + 1) / 2) * C.ricciScalar x := by ring

/-- In four dimensions the trace of the Einstein tensor is minus the Ricci scalar. -/
lemma einsteinComp_trace_three (C : CoordinateMetric 3) {x : SpaceTime 3}
    (hx : x ∈ C.domain) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        C.ginvComp x σ ν * C.einsteinComp x σ ν) = -C.ricciScalar x := by
  rw [C.einsteinComp_trace hx]
  norm_num

/-- Null contraction of the Einstein tensor: for a `g`-null vector `k` (i.e.
`∑ σ ν, g_{σν} k^σ k^ν = 0`), the Einstein quadratic form agrees with the Ricci quadratic
form, `∑ σ ν, k^σ k^ν G_{σν} = ∑ σ ν, k^σ k^ν Ric_{σν}`. This is the coordinate form of
`G(k,k) = Ric(k,k)` used to pass from the weak energy condition to null convergence. -/
lemma einsteinComp_null_contraction {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (k : Fin 1 ⊕ Fin d → ℝ)
    (hnull : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.gComp x σ ν * k σ * k ν) = 0) :
    (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        k σ * k ν * C.einsteinComp x σ ν) =
      (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        k σ * k ν * C.ricciComp x σ ν) := by
  have hstep : ∀ σ ν : Fin 1 ⊕ Fin d,
      k σ * k ν * C.einsteinComp x σ ν =
        k σ * k ν * C.ricciComp x σ ν -
          (1 / 2) * C.ricciScalar x * (C.gComp x σ ν * k σ * k ν) := by
    intro σ ν
    rw [C.einsteinComp_def]
    ring
  calc (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        k σ * k ν * C.einsteinComp x σ ν)
      = ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          (k σ * k ν * C.ricciComp x σ ν -
            (1 / 2) * C.ricciScalar x * (C.gComp x σ ν * k σ * k ν)) := by
        refine Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ν _ => hstep σ ν
    _ = (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          k σ * k ν * C.ricciComp x σ ν) -
        (1 / 2) * C.ricciScalar x *
          (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.gComp x σ ν * k σ * k ν) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          k σ * k ν * C.ricciComp x σ ν) -
        (1 / 2) * C.ricciScalar x * 0 := by
        rw [hnull]
    _ = (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          k σ * k ν * C.ricciComp x σ ν) := by ring

end CoordinateMetric

end GeneralRelativity
