/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Basic
public import PhyslibAlpha.Relativity.Modified.Common.RestAether
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Einstein–Aether coupling parameters and unit-timelike constraint

Coupling constants and unit-timelike aether constraint of Einstein–Aether gravity.

## i. Overview

Einstein–Aether theory couples General Relativity to a dynamical unit-timelike vector field `u^a`
("the aether") that selects a preferred rest frame at every spacetime event
(`g_{ab} u^a u^b = 1` in the `+---` signature). This module defines the four dimensionless
Jacobson–Mattingly coupling constants `c₁, c₂, c₃, c₄` in `AetherCouplings`, their physical linear
combinations, the unit-timelike constraint, and its linearization around flat Minkowski spacetime.

## ii. Key results

- `AetherCouplings`, `AetherCouplings.c13`, `AetherCouplings.c14`, `AetherCouplings.c123`,
  `AetherCouplings.c1Sub3` : Jacobson–Mattingly coupling structure and physical linear combinations.
- `IsUnitTimelike`, `minkowskiRestAether_unitTimelike`, `minkowskiRestAether_apply`,
  `linUnitTimelike_time_zero` : unit-timelike constraint `g_{ab} u^a u^b = 1` for the shared
  `minkowskiRestAether`, its components, and the vanishing linearized time perturbation around the
  Minkowski rest frame.
- `minkowski_gComp_apply` : coordinate components `diag(1, -1, -1, -1)` of the flat Minkowski
  metric.

## iii. Table of contents

- A. Aether coupling parameters and unit-timelike vector constraint

## iv. References

* Ted Jacobson and David Mattingly, *Gravity with a Dynamical Preferred Frame*, *Physical Review D*
  (2001), Sec. II (https://arxiv.org/pdf/gr-qc/0007031#page=2). [ref: JacobsonMattingly2001]
* Ted Jacobson and David Mattingly, *Einstein-Aether Waves*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/gr-qc/0402005#page=2). [ref: JacobsonMattingly2004]
* Christopher Eling, Ted Jacobson, and David Mattingly, *Einstein-Aether Theory*, (2004), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0410001#page=3). [ref: ElingJacobsonMattingly2004]
* Jacob Oost, Shinji Mukohyama, and Anzhong Wang, *Constraints on Einstein-aether Theory after
  GW170817*, *Physical Review D* 97, 124023 (2018), Sec. II-IV
  (https://arxiv.org/pdf/1802.04303#page=1). [ref: OostMukohyamaWang2018]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace EinsteinAether

open CoordinateMetric
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor
open scoped realLorentzTensor

/-!
## A. Aether coupling parameters and unit-timelike vector constraint

The coupling constants `c₁, c₂, c₃, c₄` and unit-timelike vector constraint `g_{ab} u^a u^b = 1`
fix the preferred-frame kinematics around flat Minkowski spacetime.
-/

/-- The four dimensionless Jacobson–Mattingly coupling constants `(c₁, c₂, c₃, c₄)` of
Einstein–Aether gravity. -/
structure AetherCouplings where
  /-- Coefficient `c₁` of `g^{ab} g_{cd} ∇_a u^c ∇_b u^d`. -/
  c1 : ℝ
  /-- Coefficient `c₂` of `(∇_a u^a)²`. -/
  c2 : ℝ
  /-- Coefficient `c₃` of `∇_a u^b ∇_b u^a`. -/
  c3 : ℝ
  /-- Coefficient `c₄` of `-u^a u^b g_{cd} ∇_a u^c ∇_b u^d`. -/
  c4 : ℝ

/-- Symmetric gradient coupling combination `c₁₃ = c₁ + c₃`. -/
def AetherCouplings.c13 (C : AetherCouplings) : ℝ := C.c1 + C.c3

/-- Acceleration coupling combination `c₁₄ = c₁ + c₄`. -/
def AetherCouplings.c14 (C : AetherCouplings) : ℝ := C.c1 + C.c4

/-- Divergence coupling combination `c₁₂₃ = c₁ + c₂ + c₃`. -/
def AetherCouplings.c123 (C : AetherCouplings) : ℝ := C.c1 + C.c2 + C.c3

/-- Antisymmetric (vorticity/Maxwell) coupling combination `c₁ - c₃`. -/
def AetherCouplings.c1Sub3 (C : AetherCouplings) : ℝ := C.c1 - C.c3

/-- Unit-timelike aether constraint `g_{ab} u^a u^b = 1` in the upstream `+---` signature. -/
def IsUnitTimelike {d : ℕ} (M : CoordinateMetric d) (x : SpaceTime d)
    (u : Lorentz.Vector d) : Prop :=
  (∑ a : Fin 1 ⊕ Fin d, ∑ b : Fin 1 ⊕ Fin d, M.gComp x a b * u a * u b) = 1

/-- Components of the flat Minkowski coordinate metric: `diag(1, -1, -1, -1)`. -/
lemma minkowski_gComp_apply (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (minkowski 3).gComp x μ ν =
      if μ = ν then (if μ = Sum.inl 0 then 1 else -1) else 0 := by
  rw [CoordinateMetric.gComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
  rw [minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]
  by_cases h : μ = ν
  · subst ν
    rcases μ with i | i
    · fin_cases i; simp
    · simp
  · simp [h]

/-- Components of the shared rest-frame aether `u = (1, 0, 0, 0)`: the time component is `1`
and all spatial components are `0`. -/
lemma minkowskiRestAether_apply (μ : Fin 1 ⊕ Fin 3) :
    minkowskiRestAether μ = if μ = Sum.inl 0 then 1 else 0 := by
  simp [minkowskiRestAether, Lorentz.Velocity.zero, Lorentz.Vector.basis_apply, eq_comm]

/-- The Minkowski rest-frame aether `u = (1, 0, 0, 0)` is unit-timelike with respect to
`minkowski 3`. -/
lemma minkowskiRestAether_unitTimelike (x : SpaceTime 3) :
    IsUnitTimelike (minkowski 3) x minkowskiRestAether := by
  simp only [IsUnitTimelike]
  rw [Finset.sum_eq_single (Sum.inl 0)]
  · rw [Finset.sum_eq_single (Sum.inl 0)]
    · simp [minkowskiRestAether_apply, minkowski_gComp_apply]
    · intro b _ hb
      have hgb : (minkowski 3).gComp x (Sum.inl 0) b = 0 := by
        rw [minkowski_gComp_apply]
        simp [Ne.symm hb]
      simp [hgb]
    · intro h
      exact absurd (Finset.mem_univ (Sum.inl 0)) h
  · intro a _ ha
    have hua : minkowskiRestAether a = 0 := by
      simp [minkowskiRestAether_apply, ha]
    simp [hua]
  · intro h
    exact absurd (Finset.mem_univ (Sum.inl 0)) h

/-- First-order variation of the unit-timelike constraint `g_{ab} u^a u^b = 1` around flat
Minkowski spacetime (`g = η + h`, `u = minkowskiRestAether + δu`):
`h_{00} + 2 δu^0 = 0`, so in a gauge with `h_{00} = 0` the time perturbation vanishes
(`δu^0 = 0`). -/
lemma linUnitTimelike_time_zero (P : Metrics.Linearized.MetricPerturbation 3)
    (x : SpaceTime 3) (δu : Lorentz.Vector 3)
    (hlin : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      (P.hComp x a b * minkowskiRestAether a * minkowskiRestAether b
        + 2 * (minkowski 3).gComp x a b * minkowskiRestAether a * δu b)) = 0)
    (hh00 : P.hComp x (Sum.inl 0) (Sum.inl 0) = 0) : δu (Sum.inl 0) = 0 := by
  have hA : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      (P.hComp x a b * minkowskiRestAether a * minkowskiRestAether b
        + 2 * (minkowski 3).gComp x a b * minkowskiRestAether a * δu b))
      = ∑ b : Fin 1 ⊕ Fin 3,
          (P.hComp x (Sum.inl 0) b * minkowskiRestAether b
            + 2 * (minkowski 3).gComp x (Sum.inl 0) b * δu b) := by
    rw [Finset.sum_eq_single (Sum.inl 0)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [minkowskiRestAether_apply]
    · intro a _ ha
      have hua : minkowskiRestAether a = 0 := by
        simp [minkowskiRestAether_apply, ha]
      simp [hua]
    · intro h
      exact absurd (Finset.mem_univ (Sum.inl 0)) h
  rw [hA] at hlin
  have hsum : (∑ b : Fin 1 ⊕ Fin 3,
      (P.hComp x (Sum.inl 0) b * minkowskiRestAether b
        + 2 * (minkowski 3).gComp x (Sum.inl 0) b * δu b))
      = P.hComp x (Sum.inl 0) (Sum.inl 0) + 2 * δu (Sum.inl 0) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (Sum.inl 0)]
      · simp [minkowskiRestAether_apply]
      · intro b _ hb
        have hub : minkowskiRestAether b = 0 := by
          simp [minkowskiRestAether_apply, hb]
        simp [hub]
      · intro h
        exact absurd (Finset.mem_univ (Sum.inl 0)) h
    · rw [Finset.sum_eq_single (Sum.inl 0)]
      · rw [minkowski_gComp_apply]
        simp
      · intro b _ hb
        rw [minkowski_gComp_apply]
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_univ (Sum.inl 0)) h
  rw [hsum, hh00] at hlin
  linarith

end EinsteinAether

end Modified

end GeneralRelativity
