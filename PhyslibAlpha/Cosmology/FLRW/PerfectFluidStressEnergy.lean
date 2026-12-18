/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Cosmology.FLRW.Basic

/-!

# Comoving perfect-fluid stress-energy in an FLRW chart

Covariant stress-energy components of a comoving perfect fluid in an FLRW spacetime, stated in
terms of the `CosmicFluid` and `FLRWSpacetime` structures.

## i. Overview

A perfect fluid with energy density `ρ` and pressure `p` has covariant stress-energy components
`T_{ij} = (ρ c² + p) u_i u_j + p g_{ij}`, where `u` is its four-velocity and `g` the spacetime
metric. In the comoving FLRW chart the fluid is at rest, so `u = ∂_t`, `u_t = -1` and the spatial
components of `u_i` vanish. Thus `T_{tt} = ρ c²`, `T_{ii} = p g_{ii}` for spatial `i`, and the
off-diagonal components vanish. The fluid data `F : CosmicFluid` are evaluated at the cosmic time
corresponding to the chart point `x`, namely `time x / c`.

## ii. Key results

- `perfectFluidStressEnergy` : the covariant components `T_{ij}` of a comoving perfect fluid in an
  FLRW spacetime.
- `perfectFluidStressEnergy_tt`, `perfectFluidStressEnergy_spatial`,
  `perfectFluidStressEnergy_off` : the time-time, spatial-diagonal and off-diagonal components.

## iii. Table of contents

- A. Definition and components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2).
  [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity

open SpaceTime

namespace Cosmology

namespace FLRW

/-!

## A. Definition and components

The comoving four-velocity `u = ∂_t` has `u_t = -1` and no spatial components, so the stress-energy
components reduce to the energy density in the time-time slot and the pressure times the spatial
metric components.

-/

/-- Covariant components `T_{ij} = (ρ c² + p) u_i u_j + p g_{ij}` of a comoving perfect fluid in an
FLRW spacetime `S`. The fluid data `F` are evaluated at the cosmic time `time x / c`, where `x` is
the chart point and `c` is the speed of light. -/
noncomputable def perfectFluidStressEnergy (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  let τ : Time := ⟨FLRWSpacetime.time x / (c : ℝ)⟩
  (F.ρ τ * (c : ℝ) ^ 2 + F.p τ) * (if i = Sum.inl 0 ∧ j = Sum.inl 0 then 1 else 0) +
    F.p τ * FLRWSpacetime.gComp S x i j

/-- The time-time component is the fluid energy density: `T_{tt} = ρ c²`. -/
lemma perfectFluidStressEnergy_tt (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) :
    perfectFluidStressEnergy c S F x (Sum.inl 0) (Sum.inl 0)
      = F.ρ ⟨FLRWSpacetime.time x / (c : ℝ)⟩ * (c : ℝ) ^ 2 := by
  simp only [perfectFluidStressEnergy, and_self, ite_true, mul_one,
    FLRWSpacetime.gComp_tt]
  ring

/-- The diagonal spatial components are the pressure times the spatial metric:
`T_{ii} = p g_{ii}`. -/
lemma perfectFluidStressEnergy_spatial (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) (i : Fin 3) :
    perfectFluidStressEnergy c S F x (Sum.inr i) (Sum.inr i)
      = F.p ⟨FLRWSpacetime.time x / (c : ℝ)⟩ * FLRWSpacetime.gComp S x (Sum.inr i) (Sum.inr i) := by
  simp [perfectFluidStressEnergy, Sum.inr_ne_inl]

/-- Off-diagonal stress-energy components vanish in the comoving chart. -/
lemma perfectFluidStressEnergy_off (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) {i j : Fin 1 ⊕ Fin 3} (hij : i ≠ j) :
    perfectFluidStressEnergy c S F x i j = 0 := by
  have hcon : ¬ (i = Sum.inl 0 ∧ j = Sum.inl 0) := by
    rintro ⟨hi, hj⟩
    exact hij (hi.trans hj.symm)
  simp [perfectFluidStressEnergy, hij, hcon]

end FLRW

end Cosmology
