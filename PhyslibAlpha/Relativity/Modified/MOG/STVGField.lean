/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.CoVector.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.MOG.STVGAction
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The flat STVG massive vector and scalar fields

The flat STVG fields, field strength, gauge invariance, Proca and scalar residuals,
stress-energy and constant solutions.

## i. Overview

An `STVGField` carries the massive covector potential `φ_μ` (`Lorentz.CoVector 3`) and scalar mass
field in flat coordinates.
Its antisymmetric field strength is gauge invariant, its Proca and scalar equations are recorded
as residuals, and its massive-vector stress-energy tensor is symmetric with trace `-μ² φ_μ φ^μ`.

## ii. Key results

- `STVGField`, `STVGField.fieldStrength`, `STVGField.gaugeTransform` : the field, its field
  strength and gauge transformations.
- `STVGField.procaFieldResidual`, `STVGField.scalarFieldResidual`, `STVGField.IsSolution` : the
  flat STVG field equations.
- `STVGField.vectorStressEnergy`, `STVGField.vectorStressEnergy_trace` : the massive-vector
  stress-energy tensor and its trace.
- `STVGField.scalarStressEnergy`, `STVGField.scalarStressEnergy_trace`,
  `STVGField.totalStressEnergy`, `STVGField.totalStressEnergy_trace` : the scalar stress-energy,
  the total vector-plus-scalar stress-energy, and their traces.
- `STVGField.procaFieldResidual_gauge`, `STVGField.procaFieldResidual_gauge_of_scalar_zero` :
  the gauge transformation law of the Proca residual and its gauge invariance in the massless
  (`μ = 0`) limit.

## iii. Table of contents

- A. The STVG field
- B. Scalar and total stress-energy
- C. Gauge behaviour of the Proca equation

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open SpaceTime Metrics.Spherical
open GeneralRelativity.Modified.Common
open scoped SpaceTime


/-!

## A. The STVG field

-/

/-- A scalar–tensor–vector gravity (STVG / MOG) field configuration in flat coordinates: a massive
covector potential `φ_μ` and the scalar mass field `μ`. -/
structure STVGField where
  /-- The massive covector potential `φ_μ` at each spacetime point. -/
  vector : SpaceTime 3 → Lorentz.CoVector 3
  /-- The scalar mass field `μ` of the STVG theory at each spacetime point. -/
  scalar : SpaceTime 3 → ℝ

/-- The vector field strength `B_{μν} = ∂_μ φ_ν - ∂_ν φ_μ` of an `STVGField`. -/
noncomputable def STVGField.fieldStrength (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ μ (fun y => F.vector y ν) x - ∂_ ν (fun y => F.vector y μ) x

/-- The field strength is antisymmetric in its two indices, `B_{μν} = -B_{νμ}`. -/
lemma STVGField.fieldStrength_antisymm (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.fieldStrength x μ ν = -F.fieldStrength x ν μ := by
  simp only [STVGField.fieldStrength]
  ring

/-- Diagonal field-strength components vanish, `B_{μμ} = 0`. -/
lemma STVGField.fieldStrength_diag (F : STVGField) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) : F.fieldStrength x μ μ = 0 := by
  simp [STVGField.fieldStrength]

/-- Gauge transformation `φ_μ ↦ φ_μ + ∂_μ χ` of the vector potential, keeping the scalar field
fixed. -/
noncomputable def STVGField.gaugeTransform (F : STVGField) (χ : SpaceTime 3 → ℝ) : STVGField where
  vector := fun x => ⟨fun μ => F.vector x μ + ∂_ μ χ x⟩
  scalar := F.scalar

/-- The field strength is gauge invariant: adding `∂_μ χ` to the vector potential does not change
`B_{μν}` for a twice continuously differentiable gauge function `χ`. -/
lemma STVGField.fieldStrength_gauge (F : STVGField) (χ : SpaceTime 3 → ℝ) {x : SpaceTime 3}
    (hφ : ∀ μ, DifferentiableAt ℝ (fun y => F.vector y μ) x)
    (hχ : ContDiffAt ℝ 2 χ x) (μ ν : Fin 1 ⊕ Fin 3) :
    (F.gaugeTransform χ).fieldStrength x μ ν = F.fieldStrength x μ ν := by
  have hdφν : DifferentiableAt ℝ (fun y => F.vector y ν) x := hφ ν
  have hdφμ : DifferentiableAt ℝ (fun y => F.vector y μ) x := hφ μ
  have hdχν : DifferentiableAt ℝ (fun y => ∂_ ν χ y) x :=
    SpaceTime.deriv_differentiableAt ν hχ
  have hdχμ : DifferentiableAt ℝ (fun y => ∂_ μ χ y) x :=
    SpaceTime.deriv_differentiableAt μ hχ
  simp only [STVGField.fieldStrength, STVGField.gaugeTransform]
  rw [SpaceTime.deriv_add_at μ hdφν hdχν, SpaceTime.deriv_add_at ν hdφμ hdχμ,
    SpaceTime.deriv_comm_at μ ν hχ]
  ring

/-- The flat divergence `∑ μ, η^{μμ} ∂_μ B_{μν}` of the STVG field strength. -/
noncomputable def STVGField.flatDivergence (F : STVGField) (x : SpaceTime 3)
    (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * ∂_ μ (fun y => F.fieldStrength y μ ν) x

/-- The lower-index Proca residual `∑ μ, η^{μμ} ∂_μ B_{μν} + μ(x)² φ_ν(x)` of an `STVGField`.
Multiplying by `η^{νν}` gives the standard `∂_μ B^{μν} + μ² φ^ν = 0`. -/
noncomputable def STVGField.procaFieldResidual (F : STVGField) (x : SpaceTime 3)
    (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  F.flatDivergence x ν + F.scalar x ^ 2 * F.vector x ν

/-- The Minkowski norm squared `φ_μ φ^μ = ∑ μ, η^{μμ} φ_μ²` of the vector potential. -/
noncomputable def STVGField.phiSquared (F : STVGField) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.vector x μ * F.vector x μ

/-- The squared field strength `B_{μν} B^{μν} = ∑ μ ν, η^{μμ} η^{νν} B_{μν}²`. -/
noncomputable def STVGField.fieldStrengthSquared (F : STVGField) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * minkowskiDiag ν *
      F.fieldStrength x μ ν * F.fieldStrength x μ ν

/-- The massive-vector stress-energy tensor in lower indices in the flat `+---` STVG frame:
`T_{μν} = B_{μρ} B_ν^ρ - ¼ η_{μν} B_{ρσ} B^{ρσ}
+ μ² (φ_μ φ_ν - ½ η_{μν} φ_ρ φ^ρ)`. -/
noncomputable def STVGField.vectorStressEnergy (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x μ ρ *
      F.fieldStrength x ν ρ)
    - (1 / 4) * (if μ = ν then minkowskiDiag μ else 0) * F.fieldStrengthSquared x
    + F.scalar x ^ 2 *
      (F.vector x μ * F.vector x ν
        - (1 / 2) * (if μ = ν then minkowskiDiag μ else 0) * F.phiSquared x)

/-- The massive-vector stress-energy tensor is symmetric, `T_{μν} = T_{νμ}`. -/
lemma STVGField.vectorStressEnergy_symm (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.vectorStressEnergy x μ ν = F.vectorStressEnergy x ν μ := by
  have hsum :
      (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x μ ρ *
        F.fieldStrength x ν ρ) =
      (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x ν ρ *
        F.fieldStrength x μ ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [STVGField.vectorStressEnergy, STVGField.vectorStressEnergy, hsum]
  by_cases h : μ = ν
  · subst ν
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

/-- The trace `η^{μν} T_{μν} = ∑ μ, η^{μμ} T_{μμ}` of the massive-vector stress-energy tensor is
`-μ² φ_μ φ^μ`, the trace of a massive Proca field on shell. -/
lemma STVGField.vectorStressEnergy_trace (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.vectorStressEnergy x μ μ) =
      -F.scalar x ^ 2 * F.phiSquared x := by
  simp only [STVGField.vectorStressEnergy, STVGField.fieldStrengthSquared, STVGField.phiSquared,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, minkowskiDiag,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

/-- The flat d'Alembertian `∂_0² - ∇² f = ∑ μ, η^{μμ} ∂_μ ∂_μ f` of a scalar field. -/
noncomputable def flatDalembertian (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * SpaceTime.deriv μ (SpaceTime.deriv μ f) x

/-- The squared gradient `(∂μ)² = ∑ μ, η^{μμ} (∂_ μ μ)²` of a scalar field in the flat STVG
frame. -/
noncomputable def minkowskiScalarGradientSquared (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * (SpaceTime.deriv μ f x) ^ 2

/-- The squared gradient of the scalar field of an `STVGField`. -/
noncomputable def STVGField.scalarGradientSquared (F : STVGField) (x : SpaceTime 3) : ℝ :=
  minkowskiScalarGradientSquared F.scalar x

/-- The flat scalar field equation residual `□ μ - V'(μ)` of an `STVGField`. -/
noncomputable def STVGField.scalarFieldResidual (V' : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) : ℝ :=
  flatDalembertian F.scalar x - V' (F.scalar x)

/-- The field-level gravity-sector STVG action density including the scalar kinetic term:
`R / (16 π G) - B² / 4 + μ² φ² / 2 - (∂μ)² / 2 - V(μ)`. -/
noncomputable def STVGField.actionDensity (F : STVGField) (G : GravitationalConstant)
    (R : ℝ) (V : ℝ → ℝ) (x : SpaceTime 3) : ℝ :=
  R / (16 * Real.pi * G.val) - F.fieldStrengthSquared x / 4
    + F.scalar x ^ 2 * F.phiSquared x / 2 - F.scalarGradientSquared x / 2
    - V (F.scalar x)

/-- The field-level action density agrees with the pointwise `stvgActionDensity` when the scalar
kinetic and potential terms are passed as its potential argument. -/
lemma STVGField.actionDensity_eq_stvgActionDensity (F : STVGField)
    (G : GravitationalConstant) (R : ℝ) (V : ℝ → ℝ) (x : SpaceTime 3) :
    F.actionDensity G R V x =
      stvgActionDensity G.val R (F.fieldStrengthSquared x) (F.phiSquared x) (F.scalar x)
        (F.scalarGradientSquared x / 2 + V (F.scalar x)) := by
  simp only [STVGField.actionDensity, stvgActionDensity]
  ring

/-- A field configuration solves the Proca equation at `x`. -/
def STVGField.IsProcaSolution (F : STVGField) (x : SpaceTime 3) : Prop :=
  ∀ ν, F.procaFieldResidual x ν = 0

/-- A field configuration solves the flat scalar field equation `□ μ = V'(μ)` at `x`. -/
def STVGField.IsScalarSolution (V' : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) : Prop :=
  F.scalarFieldResidual V' x = 0

/-- A field configuration solves the flat STVG vector and scalar equations at `x`. -/
structure STVGField.IsSolution (V' : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) : Prop where
  /-- The massive-vector Proca equation holds. -/
  proca : F.IsProcaSolution x
  /-- The scalar field equation holds. -/
  scalar : F.IsScalarSolution V' x

/-- The constant STVG configuration with vector `c` and zero scalar mass field. -/
noncomputable def constantField (c : Lorentz.CoVector 3) : STVGField where
  vector := fun _ => c
  scalar := fun _ => 0

/-- A constant vector field has zero field strength. -/
lemma constantField_fieldStrength (c : Lorentz.CoVector 3) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : (constantField c).fieldStrength x μ ν = 0 := by
  simp [STVGField.fieldStrength, constantField, SpaceTime.deriv_eq]

/-- A constant vector field has zero flat divergence. -/
lemma constantField_flatDivergence (c : Lorentz.CoVector 3) (x : SpaceTime 3)
    (ν : Fin 1 ⊕ Fin 3) : (constantField c).flatDivergence x ν = 0 := by
  simp only [STVGField.flatDivergence, constantField_fieldStrength]
  simp [SpaceTime.deriv_eq]

/-- A constant vector field with zero scalar mass solves the Proca equation identically. -/
lemma constantField_isProcaSolution (c : Lorentz.CoVector 3) (x : SpaceTime 3) :
    (constantField c).IsProcaSolution x := by
  intro ν
  rw [STVGField.procaFieldResidual, constantField_flatDivergence]
  simp [constantField]

/-!
## B. Scalar and total stress-energy

The scalar kinetic and potential terms of the STVG action carry a canonical stress-energy tensor
`T^φ_{μν} = ∂_μ μ ∂_ν μ - η_{μν}((∂μ)²/2 + V(μ))`. It is symmetric, with trace
`-(∂μ)² - 4 V(μ)`, and adding it to the massive-vector stress-energy gives the total stress-energy
of the flat STVG field.
-/

/-- The scalar-field stress-energy tensor in the flat `+---` STVG frame:
`T^φ_{μν} = ∂_μ μ ∂_ν μ - η_{μν} ((∂μ)² / 2 + V(μ))`. -/
noncomputable def STVGField.scalarStressEnergy (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  SpaceTime.deriv μ F.scalar x * SpaceTime.deriv ν F.scalar x
    - (if μ = ν then minkowskiDiag μ else 0) *
      (F.scalarGradientSquared x / 2 + V (F.scalar x))

/-- The scalar-field stress-energy tensor is symmetric, `T^φ_{μν} = T^φ_{νμ}`. -/
lemma STVGField.scalarStressEnergy_symm (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.scalarStressEnergy V x μ ν = F.scalarStressEnergy V x ν μ := by
  unfold STVGField.scalarStressEnergy
  have hif : (if μ = ν then minkowskiDiag μ else 0) =
      (if ν = μ then minkowskiDiag ν else 0) := by
    by_cases h : μ = ν
    · subst ν
      rfl
    · simp [h, Ne.symm h]
  rw [hif]
  ring

/-- The trace of the scalar-field stress-energy tensor is
`η^{μν} T^φ_{μν} = -(∂μ)² - 4 V(μ)`. -/
lemma STVGField.scalarStressEnergy_trace (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.scalarStressEnergy V x μ μ) =
      -F.scalarGradientSquared x - 4 * V (F.scalar x) := by
  simp only [STVGField.scalarStressEnergy, STVGField.scalarGradientSquared,
    minkowskiScalarGradientSquared, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    minkowskiDiag, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

/-- The total flat STVG stress-energy tensor: the massive-vector stress-energy plus the scalar
stress-energy with scalar potential `V`. -/
noncomputable def STVGField.totalStressEnergy (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  F.vectorStressEnergy x μ ν + F.scalarStressEnergy V x μ ν

/-- The total STVG stress-energy tensor is symmetric. -/
lemma STVGField.totalStressEnergy_symm (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.totalStressEnergy V x μ ν = F.totalStressEnergy V x ν μ := by
  unfold STVGField.totalStressEnergy
  rw [F.vectorStressEnergy_symm x μ ν, F.scalarStressEnergy_symm V x μ ν]

/-- The trace of the total STVG stress-energy tensor:
`-μ² φ_μ φ^μ - (∂μ)² - 4 V(μ)`. -/
lemma STVGField.totalStressEnergy_trace (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.totalStressEnergy V x μ μ) =
      -F.scalar x ^ 2 * F.phiSquared x - F.scalarGradientSquared x - 4 * V (F.scalar x) := by
  simp only [STVGField.totalStressEnergy, mul_add, Finset.sum_add_distrib]
  rw [F.vectorStressEnergy_trace x, F.scalarStressEnergy_trace V x]
  ring

/-!
## C. Gauge behaviour of the Proca equation

Under a gauge transformation `φ_μ ↦ φ_μ + ∂_μ χ` the field strength and its divergence are
unchanged, so the Proca residual shifts by the mass term `μ² ∂_ν χ`. It is therefore invariant at
zero mass, recovering the gauge invariance of the Maxwell equation.
-/

/-- Under a gauge transformation generated by a `C²` function `χ`, the Proca residual shifts by
the scalar mass squared times the derivative of the gauge function:
`(div B + μ² φ_ν) ↦ (div B + μ² φ_ν) + μ² ∂_ν χ`. -/
lemma STVGField.procaFieldResidual_gauge (F : STVGField) (χ : SpaceTime 3 → ℝ)
    (hφ : ∀ μ, Differentiable ℝ (fun y => F.vector y μ))
    (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) :
    (F.gaugeTransform χ).procaFieldResidual x ν =
      F.procaFieldResidual x ν + F.scalar x ^ 2 * ∂_ ν χ x := by
  have hstrength : ∀ ρ : Fin 1 ⊕ Fin 3,
      (fun y => (F.gaugeTransform χ).fieldStrength y ρ ν) =
        fun y => F.fieldStrength y ρ ν := by
    intro ρ
    funext y
    exact F.fieldStrength_gauge χ (fun μ => hφ μ y) hχ.contDiffAt ρ ν
  have hdiv : (F.gaugeTransform χ).flatDivergence x ν = F.flatDivergence x ν := by
    unfold STVGField.flatDivergence
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hstrength ρ]
  unfold STVGField.procaFieldResidual
  rw [hdiv]
  simp only [STVGField.gaugeTransform]
  ring

/-- In the massless (`μ = 0`) limit the Proca residual is gauge invariant at points where the
scalar mass field vanishes. -/
lemma STVGField.procaFieldResidual_gauge_of_scalar_zero (F : STVGField) (χ : SpaceTime 3 → ℝ)
    (hφ : ∀ μ, Differentiable ℝ (fun y => F.vector y μ))
    (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3)
    (hscalar : F.scalar x = 0) :
    (F.gaugeTransform χ).procaFieldResidual x ν = F.procaFieldResidual x ν := by
  rw [F.procaFieldResidual_gauge χ hφ hχ x ν, hscalar]
  ring

end MOG

end GeneralRelativity.Modified
