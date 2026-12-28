/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.CoVector.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.MOG.STVGAction
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The flat STVG massive vector and scalar fields

The flat STVG fields, field strength, gauge invariance, Proca and scalar residuals, and
constant solutions.

## i. Overview

An `STVGField` carries the massive covector potential `φ_μ` (`Lorentz.CoVector 3`) and scalar mass
field in flat coordinates. Its antisymmetric field strength is a covariant `(0, 2)` real Lorentz
tensor, its divergence and Proca residual are lower-index real Lorentz tensors, and its scalar
gradient is a lower-index real Lorentz tensor. The field strength is gauge invariant, and the
Proca and scalar equations are recorded as residuals.

## ii. Key results

- `STVGField`, `STVGField.vectorTensor`, `STVGField.fieldStrengthTensor`,
  `STVGField.gaugeTransform` : the field, its lower-index potential, its tensor field strength
  and gauge transformations.
- `STVGField.flatDivergenceTensor`, `STVGField.procaFieldResidualTensor` : the tensor-valued
  divergence and Proca residual.
- `STVGField.procaFieldResidual`, `STVGField.scalarFieldResidual`, `STVGField.IsSolution` : the
  flat STVG field equations.
- `STVGField.procaFieldResidual_gauge`, `STVGField.procaFieldResidual_gauge_of_scalar_zero` :
  the gauge transformation law of the Proca residual and its gauge invariance in the massless
  (`μ = 0`) limit.

## iii. Table of contents

- A. The STVG field
- B. Gauge behaviour of the Proca equation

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

open Dimension SpaceTime
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor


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

/-- The massive covector potential as a lower-index real Lorentz tensor `φ_μ`. -/
noncomputable def STVGField.vectorTensor (F : STVGField) (x : SpaceTime 3) : ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => F.vector x (b 0)

/-- Standard-basis components of `STVGField.vectorTensor` are the covector components. -/
@[simp]
lemma STVGField.vectorTensor_basis_repr_apply (F : STVGField) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr (F.vectorTensor x) b =
      F.vector x (b 0) := by
  rw [← Tensor.componentMap_eq_repr, STVGField.vectorTensor, Tensor.componentMap_ofComponents]

/-- The vector field strength `B_{μν} = ∂_μ φ_ν - ∂_ν φ_μ` of an `STVGField`. -/
noncomputable def STVGField.fieldStrength (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ μ (fun y => F.vector y ν) x - ∂_ ν (fun y => F.vector y μ) x

/-- The field strength as a covariant `(0, 2)` real Lorentz tensor `B_{μν}`. -/
noncomputable def STVGField.fieldStrengthTensor (F : STVGField) (x : SpaceTime 3) :
    ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (F.fieldStrength x)

/-- Standard-basis components of `STVGField.fieldStrengthTensor` are the field-strength
components. -/
@[simp]
lemma STVGField.fieldStrengthTensor_basis_repr_apply (F : STVGField) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (F.fieldStrengthTensor x) b =
      F.fieldStrength x (b 0) (b 1) := by
  simp [STVGField.fieldStrengthTensor]

/-- The field strength is antisymmetric in its two indices, `B_{μν} = -B_{νμ}`. -/
lemma STVGField.fieldStrength_antisymm (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.fieldStrength x μ ν = -F.fieldStrength x ν μ := by
  simp only [STVGField.fieldStrength]
  ring

/-- The tensor-valued field strength is antisymmetric in its two indices,
`B_{μν} = -B_{νμ}`. -/
lemma STVGField.fieldStrengthTensor_antisymm (F : STVGField) (x : SpaceTime 3) :
    {F.fieldStrengthTensor x | μ ν = -(F.fieldStrengthTensor x | ν μ)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    STVGField.fieldStrengthTensor_basis_repr_apply, realLorentzTensor.basisIdxCongr_apply]
  exact F.fieldStrength_antisymm x (b 0) (b 1)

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

/-- The flat divergence as a lower-index real Lorentz tensor. -/
noncomputable def STVGField.flatDivergenceTensor (F : STVGField) (x : SpaceTime 3) :
    ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => F.flatDivergence x (b 0)

/-- Standard-basis components of `STVGField.flatDivergenceTensor` are the divergence
components. -/
@[simp]
lemma STVGField.flatDivergenceTensor_basis_repr_apply (F : STVGField) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr
        (F.flatDivergenceTensor x) b =
      F.flatDivergence x (b 0) := by
  rw [← Tensor.componentMap_eq_repr, STVGField.flatDivergenceTensor,
    Tensor.componentMap_ofComponents]

/-- The lower-index Proca residual `∑ μ, η^{μμ} ∂_μ B_{μν} + μ(x)² φ_ν(x)` of an `STVGField`.
Multiplying by `η^{νν}` gives the standard `∂_μ B^{μν} + μ² φ^ν = 0`. -/
noncomputable def STVGField.procaFieldResidual (F : STVGField) (x : SpaceTime 3)
    (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  F.flatDivergence x ν + F.scalar x ^ 2 * F.vector x ν

/-- The lower-index Proca residual as a real Lorentz tensor. -/
noncomputable def STVGField.procaFieldResidualTensor (F : STVGField) (x : SpaceTime 3) :
    ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => F.procaFieldResidual x (b 0)

/-- Standard-basis components of `STVGField.procaFieldResidualTensor` are the Proca residual
components. -/
@[simp]
lemma STVGField.procaFieldResidualTensor_basis_repr_apply (F : STVGField) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr
        (F.procaFieldResidualTensor x) b =
      F.procaFieldResidual x (b 0) := by
  rw [← Tensor.componentMap_eq_repr, STVGField.procaFieldResidualTensor,
    Tensor.componentMap_ofComponents]

/-- The Minkowski norm squared `φ_μ φ^μ = ∑ μ, η^{μμ} φ_μ²` of the vector potential. -/
noncomputable def STVGField.phiSquared (F : STVGField) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.vector x μ * F.vector x μ

/-- The squared field strength `B_{μν} B^{μν} = ∑ μ ν, η^{μμ} η^{νν} B_{μν}²`. -/
noncomputable def STVGField.fieldStrengthSquared (F : STVGField) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * minkowskiDiag ν *
      F.fieldStrength x μ ν * F.fieldStrength x μ ν

/-- The flat d'Alembertian `∂_0² - ∇² f = ∑ μ, η^{μμ} ∂_μ ∂_μ f` of a scalar field. -/
noncomputable def flatDalembertian (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * SpaceTime.deriv μ (SpaceTime.deriv μ f) x

/-- The gradient `∂_μ f` of a scalar field as a lower-index real Lorentz tensor. -/
noncomputable def scalarGradientTensor (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => SpaceTime.deriv (b 0) f x

/-- Standard-basis components of `scalarGradientTensor` are the partial derivatives. -/
@[simp]
lemma scalarGradientTensor_basis_repr_apply (f : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr (scalarGradientTensor f x) b =
      SpaceTime.deriv (b 0) f x := by
  rw [← Tensor.componentMap_eq_repr, scalarGradientTensor, Tensor.componentMap_ofComponents]

/-- The squared gradient `(∂μ)² = ∑ μ, η^{μμ} (∂_ μ μ)²` of a scalar field in the flat STVG
frame. -/
noncomputable def minkowskiScalarGradientSquared (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * (SpaceTime.deriv μ f x) ^ 2

/-- The scalar field gradient of an `STVGField` as a lower-index real Lorentz tensor. -/
noncomputable def STVGField.scalarGradientTensor (F : STVGField) (x : SpaceTime 3) :
    ℝT[3, .down] :=
  _root_.GeneralRelativity.Modified.MOG.scalarGradientTensor F.scalar x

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
  R / (16 * Real.pi * (G : ℝ)) - F.fieldStrengthSquared x / 4
    + F.scalar x ^ 2 * F.phiSquared x / 2 - F.scalarGradientSquared x / 2
    - V (F.scalar x)

/-- The field-level action density agrees with the pointwise `stvgActionDensity` when the scalar
kinetic and potential terms are passed as its potential argument. -/
lemma STVGField.actionDensity_eq_stvgActionDensity (F : STVGField)
    (G : GravitationalConstant) (R : ℝ) (V : ℝ → ℝ) (x : SpaceTime 3) :
    F.actionDensity G R V x =
      stvgActionDensity G R (F.fieldStrengthSquared x) (F.phiSquared x)
        (⟨F.scalar x⟩ : WithDim L𝓭⁻¹ ℝ)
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
## B. Gauge behaviour of the Proca equation

Under a gauge transformation `φ_μ ↦ φ_μ + ∂_μ χ` the field strength and its divergence are
unchanged, so the Proca residual shifts by the mass term `μ² ∂_ν χ`. It is therefore invariant at
zero mass, recovering the gauge invariance of the Maxwell equation.
-/

/-- The flat divergence of the field strength is unchanged by a gauge transformation generated
by a `C²` function `χ`. -/
lemma STVGField.flatDivergence_gauge (F : STVGField) (χ : SpaceTime 3 → ℝ)
    (hφ : ∀ μ, Differentiable ℝ (fun y => F.vector y μ))
    (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) :
    (F.gaugeTransform χ).flatDivergence x ν = F.flatDivergence x ν := by
  have hstrength : ∀ ρ : Fin 1 ⊕ Fin 3,
      (fun y => (F.gaugeTransform χ).fieldStrength y ρ ν) =
        fun y => F.fieldStrength y ρ ν := by
    intro ρ
    funext y
    exact F.fieldStrength_gauge χ (fun μ => hφ μ y) hχ.contDiffAt ρ ν
  simp only [STVGField.flatDivergence]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hstrength ρ]

/-- Under a gauge transformation generated by a `C²` function `χ`, the Proca residual shifts by
the scalar mass squared times the derivative of the gauge function:
`(div B + μ² φ_ν) ↦ (div B + μ² φ_ν) + μ² ∂_ν χ`. -/
lemma STVGField.procaFieldResidual_gauge (F : STVGField) (χ : SpaceTime 3 → ℝ)
    (hφ : ∀ μ, Differentiable ℝ (fun y => F.vector y μ))
    (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) :
    (F.gaugeTransform χ).procaFieldResidual x ν =
      F.procaFieldResidual x ν + F.scalar x ^ 2 * ∂_ ν χ x := by
  simp only [STVGField.procaFieldResidual]
  rw [F.flatDivergence_gauge χ hφ hχ x ν]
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
