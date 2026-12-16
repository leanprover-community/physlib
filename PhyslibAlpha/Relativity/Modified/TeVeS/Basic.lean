/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Physlib.Relativity.MinkowskiMatrix
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.Common.RestAether
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Tensor–Vector–Scalar gravity (TeVeS)

Causal structure and inverse geometry of Bekenstein's disformal physical metric.

## i. Overview

TeVeS couples matter to a physical (Jordan) metric `g̃` built disformally from an Einstein
metric `g`, a scalar field `φ`, and a unit timelike vector field `U`. In the upstream `+---`
signature, with rest-frame aether `U` of Minkowski norm `1`, the disformal metric is

`g̃ = e^{-2φ} (g - U ⊗ U) + e^{2φ} U ⊗ U`.

In an orthonormal frame where `g = η = diag(1, -1, -1, -1)` and `U = ∂_t`, this reduces to
`diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. This module encodes that configuration on
`SpaceTime 3` as a `CoordinateMetric 3`, proves that `T.metric` remains symmetric and Lorentzian
(`g̃_{00} > 0`, `g̃_{ii} < 0`) for every scalar field `φ : SpaceTime 3 → ℝ`, preserves the
conformal spatial metric `e^{-2φ} δ`, and admits an explicit two-sided inverse. It also gives the
component form of the disformal law, the determinant and volume element `e^{-2φ}`, and the
rest-frame spatial projector acting on the scalar gradient. In the quasi-static weak-field limit
the scalar equation has the Bekenstein–Milgrom form, and the spherical point-mass scalar field
follows from the shared standard interpolating function. The final section adds the flat-frame
aether kinetic sector: the unit-timelike normalization, the aether field strength, a general
scalar free function, and the resulting full action density, which reduces to the earlier scalar
action density in the rest frame with the quadratic free function `F(k) = -k/2`.

## ii. Key results

- `TeVeSMetric`, `TeVeSMetric.metric`, `TeVeSMetric.metricInv` : TeVeS disformal metric data,
  physical metric as a `CoordinateMetric 3`, and inverse in the aether rest frame.
- `TeVeSMetric.symm`, `TeVeSMetric.lorentzian`, `TeVeSMetric.spatial` : symmetry, preserved
  Lorentzian signature, and spatial conformal rescaling.
- `tevesActionDensity`, `tevesScalarResidual`, `IsTeVeSSolution` : the TeVeS action density,
  its scalar equation residual, and a point at which it and the shared
  `modifiedEinsteinResidual` hold.
- `restAetherComp`, `metricComp_disformal` : the rest-frame aether components and the component
  form of `g̃ = e^{-2φ}(η - U ⊗ U) + e^{2φ} U ⊗ U`.
- `TeVeSMetric.det_gMatrix`, `TeVeSMetric.volumeDensity_eq_sqrt` : determinant `-e^{-4φ}` and
  volume density `e^{-2φ}` of the physical metric.
- `spatialProjectorComp`, `projectedGradSq`, `tevesActionDensity_restFrame` : the projected scalar
  kinetic term and the action density in the aether rest frame.
- `tevesScalarEquationResidual`, `tevesStandardScalarAcceleration_relation`,
  `tevesPointMassScalarField_flux` : the nonlinear weak-field scalar equation, its explicit
  standard-interpolant field strength, and the spherical point-mass flux.
- `aetherNorm`, `IsUnitTimelikeAether`, `aetherFieldStrength`,
  `aetherFieldStrengthSquared` : the aether normalization, unit-timelike constraint and field
  strength, with the rest-frame aether satisfying the constraint and having vanishing field
  strength.
- `tevesFreeActionDensity`, `tevesFullActionDensity`,
  `tevesFullActionDensity_quadratic_restAether` : the scalar free-function action and the full
  action including the aether kinetic term, reducing to `tevesActionDensity` in the rest frame.
- `aetherFieldStrength_antisymm`, `aetherFieldResidual`, `restAetherField_isAetherSolution` :
  antisymmetry and the flat-frame source-free aether field equation, solved by the rest-frame field.
- `aetherStressEnergy`, `aetherStressEnergy_trace` : the aether kinetic stress-energy tensor,
  its symmetry, and its vanishing trace.

## iii. Table of contents

- A. The TeVeS physical metric and its inverse
- B. Signature, spatial rescaling, and inverse
- C. The TeVeS action and field equations at a point
- D. Disformal components, determinant, and projected scalar gradient
- E. The nonlinear scalar equation and spherical point-mass field
- F. The aether kinetic sector and general scalar free function
- G. Aether field equation and stress-energy

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open GeneralRelativity.Modified.Common
open scoped SpaceTime

/-!
## A. The TeVeS physical metric and its inverse

In the aether rest frame, the disformal coupling reverses the scalar conformal exponent between the
timelike aether direction and the orthogonal spatial hypersurface.
-/

/-- Data determining the TeVeS disformal physical (Jordan) metric in an aether rest frame
for a scalar field `φ` on `SpaceTime 3`. -/
structure TeVeSMetric where
  /-- Scalar field `φ` on spacetime. -/
  φ : SpaceTime 3 → ℝ

/-- Covariant components of the TeVeS physical metric in the aether rest frame:
`g̃ = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def metricComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (2 * T.φ x) else -Real.exp (-2 * T.φ x)
  else 0

/-- Contravariant components of the inverse TeVeS physical metric:
`diag(e^{-2φ}, -e^{2φ}, -e^{2φ}, -e^{2φ})`. -/
noncomputable def metricInvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    if μ = Sum.inl 0 then Real.exp (-2 * T.φ x) else -Real.exp (2 * T.φ x)
  else 0

/-- The TeVeS physical (Jordan) metric in a frame where the unit timelike vector is `∂_t` and
the Einstein metric is `η`:
`g̃ = e^{-2φ}(g - U ⊗ U) + e^{2φ} U ⊗ U = diag(e^{2φ}, -e^{-2φ}, -e^{-2φ}, -e^{-2φ})`. -/
noncomputable def TeVeSMetric.metric (T : TeVeSMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun x => metricComp T x) (fun x => metricInvComp T x)
    Set.univ
    (fun x μ ν => by
      simp only [metricComp]
      by_cases h : μ = ν
      · subst ν; simp
      · simp [h, Ne.symm h])
    (fun x _ μ ν => by
      by_cases hμν : μ = ν
      · subst ν
        rw [Finset.sum_eq_single μ]
        · by_cases hμ : μ = Sum.inl 0
          · have e1 : metricComp T x μ μ = Real.exp (2 * T.φ x) := by
              simp [metricComp, hμ]
            have e2 : metricInvComp T x μ μ = Real.exp (-2 * T.φ x) := by
              simp [metricInvComp, hμ]
            rw [e1, e2, ← Real.exp_add]
            have hzero : 2 * T.φ x + -2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
          · have e1 : metricComp T x μ μ = -Real.exp (-2 * T.φ x) := by
              simp [metricComp, hμ]
            have e2 : metricInvComp T x μ μ = -Real.exp (2 * T.φ x) := by
              simp [metricInvComp, hμ]
            rw [e1, e2, neg_mul_neg, ← Real.exp_add]
            have hzero : -2 * T.φ x + 2 * T.φ x = 0 := by ring
            rw [hzero, Real.exp_zero]
            simp
        · intro ρ _ hρ
          simp [metricComp, Ne.symm hρ]
        · intro h
          exact absurd (Finset.mem_univ μ) h
      · have hzero : ∀ ρ : Fin 1 ⊕ Fin 3,
            metricComp T x μ ρ * metricInvComp T x ρ ν = 0 := by
          intro ρ
          by_cases hμρ : μ = ρ
          · subst ρ
            simp [metricComp, metricInvComp, hμν]
          · simp [metricComp, metricInvComp, hμρ]
        rw [Finset.sum_congr rfl (fun ρ _ => hzero ρ), Finset.sum_const_zero]
        simp [hμν])

/-- The inverse TeVeS physical metric `g̃⁻¹` as a tensor field on `SpaceTime 3`. -/
noncomputable def TeVeSMetric.metricInv (T : TeVeSMetric) (x : SpaceTime 3) :
    ℝT[3, .up, .up] :=
  T.metric.ginv x

/-- Covariant components of the TeVeS physical metric are `metricComp`. -/
@[simp] lemma TeVeSMetric.metric_gComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = metricComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Contravariant components of the TeVeS inverse metric are `metricInvComp`. -/
@[simp] lemma TeVeSMetric.metric_ginvComp (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.ginvComp x μ ν = metricInvComp T x μ ν := by
  simp [TeVeSMetric.metric]

/-- Symmetry of the TeVeS physical metric components. -/
lemma TeVeSMetric.symm (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    T.metric.gComp x μ ν = T.metric.gComp x ν μ :=
  T.metric.gComp_symm x μ ν

/-!
## B. Signature, spatial rescaling, and inverse

Positivity of the real exponential guarantees preserved Lorentzian signature and exact invertibility
for every scalar field `T.φ`.
-/

/-- The TeVeS physical metric remains Lorentzian for every scalar field `T.φ`: one positive
temporal entry and three negative spatial entries. -/
lemma TeVeSMetric.lorentzian (T : TeVeSMetric) (x : SpaceTime 3) :
    0 < T.metric.gComp x (Sum.inl 0) (Sum.inl 0) ∧
      ∀ i : Fin 3, T.metric.gComp x (Sum.inr i) (Sum.inr i) < 0 := by
  have h1 : 0 < Real.exp (2 * T.φ x) := Real.exp_pos _
  have h2 : 0 < Real.exp (-(2 * T.φ x)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · simp [metricComp, h1]
  · intro i
    simp [metricComp, h2]

/-- The spatial block of the TeVeS physical metric is the conformal rescaling `-e^{-2φ} δ`. -/
lemma TeVeSMetric.spatial (T : TeVeSMetric) (x : SpaceTime 3) (i : Fin 3) :
    T.metric.gComp x (Sum.inr i) (Sum.inr i) = -Real.exp (-2 * T.φ x) := by
  simp [metricComp]

/-- `T.metric.gMatrix x * T.metric.ginvMatrix x = 1`. -/
lemma TeVeSMetric.inv_mul (T : TeVeSMetric) (x : SpaceTime 3) :
    T.metric.gMatrix x * T.metric.ginvMatrix x = 1 :=
  T.metric.gMatrix_mul_ginvMatrix (x := x) (by
    change x ∈ (Set.univ : Set (SpaceTime 3))
    trivial)

/-- `T.metric.gMatrix x * T.metric.ginvMatrix x = 1`. -/
lemma TeVeSMetric.mul_inv (T : TeVeSMetric) (x : SpaceTime 3) :
    T.metric.ginvMatrix x * T.metric.gMatrix x = 1 :=
  T.metric.ginvMatrix_mul_gMatrix (x := x) (by
    change x ∈ (Set.univ : Set (SpaceTime 3))
    trivial)

/-!
## C. The TeVeS action and field equations at a point

The TeVeS action couples the Einstein term to the aether-projected scalar gradient and a scalar
potential. Varying it gives a projected scalar equation and a modified Einstein equation whose
scalar and vector stress contributions are supplied as data, so the equations are stated as
residuals rather than derived. The modified Einstein residual is the shared
`modifiedEinsteinResidual` from `Modified/Common/EinsteinResidual`.
-/

/-- The TeVeS action density at a point:
`R / (16 π G) - (1/2) (g^{μν} - U^μ U^ν) ∂_μ φ ∂_ν φ - V`, with the projected kinetic term and the
scalar potential `V` supplied and `G` the gravitational constant. The matter coupling to the
disformal metric is not included. -/
noncomputable def tevesActionDensity (G : GravitationalConstant) (R gradPhiSq V : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) - gradPhiSq / 2 - V

/-- The TeVeS scalar equation in one frame component: the aether-projected d'Alembertian of the
scalar equals the supplied source. -/
noncomputable def tevesScalarResidual (projBox source : ℝ) : ℝ :=
  projBox - source

/-- The scalar equation holds exactly when the projected d'Alembertian equals its source. -/
lemma tevesScalarResidual_eq_zero_iff (projBox source : ℝ) :
    tevesScalarResidual projBox source = 0 ↔ projBox = source := by
  rw [tevesScalarResidual, sub_eq_zero]

/-- A point at which the TeVeS field equations hold. -/
structure IsTeVeSSolution (G : GravitationalConstant) (Ecouple T projBox source : ℝ) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : modifiedEinsteinResidual G Ecouple T = 0
  /-- The scalar equation holds. -/
  scalar_eq : tevesScalarResidual projBox source = 0

/-!
## D. Disformal components, determinant, and projected scalar gradient

The rest-frame aether is `U = ∂_t`. Writing `η` for the flat Einstein metric, the disformal
physical metric has components `e^{-2φ}(η_{μν} - U_μ U_ν) + e^{2φ} U_μ U_ν`. Its determinant and
volume density reduce to exponentials, and the projector `q^{μν} = η^{μν} - U^μ U^ν` projects the
scalar gradient onto the spatial hypersurface.
-/

/-- Coordinate components of the rest-frame aether `U = ∂_t`. -/
def restAetherComp (μ : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = Sum.inl 0 then 1 else 0

/-- The components `restAetherComp` agree with the shared rest-frame aether vector. -/
lemma restAetherComp_eq_minkowskiRestAether (μ : Fin 1 ⊕ Fin 3) :
    restAetherComp μ = minkowskiRestAether μ := by
  simp [restAetherComp, minkowskiRestAether, Lorentz.Vector.basis_apply, eq_comm]

/-- Component form of the TeVeS disformal law in the rest frame:
`g̃_{μν} = e^{-2φ} (η_{μν} - U_μ U_ν) + e^{2φ} U_μ U_ν`. -/
lemma metricComp_disformal (T : TeVeSMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    metricComp T x μ ν =
      Real.exp (-2 * T.φ x) * (minkowskiMatrix μ ν - restAetherComp μ * restAetherComp ν) +
        Real.exp (2 * T.φ x) * restAetherComp μ * restAetherComp ν := by
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [metricComp, restAetherComp]

/-- The covariant physical metric matrix is diagonal in the rest frame. -/
lemma TeVeSMetric.gMatrix_eq_diagonal (T : TeVeSMetric) (x : SpaceTime 3) :
    T.metric.gMatrix x = Matrix.diagonal (fun μ => metricComp T x μ μ) := by
  ext μ ν
  by_cases h : μ = ν
  · subst ν
    simp [CoordinateMetric.gMatrix]
  · simp [CoordinateMetric.gMatrix, h, metricComp]

/-- Determinant of the TeVeS physical metric matrix: `det g̃ = -e^{-4φ}`. -/
lemma TeVeSMetric.det_gMatrix (T : TeVeSMetric) (x : SpaceTime 3) :
    (T.metric.gMatrix x).det = -Real.exp (-4 * T.φ x) := by
  rw [TeVeSMetric.gMatrix_eq_diagonal, Matrix.det_diagonal]
  have ht : metricComp T x (Sum.inl 0) (Sum.inl 0) = Real.exp (2 * T.φ x) := by
    simp [metricComp]
  have hs : ∀ i : Fin 3, metricComp T x (Sum.inr i) (Sum.inr i) =
      -Real.exp (-2 * T.φ x) := by
    intro i
    simp [metricComp]
  rw [Fintype.prod_sum_type, Fin.prod_univ_one, ht]
  simp only [Fin.prod_univ_three, hs]
  have hexp3 : (Real.exp (-2 * T.φ x)) ^ 3 = Real.exp (-6 * T.φ x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcube : (-Real.exp (-2 * T.φ x) : ℝ) ^ 3 = -Real.exp (-6 * T.φ x) := by
    rw [show (-Real.exp (-2 * T.φ x) : ℝ) ^ 3 =
      -(Real.exp (-2 * T.φ x)) ^ 3 by ring, hexp3]
  have hprod : (-Real.exp (-2 * T.φ x)) * (-Real.exp (-2 * T.φ x)) *
      (-Real.exp (-2 * T.φ x)) = -Real.exp (-6 * T.φ x) := by
    calc
      (-Real.exp (-2 * T.φ x)) * (-Real.exp (-2 * T.φ x)) *
          (-Real.exp (-2 * T.φ x)) = (-Real.exp (-2 * T.φ x) : ℝ) ^ 3 := by ring
      _ = -Real.exp (-6 * T.φ x) := hcube
  rw [hprod]
  have hexp : Real.exp (2 * T.φ x) * Real.exp (-6 * T.φ x) =
      Real.exp (-4 * T.φ x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_neg, hexp]

/-- The TeVeS physical volume density `√(-det g̃) = e^{-2φ}` in the aether rest frame. -/
noncomputable def TeVeSMetric.volumeDensity (T : TeVeSMetric) (x : SpaceTime 3) : ℝ :=
  Real.exp (-2 * T.φ x)

/-- The square of the TeVeS volume density is `-det g̃`. -/
lemma TeVeSMetric.volumeDensity_sq (T : TeVeSMetric) (x : SpaceTime 3) :
    T.volumeDensity x ^ 2 = -(T.metric.gMatrix x).det := by
  have hexp : Real.exp (-2 * T.φ x) * Real.exp (-2 * T.φ x) =
      Real.exp (-4 * T.φ x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [TeVeSMetric.volumeDensity, sq, hexp, TeVeSMetric.det_gMatrix]
  ring

/-- The TeVeS volume density is the square root of `-det g̃`. -/
lemma TeVeSMetric.volumeDensity_eq_sqrt (T : TeVeSMetric) (x : SpaceTime 3) :
    T.volumeDensity x = Real.sqrt (-(T.metric.gMatrix x).det) := by
  calc
    T.volumeDensity x = Real.sqrt ((T.volumeDensity x) ^ 2) :=
      (Real.sqrt_sq (by
        rw [TeVeSMetric.volumeDensity]
        exact (Real.exp_pos _).le)).symm
    _ = Real.sqrt (-(T.metric.gMatrix x).det) := by
      rw [TeVeSMetric.volumeDensity_sq]

/-- The rest-frame spatial projector `q^{μν} = η^{μν} - U^μ U^ν` acting on scalar gradients. -/
def spatialProjectorComp (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  minkowskiMatrix μ ν - restAetherComp μ * restAetherComp ν

/-- The spatial projector is symmetric. -/
lemma spatialProjectorComp_symm (μ ν : Fin 1 ⊕ Fin 3) :
    spatialProjectorComp μ ν = spatialProjectorComp ν μ := by
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [spatialProjectorComp, restAetherComp]

/-- The spatial projector annihilates the rest-frame aether. -/
lemma spatialProjectorComp_apply_restAether (μ : Fin 1 ⊕ Fin 3) :
    (∑ ν : Fin 1 ⊕ Fin 3, spatialProjectorComp μ ν * restAetherComp ν) = 0 := by
  rcases μ with i | i <;> fin_cases i <;>
    simp [spatialProjectorComp, restAetherComp]

/-- The projected scalar kinetic invariant `q^{μν} ∂_μ φ ∂_ν φ` in the rest frame. -/
noncomputable def projectedGradSq (dphi : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    spatialProjectorComp μ ν * dphi μ * dphi ν

/-- In the rest frame the projected scalar kinetic invariant is `-|∇φ|²`. -/
lemma projectedGradSq_eq (dphi : Fin 1 ⊕ Fin 3 → ℝ) :
    projectedGradSq dphi = -∑ i : Fin 3, dphi (Sum.inr i) ^ 2 := by
  simp [projectedGradSq, spatialProjectorComp, restAetherComp, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  ring

/-- The TeVeS action density in the aether rest frame, expressed through the spatial gradient
of the scalar field. -/
lemma tevesActionDensity_restFrame (G : GravitationalConstant) (R V : ℝ)
    (dphi : Fin 1 ⊕ Fin 3 → ℝ) :
    tevesActionDensity G R (projectedGradSq dphi) V =
      R / (16 * Real.pi * (G : ℝ)) + (∑ i : Fin 3, dphi (Sum.inr i) ^ 2) / 2 - V := by
  rw [tevesActionDensity, projectedGradSq_eq]
  ring

/-!
## E. The nonlinear scalar equation and spherical point-mass field

In the quasi-static weak-field limit the TeVeS scalar equation has the Bekenstein–Milgrom form
`div (μ (|∇φ| / a₀) ∇φ) = 4 π G ρ`. The interpolating function and the divergence are supplied;
the residual and the standard-interpolant spherical field make the shared MOND interpolant
available to TeVeS.
-/

/-- The TeVeS scalar field equation `div (μ (|∇φ| / a₀) ∇φ) = 4 π G ρ` written as a residual, with
the interpolating-function divergence supplied. -/
noncomputable def tevesScalarEquationResidual
    (G : GravitationalConstant) (rho divMuGrad : ℝ) : ℝ :=
  divMuGrad - 4 * Real.pi * (G : ℝ) * rho

/-- The TeVeS scalar equation holds exactly when the scalar divergence equals `4 π G ρ`. -/
lemma tevesScalarEquationResidual_eq_zero_iff
    (G : GravitationalConstant) (rho divMuGrad : ℝ) :
    tevesScalarEquationResidual G rho divMuGrad = 0 ↔
      divMuGrad = 4 * Real.pi * (G : ℝ) * rho := by
  rw [tevesScalarEquationResidual, sub_eq_zero]

/-- Explicit solution of `standardMu (g / a₀) * g = g_N` for the spherical scalar field strength
`g = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. -/
noncomputable def tevesStandardScalarAcceleration (a0 gN : ℝ) : ℝ :=
  Real.sqrt ((gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2)) / 2)

/-- The explicit standard-interpolant scalar field strength is nonnegative. -/
lemma tevesStandardScalarAcceleration_nonneg (a0 gN : ℝ) :
    0 ≤ tevesStandardScalarAcceleration a0 gN :=
  Real.sqrt_nonneg _

/-- The square of the explicit scalar field strength. -/
lemma tevesStandardScalarAcceleration_sq (a0 gN : ℝ) :
    tevesStandardScalarAcceleration a0 gN ^ 2 =
      (gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2)) / 2 := by
  unfold tevesStandardScalarAcceleration
  rw [Real.sq_sqrt]
  positivity

/-- The explicit scalar field strength satisfies the quartic
`g⁴ = g_N² (a₀² + g²)` associated with the standard interpolating function. -/
lemma tevesStandardScalarAcceleration_fourth (a0 gN : ℝ) :
    tevesStandardScalarAcceleration a0 gN ^ 4 =
      gN ^ 2 * (a0 ^ 2 + tevesStandardScalarAcceleration a0 gN ^ 2) := by
  have hsq := tevesStandardScalarAcceleration_sq a0 gN
  have hroot : Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2) ^ 2 =
      gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show tevesStandardScalarAcceleration a0 gN ^ 4 =
      (tevesStandardScalarAcceleration a0 gN ^ 2) ^ 2 by ring, hsq]
  nlinarith [hroot]

/-- The squared scalar field strength equals `g_N √(a₀² + g²)`, the square-root form of
the standard-interpolant field equation. -/
lemma tevesStandardScalarAcceleration_sq_eq_mul_sqrt {a0 gN : ℝ} (hgN : 0 ≤ gN) :
    tevesStandardScalarAcceleration a0 gN ^ 2 =
      gN * Real.sqrt (a0 ^ 2 + tevesStandardScalarAcceleration a0 gN ^ 2) := by
  have hfourth := tevesStandardScalarAcceleration_fourth a0 gN
  have htake : Real.sqrt ((tevesStandardScalarAcceleration a0 gN ^ 2) ^ 2) =
      Real.sqrt (gN ^ 2 * (a0 ^ 2 + tevesStandardScalarAcceleration a0 gN ^ 2)) := by
    rw [show (tevesStandardScalarAcceleration a0 gN ^ 2) ^ 2 =
      tevesStandardScalarAcceleration a0 gN ^ 4 by ring, hfourth]
  rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg gN), Real.sqrt_sq hgN] at htake
  exact htake

/-- The explicit scalar field strength solves the standard-interpolant scalar equation:
`standardMu (g / a₀) * g = g_N`. -/
lemma tevesStandardScalarAcceleration_relation {a0 gN : ℝ} (ha0 : 0 < a0) (hgN : 0 ≤ gN) :
    standardMu (tevesStandardScalarAcceleration a0 gN / a0) *
      tevesStandardScalarAcceleration a0 gN = gN := by
  set g := tevesStandardScalarAcceleration a0 gN
  have hsq := tevesStandardScalarAcceleration_sq_eq_mul_sqrt (a0 := a0) hgN
  have hsqrtpos : 0 < Real.sqrt (a0 ^ 2 + g ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < a0 ^ 2 := by positivity
    nlinarith [sq_nonneg g]
  have hmu : standardMu (g / a0) * g =
      g ^ 2 / Real.sqrt (a0 ^ 2 + g ^ 2) := by
    have hrewrite : (1 : ℝ) + (g / a0) ^ 2 = (a0 ^ 2 + g ^ 2) / a0 ^ 2 := by
      field_simp [ha0.ne']
    have hsqrt : Real.sqrt (1 + (g / a0) ^ 2) =
        Real.sqrt (a0 ^ 2 + g ^ 2) / a0 := by
      rw [hrewrite, Real.sqrt_div (by positivity : 0 ≤ a0 ^ 2 + g ^ 2),
        Real.sqrt_sq ha0.le]
    simp only [standardMu]
    rw [hsqrt]
    field_simp [ha0.ne', hsqrtpos.ne']
  calc
    standardMu (g / a0) * g = g ^ 2 / Real.sqrt (a0 ^ 2 + g ^ 2) := hmu
    _ = gN := by
      rw [div_eq_iff hsqrtpos.ne']
      exact hsq

/-- For positive `a₀` and `g_N`, the explicit scalar field strength is positive. -/
lemma tevesStandardScalarAcceleration_pos {a0 gN : ℝ} (ha0 : 0 < a0) (hgN : 0 < gN) :
    0 < tevesStandardScalarAcceleration a0 gN := by
  rcases lt_or_eq_of_le (tevesStandardScalarAcceleration_nonneg a0 gN) with h | h
  · exact h
  · exfalso
    have hrel := tevesStandardScalarAcceleration_relation ha0 hgN.le
    rw [← h] at hrel
    simp at hrel
    linarith

/-- The explicit scalar field strength is at least the Newtonian source `g_N`. -/
lemma tevesStandardScalarAcceleration_ge_newtonian {a0 gN : ℝ} (ha0 : 0 < a0)
    (hgN : 0 ≤ gN) :
    gN ≤ tevesStandardScalarAcceleration a0 gN := by
  rcases eq_or_lt_of_le hgN with h | h
  · rw [← h]
    simp [tevesStandardScalarAcceleration]
  · have hgpos := tevesStandardScalarAcceleration_pos ha0 h
    have hrel := tevesStandardScalarAcceleration_relation ha0 hgN
    have hmu := (standardMu_bounds (div_pos hgpos ha0)).2
    calc
      gN = standardMu (tevesStandardScalarAcceleration a0 gN / a0) *
          tevesStandardScalarAcceleration a0 gN := hrel.symm
      _ ≤ tevesStandardScalarAcceleration a0 gN := by
        simpa using (mul_lt_mul_of_pos_right hmu hgpos).le

/-- Deep-MOND lower bound for the scalar field strength: `a₀ g_N ≤ g²`. -/
lemma tevesStandardScalarAcceleration_deep_bound {a0 gN : ℝ} (ha0 : 0 ≤ a0)
    (hgN : 0 ≤ gN) :
    a0 * gN ≤ tevesStandardScalarAcceleration a0 gN ^ 2 := by
  rw [tevesStandardScalarAcceleration_sq_eq_mul_sqrt hgN]
  have hle : a0 ≤ Real.sqrt (a0 ^ 2 + tevesStandardScalarAcceleration a0 gN ^ 2) := by
    rw [Real.le_sqrt ha0 (by positivity)]
    nlinarith [sq_nonneg (tevesStandardScalarAcceleration a0 gN)]
  calc
    a0 * gN = gN * a0 := by ring
    _ ≤ gN * Real.sqrt (a0 ^ 2 + tevesStandardScalarAcceleration a0 gN ^ 2) :=
        mul_le_mul_of_nonneg_left hle hgN

/-- The spherical point-mass scalar field strength obtained from the standard interpolating
function: `standardMu (g / a₀) g = G M / r²`. -/
noncomputable def tevesPointMassScalarField
    (G : GravitationalConstant) (M a0 r : ℝ) : ℝ :=
  tevesStandardScalarAcceleration a0 ((G : ℝ) * M / r ^ 2)

/-- The point-mass scalar field strength is nonnegative. -/
lemma tevesPointMassScalarField_nonneg (G : GravitationalConstant) (M a0 r : ℝ) :
    0 ≤ tevesPointMassScalarField G M a0 r :=
  tevesStandardScalarAcceleration_nonneg _ _

/-- The spherical point-mass scalar field satisfies the standard-interpolant scalar equation
at every nonzero radius. -/
lemma tevesPointMassScalarField_relation {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    standardMu (tevesPointMassScalarField G M a0 r / a0) *
      tevesPointMassScalarField G M a0 r = (G : ℝ) * M / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  unfold tevesPointMassScalarField
  exact tevesStandardScalarAcceleration_relation ha0 (div_nonneg hGM hr2.le)

/-- The enclosed spherical scalar flux `r² μ(g / a₀) g` of the point-mass field is constant
and equals `G M`. -/
lemma tevesPointMassScalarField_flux {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (tevesPointMassScalarField G M a0 r / a0) *
      tevesPointMassScalarField G M a0 r) = (G : ℝ) * M := by
  rw [tevesPointMassScalarField_relation ha0 hGM hr]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The point-mass scalar field is at least the Newtonian `G M / r²`. -/
lemma tevesPointMassScalarField_ge_newtonian {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 < a0) (hGM : 0 ≤ (G : ℝ) * M) :
    (G : ℝ) * M / r ^ 2 ≤ tevesPointMassScalarField G M a0 r := by
  unfold tevesPointMassScalarField
  exact tevesStandardScalarAcceleration_ge_newtonian ha0 (div_nonneg hGM (sq_nonneg r))

/-- Deep-MOND lower bound for the point-mass scalar field: `a₀ (G M / r²) ≤ g²`. -/
lemma tevesPointMassScalarField_deep_bound {G : GravitationalConstant} {M a0 r : ℝ}
    (ha0 : 0 ≤ a0) (hGM : 0 ≤ (G : ℝ) * M) :
    a0 * ((G : ℝ) * M / r ^ 2) ≤ tevesPointMassScalarField G M a0 r ^ 2 := by
  unfold tevesPointMassScalarField
  exact tevesStandardScalarAcceleration_deep_bound ha0 (div_nonneg hGM (sq_nonneg r))

/-!
## F. The aether kinetic sector and general scalar free function

The rest-frame aether is unit timelike, `η^{μν} U_μ U_ν = 1`, and a general unit timelike aether
has field strength `F_{μν} = ∂_μ U_ν - ∂_ν U_μ`. In the flat frame the kinetic invariant
`F^{μν}F_{μν}` enters the TeVeS action with coefficient `K`, while the scalar sector carries a
general free function `F(k)` of the projected gradient invariant `k = q^{μν} ∂_μ φ ∂_ν φ`. Setting
`F(k) = -k/2` and using the constant rest-frame aether, whose field strength vanishes, reduces the
action density to `tevesActionDensity`.
-/

/-- The Minkowski norm squared `η^{μν} U_μ U_ν` of an aether covector `U`. -/
def aetherNorm (U : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * U μ * U μ

/-- The unit-timelike normalization `η^{μν} U_μ U_ν = 1` of an aether vector. -/
def IsUnitTimelikeAether (U : Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  aetherNorm U = 1

/-- The rest-frame aether `U = ∂_t` is unit timelike. -/
lemma restAether_isUnitTimelike : IsUnitTimelikeAether restAetherComp := by
  simp only [IsUnitTimelikeAether, aetherNorm, restAetherComp, minkowskiDiag,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  norm_num

/-- The flat-frame aether field strength `F_{μν} = ∂_μ U_ν - ∂_ν U_μ`. -/
noncomputable def aetherFieldStrength (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ μ (fun y => U y ν) x - ∂_ ν (fun y => U y μ) x

/-- The constant rest-frame aether field `U = ∂_t`. -/
noncomputable def restAetherField : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ :=
  fun _ => restAetherComp

/-- The constant rest-frame aether has vanishing field strength. -/
lemma restAetherField_strength (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength restAetherField x μ ν = 0 := by
  simp [aetherFieldStrength, restAetherField, SpaceTime.deriv_eq]

/-- The aether kinetic invariant `F_{μν}F^{μν}` in a flat frame. -/
noncomputable def aetherFieldStrengthSquared (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * minkowskiDiag ν *
      aetherFieldStrength U x μ ν * aetherFieldStrength U x μ ν

/-- The constant rest-frame aether has vanishing kinetic invariant. -/
lemma restAetherField_strengthSquared (x : SpaceTime 3) :
    aetherFieldStrengthSquared restAetherField x = 0 := by
  simp [aetherFieldStrengthSquared, restAetherField_strength]

/-- The TeVeS scalar action density with a general scalar free function `F` evaluated at
`k = q^{μν} ∂_μ φ ∂_ν φ`: `R / (16 π G) + F k - V`. -/
noncomputable def tevesFreeActionDensity (G : GravitationalConstant) (F : ℝ → ℝ)
    (R V k : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) + F k - V

/-- With the quadratic free function `F(k) = -k/2`, the free scalar action density is the earlier
`tevesActionDensity`. -/
lemma tevesFreeActionDensity_eq_actionDensity (G : GravitationalConstant) (R V k : ℝ) :
    tevesFreeActionDensity G (fun k => -k / 2) R V k = tevesActionDensity G R k V := by
  unfold tevesFreeActionDensity tevesActionDensity
  ring

/-- The TeVeS action density with the aether kinetic term `-K F² / (16 π G)`: the scalar free
function `F` and the aether kinetic coefficient `K` are supplied as data. -/
noncomputable def tevesFullActionDensity (G : GravitationalConstant) (F : ℝ → ℝ)
    (R V K k aetherSq : ℝ) : ℝ :=
  tevesFreeActionDensity G F R V k - K * aetherSq / (16 * Real.pi * (G : ℝ))

/-- In the constant rest-frame aether, with the quadratic scalar free function, the full TeVeS
action density reduces to `tevesActionDensity`. -/
lemma tevesFullActionDensity_quadratic_restAether (G : GravitationalConstant) (R V K k : ℝ)
    (x : SpaceTime 3) :
    tevesFullActionDensity G (fun k => -k / 2) R V K k
        (aetherFieldStrengthSquared restAetherField x) =
      tevesActionDensity G R k V := by
  rw [tevesFullActionDensity, restAetherField_strengthSquared,
    tevesFreeActionDensity_eq_actionDensity]
  ring

/-!
## G. Aether field equation and stress-energy

The flat-frame aether field strength is antisymmetric and diagonal-free. Its divergence-free
field equation `∂_μ F^{μν} = 0` is satisfied by the constant rest-frame aether, and its kinetic
stress-energy tensor `T^U_{μν} = F_{μρ} F_ν^ρ - ¼ η_{μν} F_{ρσ}F^{ρσ}` is symmetric and
traceless in four dimensions.
-/

/-- Antisymmetry of the aether field strength, `F_{μν} = -F_{νμ}`. -/
lemma aetherFieldStrength_antisymm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength U x μ ν = -aetherFieldStrength U x ν μ := by
  simp only [aetherFieldStrength]
  ring

/-- Diagonal aether field-strength components vanish, `F_{μμ} = 0`. -/
lemma aetherFieldStrength_diag (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength U x μ μ = 0 := by
  simp [aetherFieldStrength]

/-- The flat-frame aether field equation residual `∂_μ F^{μν}`. -/
noncomputable def aetherFieldResidual (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * ∂_ μ (fun y => aetherFieldStrength U y μ ν) x

/-- A field configuration solves the flat-frame source-free aether equation at `x`. -/
def IsAetherSolution (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3) : Prop :=
  ∀ ν, aetherFieldResidual U x ν = 0

/-- The constant rest-frame aether solves the source-free aether field equation. -/
lemma restAetherField_isAetherSolution (x : SpaceTime 3) :
    IsAetherSolution restAetherField x := by
  intro ν
  simp only [aetherFieldResidual, restAetherField_strength]
  simp [SpaceTime.deriv_eq]

/-- The aether kinetic stress-energy tensor in the flat `+---` frame:
`T^U_{μν} = ∑_ρ η^{ρρ} F_{μρ} F_{νρ} - ¼ η_{μν} F^{ρσ} F_{ρσ}`. -/
noncomputable def aetherStressEnergy (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (∑ ρ : Fin 1 ⊕ Fin 3,
      minkowskiDiag ρ * aetherFieldStrength U x μ ρ * aetherFieldStrength U x ν ρ)
    - (1 / 4) * (if μ = ν then minkowskiDiag μ else 0) *
        aetherFieldStrengthSquared U x

/-- The aether stress-energy tensor is symmetric. -/
lemma aetherStressEnergy_symm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherStressEnergy U x μ ν = aetherStressEnergy U x ν μ := by
  unfold aetherStressEnergy
  have hsum :
      (∑ ρ : Fin 1 ⊕ Fin 3,
        minkowskiDiag ρ * aetherFieldStrength U x μ ρ * aetherFieldStrength U x ν ρ) =
      (∑ ρ : Fin 1 ⊕ Fin 3,
        minkowskiDiag ρ * aetherFieldStrength U x ν ρ * aetherFieldStrength U x μ ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [hsum]
  by_cases h : μ = ν
  · subst ν
    ring
  · simp only [h, Ne.symm h, ite_false]

/-- The aether kinetic stress-energy tensor is traceless in four dimensions. -/
lemma aetherStressEnergy_trace (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * aetherStressEnergy U x μ μ) = 0 := by
  simp only [aetherStressEnergy, aetherFieldStrengthSquared, Fintype.sum_sum_type,
    Fin.sum_univ_one, Fin.sum_univ_three, minkowskiDiag, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

end TeVeS

end Modified

end GeneralRelativity
