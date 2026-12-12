/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Basic
public import PhyslibAlpha.Mathematics.Calculus.EulerLagrange
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.CanonicalForm
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
import PhyslibAlpha.Mathematics.ForMathlib.Topology.FiberBundle.Trivialization

/-!

# The Lagrange two-form

The Legendre map pulls the canonical forms of phase space back to the states of motion.

## i. Overview

The cotangent bundle `T*Q` carries the canonical one-form `λ = p dq` and the canonical symplectic
form `ω = -dλ`. The Legendre map `FL : TQ → T*Q` of a Lagrangian `L` pulls them back to the
Lagrange one-form `θ_L = FL*λ` and the Lagrange two-form `ω_L = FL*ω = -dθ_L` on the tangent
bundle. In a chart with positions `q` and velocities `v`, `θ_L = (∂L/∂v) dq` and `ω_L` is the
canonical form evaluated on the derivative of `(q, v) ↦ (q, ∂L/∂v)`.

## ii. Key results

- `Lagrangian.lagrangeOneForm` : The Lagrange one-form `θ_L = FL*λ`.
- `Lagrangian.lagrangeForm` : The Lagrange two-form `ω_L = -dθ_L`.
- `Lagrangian.mpullback_legendre_symplecticForm` : `FL*ω = ω_L`.
- `Lagrangian.eval₂_lagrangeForm` : `ω_L(X, W) = ω(dFL X, dFL W)`.
- `Lagrangian.eval₂_lagrangeForm_eq_fderiv_linearLegendreMap` : `ω_L` in a chart.

## iii. Table of contents

- A. The Lagrange forms
- B. The Legendre map in a chart
- C. The Lagrange two-form in a chart

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.5
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.2 [ref: MarsdenRatiu1999].
- The proofs are adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.Cotangent.Bundle`.

-/

@[expose] public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace Lagrangian

variable (L : Lagrangian I Q)

/-!

## A. The Lagrange forms

-/

/-- The Lagrange one-form `θ_L = FL*λ`, the pullback of the canonical one-form of the cotangent
bundle by the Legendre map. In a chart it is `(∂L/∂v) dq`. -/
def lagrangeOneForm : SmoothForm I.tangent (TangentBundle I Q) ℝ 1 :=
  SmoothForm.mpullback L.legendre L.contMDiff_legendre (CotangentBundle.liouvilleForm I Q)

/-- The Lagrange two-form `ω_L = -dθ_L`. -/
def lagrangeForm : SmoothTwoForm I.tangent (TangentBundle I Q) :=
  -mextDerivₗ I.tangent 1 L.lagrangeOneForm

/-- The Lagrange two-form is minus the exterior derivative of the Lagrange one-form. -/
lemma lagrangeForm_eq_neg_mextDerivₗ :
    L.lagrangeForm = -mextDerivₗ I.tangent 1 L.lagrangeOneForm := rfl

/-- The Legendre map pulls the canonical symplectic form `ω = -dλ` of the cotangent bundle back to
the Lagrange two-form: `FL*ω = ω_L`. -/
lemma mpullback_legendre_symplecticForm :
    SmoothForm.mpullback L.legendre L.contMDiff_legendre (CotangentBundle.symplecticForm I Q) =
      L.lagrangeForm := by
  rw [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, lagrangeForm_eq_neg_mextDerivₗ, lagrangeOneForm]

/-- The Lagrange two-form on two tangent vectors at `v` is the canonical symplectic form on their
images under the differential of the Legendre map. -/
lemma eval₂_lagrangeForm (v : TangentBundle I Q) (X W : TangentSpace I.tangent v) :
    SmoothBundleForm.eval₂ L.lagrangeForm v X W =
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) (L.legendre v)
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v X)
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v W) := by
  rw [← L.mpullback_legendre_symplecticForm, SmoothForm.eval₂_mpullback]

/-!

## B. The Legendre map in a chart

-/

/-- In the tangent-bundle chart at `v` and the cotangent-bundle chart at `FL(v)`, the Legendre map
is `(q, u) ↦ (q, ∂_u ℓ(q, u))` for the Lagrangian `ℓ = L ∘ (chart at v)⁻¹` in coordinates. -/
lemma extChartAt_legendre_extChartAt_symm (v : TangentBundle I Q) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent v).target) :
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (L.legendre v)
        (L.legendre ((extChartAt I.tangent v).symm y)) =
      linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y := by
  obtain ⟨hb, hw2⟩ := Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd v hy
  set w := (extChartAt I.tangent v).symm y
  have hy₁ : y.1 ∈ (extChartAt I v.proj).target := Bundle.fst_mem_extChartAt_target v hy
  have hwproj : w.proj = (extChartAt I v.proj).symm y.1 := Bundle.proj_extChartAt_symm v hy
  rw [CotangentBundle.extChartAt_apply]
  refine Prod.ext ?_ ?_
  · simp only [linearLegendreMap_fst, proj_legendre, hwproj]
    exact (extChartAt I v.proj).right_inv hy₁
  · refine (L.legendre_snd_comp_symmL hb).trans ?_
    rw [linearLegendreMap_snd, hw2]
    congr 1
    funext u
    simp only [Function.comp_apply]
    rw [Bundle.extChartAt_symm_apply_of_mem_baseSet v (hwproj ▸ hb), ← hwproj,
      Trivialization.symmL_apply _ hb]

/-- In the tangent-bundle chart at `v`, the momentum of a state of motion `w` with coordinates `y`,
paired with its velocity, is `∂_u ℓ(y)(y.2)` for the Lagrangian `ℓ = L ∘ (chart at v)⁻¹` in
coordinates. -/
lemma legendre_snd_extChartAt_symm (v : TangentBundle I Q) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent v).target) :
    (L.legendre ((extChartAt I.tangent v).symm y)).2 ((extChartAt I.tangent v).symm y).2 =
      (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y).2 y.2 := by
  obtain ⟨hb, hw2⟩ := Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd v hy
  set w := (extChartAt I.tangent v).symm y
  set e := trivializationAt E (TangentSpace I) v.proj
  have h := congrArg Prod.snd (L.extChartAt_legendre_extChartAt_symm v hy)
  rw [CotangentBundle.extChartAt_apply] at h
  rw [← h, ← hw2]
  exact congrArg (L.legendre w).2
    ((Trivialization.symmL_apply e hb _).trans (e.symm_proj_apply w hb)).symm

/-!

## C. The Lagrange two-form in a chart

-/

variable [I.Boundaryless]

/-- The differential of the Legendre map at `v`, read in the charts at `v` and `FL(v)`, is the
derivative of the Legendre map of the Lagrangian `ℓ = L ∘ (chart at v)⁻¹` in coordinates. -/
lemma mfderiv_legendre_eq_fderiv_linearLegendreMap (v : TangentBundle I Q) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v =
      fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
        (extChartAt I.tangent v v) := by
  have hFL := (L.contMDiff_legendre v).mdifferentiableAt (by simp)
  rw [hFL.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I.tangent) v] with y hy
  exact L.extChartAt_legendre_extChartAt_symm v hy

/-- The differential of the energy at `v` is the derivative of the energy
`∂_u ℓ(y)(y.2) - ℓ(y)` of the Lagrangian `ℓ = L ∘ (chart at v)⁻¹` in coordinates. -/
lemma mvfderiv_energy_eq_fderiv (v : TangentBundle I Q) :
    mvfderiv I.tangent L.energy v =
      fderiv ℝ (fun y ↦ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm) y).2 y.2 -
        (L ∘ (extChartAt I.tangent v).symm) y) (extChartAt I.tangent v v) := by
  have hE := (L.contMDiff_energy v).mdifferentiableAt (by simp)
  rw [mvfderiv_eq_fderivWithin_extChartAt_target hE,
    fderivWithin_of_isOpen (isOpen_extChartAt_target v) (mem_extChartAt_target v)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I.tangent) v] with y hy
  simp only [Function.comp_apply, energy_apply, L.legendre_snd_extChartAt_symm v hy]

/-- In the tangent-bundle chart at `v`, the Lagrange two-form is the canonical symplectic form
`((δq₁, δp₁), (δq₂, δp₂)) ↦ δp₂(δq₁) - δp₁(δq₂)` on positions and momenta, evaluated on the derivative of the Legendre map of the Lagrangian
`ℓ = L ∘ (chart at v)⁻¹` in coordinates. -/
lemma eval₂_lagrangeForm_eq_fderiv_linearLegendreMap (v : TangentBundle I Q)
    (X W : TangentSpace I.tangent v) :
    SmoothBundleForm.eval₂ L.lagrangeForm v X W =
      strongDualCotangentSymplecticForm
        (fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
          (extChartAt I.tangent v v) X)
        (fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
          (extChartAt I.tangent v v) W) := by
  rw [← L.mpullback_legendre_symplecticForm,
    SmoothForm.eval₂_mpullback L.legendre L.contMDiff_legendre,
    CotangentBundle.eval₂_symplecticForm, L.mfderiv_legendre_eq_fderiv_linearLegendreMap]
  -- Both sides evaluate the canonical form on the same two vectors of the model `E × E'`.
  rfl

end Lagrangian

end ClassicalMechanics.Geometric
