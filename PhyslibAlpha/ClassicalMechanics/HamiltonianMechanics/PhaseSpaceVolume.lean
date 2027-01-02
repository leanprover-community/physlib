/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume preservation by symplectic maps

## i. Overview

In a finite-dimensional real vector space with a chosen symplectic coordinate basis,
a map whose derivative is symplectic preserves additive Haar measure on measurable
sets on which the map is injective.

## ii. Key results

- `measure_image_eq_of_symplectic_fderivWithin` : measure preservation for an
  injective map with symplectic derivative on a measurable set.

## iii. Table of contents

- A. Volume preservation

## iv. References

* Mathlib: `Mathlib.LinearAlgebra.SymplecticGroup`,
  `Mathlib.MeasureTheory.Function.Jacobian`.
-/

@[expose] public section

open MeasureTheory Module
open scoped ENNReal

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι]

/-!
## A. Volume preservation
-/

/-- A differentiable map with symplectic derivative in the coordinates given by
the basis `b` preserves additive Haar measure on every measurable set on which it
is injective. The two blocks of the basis can represent momenta and positions. -/
lemma measure_image_eq_of_symplectic_fderivWithin
    (b : Basis (ι ⊕ ι) ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hinj : Set.InjOn f s)
    (hsymp : ∀ x ∈ s,
      LinearMap.toMatrix b b (f' x).toLinearMap ∈ Matrix.symplecticGroup ι ℝ) :
    μ (f '' s) = μ s := by
  calc
    μ (f '' s) = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| ∂μ :=
      (lintegral_abs_det_fderiv_eq_addHaar_image μ hs hf hinj).symm
    _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
      apply setLIntegral_congr_fun hs
      intro x hx
      have hdet : (f' x).det = 1 := by
        change LinearMap.det (f' x).toLinearMap = 1
        rw [← LinearMap.det_toMatrix b]
        exact SymplecticGroup.det_eq_one (hsymp x hx)
      simp [hdet]
    _ = μ s := setLIntegral_one s

end ClassicalMechanics
