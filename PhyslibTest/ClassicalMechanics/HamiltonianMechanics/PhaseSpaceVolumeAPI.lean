/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PhaseSpaceVolume

/-!
# API regression test for phase-space volume preservation

Check that `measure_image_eq_of_symplectic_fderivWithin` can be
applied to establish preservation of additive Haar measure on a
measurable set `s`, given:

* a basis of canonical phase-space coordinates;
* a Fréchet derivative of the map within `s`;
* injectivity of the map on `s`;
* symplecticity of the derivative at every point of `s`.

The expected conclusion is `μ (f '' s) = μ s`.

-/

open MeasureTheory Module
open scoped ENNReal

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι]


example
    (b : Basis (ι ⊕ ι) ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hinj : Set.InjOn f s)
    (hsymp : ∀ x ∈ s,
      LinearMap.toMatrix b b (f' x).toLinearMap ∈ Matrix.symplecticGroup ι ℝ) :
    μ (f '' s) = μ s := by
      exact measure_image_eq_of_symplectic_fderivWithin b μ hs hf hinj hsymp

end ClassicalMechanics
