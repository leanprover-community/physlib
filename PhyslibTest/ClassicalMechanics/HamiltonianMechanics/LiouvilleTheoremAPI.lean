/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.LiouvilleTheorem


/-!
# API regression test for Liouville's theorem

Check that `hamiltonian_flow_measure_image` establishes preservation
of phase-space volume under Hamiltonian evolution, given:

* a sufficiently smooth Hamiltonian;
* a sufficiently smooth flow satisfying Hamilton's equations;
* the identity map as the initial flow;
* injectivity of the flow on a measurable region `A`.

The expected conclusion is `μ ((fun z => F (t, z)) '' A) = μ A`.
-/

open Matrix Module MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]


example
    (b : Basis (ι ⊕ ι) ℝ E) {H : ℝ → E → ℝ} {F : ℝ × E → E}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hH : ∀ u ∈ s, ContDiff ℝ 2 (H u)) (hF : ContDiff ℝ 2 F)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : ∀ z, F (t₀, z) = z)
    (hFlow : ∀ u ∈ s, ∀ z,
      HasDerivAt (fun v => F (v, z)) (hamiltonianVectorField b (H u) (F (u, z))) u)
    {t : ℝ} (ht : t ∈ s)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hA : MeasurableSet A) (hinj : Set.InjOn (fun z => F (t, z)) A) :
    μ ((fun z => F (t, z)) '' A) = μ A := by
      exact hamiltonian_flow_measure_image b hs hconn hH hF ht₀ hinit hFlow ht μ hA hinj

end ClassicalMechanics
