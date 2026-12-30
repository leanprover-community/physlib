/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PoincareTheorem

/-!
# API regression test for Poincaré's theorem

Check that `symplectic_spatial_jacobian_of_hamiltonian_flow`
establishes symplecticity of the spatial Jacobian of a sufficiently
smooth flow satisfying Hamilton's equations and the identity
initial condition.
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
    {t : ℝ} (ht : t ∈ s) (z : E) :
    LinearMap.toMatrix b b (fderiv ℝ (fun w => F (t, w)) z).toLinearMap ∈
      Matrix.symplecticGroup ι ℝ := by
        exact symplectic_spatial_jacobian_of_hamiltonian_flow b hs hconn hH hF ht₀ hinit hFlow ht z

end ClassicalMechanics
