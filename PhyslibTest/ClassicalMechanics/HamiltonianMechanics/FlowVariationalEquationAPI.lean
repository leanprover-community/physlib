/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.FlowVariationalEquation

/-! Regression checks for the public theorem statements. -/

open Module
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


example {F : ℝ × E → E} (hF : ContDiff ℝ 2 F) {X : E → E}
    (t : ℝ) (z : E)
    (hT : ∀ w, HasDerivAt (fun r => F (r, w)) (X (F (t, w))) t)
    (hX : DifferentiableAt ℝ X (F (t, z))) :
    HasDerivAt (fun s => fderiv ℝ (fun w => F (s, w)) z)
      ((fderiv ℝ X (F (t, z))).comp (fderiv ℝ (fun w => F (t, w)) z)) t := by
  apply hasDerivAt_spatial_fderiv <;> assumption

example
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {F : ℝ × E → E} (hF : ContDiff ℝ 2 F) {X : E → E}
    (t : ℝ) (z : E)
    (hT : ∀ w, HasDerivAt (fun r => F (r, w)) (X (F (t, w))) t)
    (hX : DifferentiableAt ℝ X (F (t, z))) :
    HasDerivAt (fun u => LinearMap.toMatrix b b (fderiv ℝ (fun w => F (u, w)) z).toLinearMap)
      (LinearMap.toMatrix b b (fderiv ℝ X (F (t, z))).toLinearMap *
        LinearMap.toMatrix b b (fderiv ℝ (fun w => F (t, w)) z).toLinearMap) t := by
  apply hasDerivAt_spatial_jacobian <;> assumption

end ClassicalMechanics
