module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

public section

open Filter Set
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜] F} {s t : Set E} {x : E}

namespace TauCeti

/-- The exterior derivative within a set does not change when the set is modified away from a
point `y`, as long as it is unchanged near the base point (punctured at `y`). -/

theorem extDerivWithin_congr_set' (y : E) (h : s =ᶠ[𝓝[{y}ᶜ] x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x := by
  rw [extDerivWithin, extDerivWithin, fderivWithin_congr_set' y h]

/-- The exterior derivative within a set only depends on the germ of the set at the base
point. -/

theorem extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x :=
  extDerivWithin_congr_set' x <| h.filter_mono inf_le_left

/-- Iterating the exterior derivative within a set still depends only on the germ of that set. -/

theorem extDerivWithin_extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin (extDerivWithin ω s) s x = extDerivWithin (extDerivWithin ω t) t x := by
  rw [extDerivWithin_congr_set h]
  apply Filter.EventuallyEq.extDerivWithin_eq
  · filter_upwards [(Filter.Eventually.eventually_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
    exact extDerivWithin_congr_set hy
  · exact extDerivWithin_congr_set h

/-- The exterior derivative within a set commutes with multiplication of the coefficients by a
scalar from a division semiring acting on the coefficient space, such as `ℂ` acting on a complex
space regarded over `ℝ`. No differentiability is needed. -/

theorem extDerivWithin_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (ω : E → E [⋀^Fin n]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    extDerivWithin (c • ω) s x = c • extDerivWithin ω s x := by
  have h := fderivWithin_const_smul_field (f := ω) c hs
  rw [extDerivWithin, extDerivWithin, h]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c _

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ}

end ContinuousLinearMap

end
