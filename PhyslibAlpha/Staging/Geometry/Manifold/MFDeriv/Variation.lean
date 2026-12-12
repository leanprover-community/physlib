module

public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Curve

public section

open Filter Set
open scoped Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {m n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}

variable (I) in
/-- A two-parameter family `F : ℝ → ℝ → M` is a **`C^n` variation with fixed endpoints** of its
central curve `F 0` between the parameters `a` and `b` when the uncurried family
`(s, t) ↦ F s t` is `C^n` at every point of `{0} × [a, b]` and, for `s` near `0`, the curve `F s`
passes through `F 0 a` at `a` and through `F 0 b` at `b`. -/

structure IsFixedEndpointVariation (n : WithTop ℕ∞) (F : ℝ → ℝ → M) (a b : ℝ) : Prop where
  /-- A fixed-endpoint variation is `C^n` at every point of `{0} × [a, b]`. -/
  contMDiffAt : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)
  /-- Near `s = 0`, the curves of a fixed-endpoint variation start at `F 0 a`. -/
  eventually_apply_left : ∀ᶠ s in 𝓝 0, F s a = F 0 a
  /-- Near `s = 0`, the curves of a fixed-endpoint variation end at `F 0 b`. -/
  eventually_apply_right : ∀ᶠ s in 𝓝 0, F s b = F 0 b

namespace IsFixedEndpointVariation

/-- A `C^n` fixed-endpoint variation is a `C^m` fixed-endpoint variation for every `m ≤ n`. -/

theorem of_le (h : IsFixedEndpointVariation I n F a b) (hmn : m ≤ n) :
    IsFixedEndpointVariation I m F a b :=
  ⟨fun t ht ↦ (h.contMDiffAt t ht).of_le hmn, h.eventually_apply_left, h.eventually_apply_right⟩

end IsFixedEndpointVariation

end TauCeti.Manifold
