/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve

/-!

# Variations of a curve with fixed endpoints

Two-parameter families of curves that keep the endpoints of a central curve fixed.

## i. Overview

A variation of a curve `γ : ℝ → M` is a two-parameter family `F : ℝ → ℝ → M` with `F 0 = γ`. Its
first argument is the variation parameter `s` and its second argument the curve parameter `t`. A
`C^n` variation with fixed endpoints between `a` and `b` is `C^n` along `{0} × [a, b]`. For `s` near
`0` its curves start at `γ a` and end at `γ b`. These are the variations of Hamilton's principle of
stationary action.

## ii. Key results

- `Manifold.IsFixedEndpointVariation` : a `C^n` variation with fixed endpoints.
- `Manifold.IsFixedEndpointVariation.of_le` : a `C^n` variation with fixed endpoints is a `C^m`
  one for every `m ≤ n`.

## iii. Table of contents

- A. Variations of a curve with fixed endpoints

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Variation`.

-/

/-! ## A. Variations of a curve with fixed endpoints -/

public section

open Filter Set
open scoped Manifold Topology

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {m n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}

variable (I) in
/-- A two-parameter family `F : ℝ → ℝ → M` is a `C^n` variation with fixed endpoints of its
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

end Manifold
