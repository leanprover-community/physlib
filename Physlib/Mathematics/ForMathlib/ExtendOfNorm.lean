/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Values of the extension of a bounded linear map

The extension of a bounded linear map from a dense subspace keeps its values in a closed set.

## i. Overview

Let `f.extendOfNorm e` be the continuous extension of a linear map `f` along a linear map `e` with
dense range. If `e (x n)` tends to `y` and every `f (x n)` lies in a closed set `C`, then the
extension sends `y` into `C`.

## ii. Key results

- `LinearMap.extendOfNorm_mem_of_tendsto` : the extension sends a limit of points `e (x n)` with
  `f (x n)` in a closed set into that set.

## iii. Table of contents

- A. Closed sets

## iv. References

* None.

-/

@[expose] public section

open Filter Topology

namespace LinearMap

variable {𝕜 𝕜₂ E Eₗ F : Type*} [NormedDivisionRing 𝕜] [NormedDivisionRing 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂}
  [AddCommGroup E] [SeminormedAddCommGroup Eₗ] [NormedAddCommGroup F]
  [Module 𝕜 E] [Module 𝕜₂ F] [IsBoundedSMul 𝕜₂ F] [Module 𝕜 Eₗ] [IsBoundedSMul 𝕜 Eₗ]
  [CompleteSpace F] {f : E →ₛₗ[σ₁₂] F} {e : E →ₗ[𝕜] Eₗ}

/-! ## A. Closed sets -/

/-- If `e (x n)` tends to `y` and every `f (x n)` lies in a closed set `C`, then the extension of
`f` along `e` sends `y` into `C`. -/
lemma extendOfNorm_mem_of_tendsto {C : Set F} (hC : IsClosed C) (he : DenseRange e)
    (hf : ∃ M, ∀ x, ‖f x‖ ≤ M * ‖e x‖) {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → E} {y : Eₗ}
    (hx : Tendsto (fun i ↦ e (x i)) l (𝓝 y)) (h : ∀ i, f (x i) ∈ C) :
    f.extendOfNorm e y ∈ C := by
  refine hC.mem_of_tendsto (((f.extendOfNorm e).continuous.tendsto y).comp hx) (.of_forall ?_)
  intro i
  rw [Function.comp_apply, extendOfNorm_eq he hf]
  exact h i

end LinearMap
