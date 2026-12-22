/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Parseval's identity

For a Hilbert basis `bᵢ` every vector `v` satisfies `∑ |⟪bᵢ, v⟫|² = ‖v‖²`.

## i. Overview

This file proves Parseval's identity. Applied to vectors `xₙ` it shows that the double sum
`∑ |⟪bᵢ, xₙ⟫|²` over `i` and `n` is finite if `∑ ‖xₙ‖²` is finite.

## ii. Key results

- `HilbertBasis.hasSum_norm_sq_inner` : Parseval's identity.
- `HilbertBasis.summable_norm_sq_inner` : the double sum `∑ |⟪bᵢ, xₙ⟫|²` is finite.

## iii. Table of contents

- A. Parseval's identity

## iv. References

* None.

-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {x : κ → H}

/-! ## A. Parseval's identity -/

/-- Parseval's identity `∑ |⟪bᵢ, v⟫|² = ‖v‖²`. -/
lemma hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 H) (v : H) :
    HasSum (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [RCLike.reCLM_apply, inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm v, ← sq,
    inner_self_eq_norm_sq] using (b.hasSum_inner_mul_inner v v).mapL RCLike.reCLM

/-- If `∑ ‖xₙ‖²` is finite, then so is the double sum `∑ |⟪bᵢ, xₙ⟫|²`. -/
lemma summable_norm_sq_inner (b : HilbertBasis ι 𝕜 H)
    (hx : Summable fun n ↦ ‖x n‖ ^ 2) : Summable fun p : κ × ι ↦ ‖⟪b p.2, x p.1⟫_𝕜‖ ^ 2 := by
  rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
  refine ⟨fun n ↦ (b.hasSum_norm_sq_inner (x n)).summable, ?_⟩
  simpa only [(b.hasSum_norm_sq_inner _).tsum_eq] using hx

end HilbertBasis
