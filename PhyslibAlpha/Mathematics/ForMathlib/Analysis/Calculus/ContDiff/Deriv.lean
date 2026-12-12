/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!

# TITLE

SUMMARY

## i. Overview

OVERVIEW

## ii. Key results

KEYS

## iii. Table of contents

- A. The derivative of a smooth function

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.ContDiff.Differentiable`.

-/

@[expose] public section

/-!

## X. The derivative of a smooth function

-/

noncomputable section

open scoped ContDiff Topology

section

open scoped ContDiff Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {x : E}

/-- The derivative of a function of one variable that is `C^n` at `x`, with `n ≠ 0`, is continuous
at `x`. -/
theorem ContDiffAt.continuousAt_deriv {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) :
    ContinuousAt (deriv f) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hf.continuousAt_fderiv hn).clm_apply (continuousAt_const (y := (1 : 𝕜)))

end

end
