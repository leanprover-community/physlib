/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Supremum
public import Physlib.ProbabilisticTheory.Channel.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Normal channels of quantum systems

On a separable Hilbert space normality is a statement about increasing sequences of observables.

## i. Overview

A channel is normal when it preserves suprema of increasing sequences of observables. On a separable
Hilbert space it then preserves suprema of all increasing families of observables.

## ii. Key results

- `QuantumMechanics.upperScottContinuous_iff_isNormal` : on a separable Hilbert space the normal
  channels are the channels that preserve suprema of all increasing families.

## iii. Table of contents

- A. Normality on a separable Hilbert space

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Normality on a separable Hilbert space -/

/-- On a separable Hilbert space a channel, such as a state, preserves suprema of all increasing
families of observables exactly when it is normal. -/
lemma upperScottContinuous_iff_isNormal [TopologicalSpace.SeparableSpace H]
    {P : ProbabilisticTheory} {Φ : Channel (quantum H) P} :
    UpperScottContinuous Φ ↔ Φ.IsNormal := by
  refine ⟨Channel.isNormal_of_upperScottContinuous, ?_⟩
  intro hΦ d hd hdir A hA
  obtain ⟨u, hu, hud, huA⟩ := TraceClass.exists_monotone_isLUB hd hdir hA
  refine ⟨(OrderHomClass.mono Φ).mem_upperBounds_image hA.1, ?_⟩
  intro B hB
  refine (hΦ u A hu huA).2 (Set.forall_mem_range.mpr ?_)
  intro n
  exact hB (Set.mem_image_of_mem Φ (hud n))

end QuantumMechanics
