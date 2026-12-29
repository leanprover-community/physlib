/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Physlib.ProbabilisticTheory.Weight.State

/-!
# The evolution of weights

A channel evolves weights in the same way as states.

## i. Overview

A weight `w` generalizes a state. Its values can be infinite, as for the trace of a quantum system
or the volume of a phase space. A channel `Φ` evolves it to the weight `A ↦ w (Φ A)`. For a state
this is the evolution `ω ↦ ω ∘ Φ`.

## ii. Key results

- `Weight.comap` : a channel `Φ` evolves the weight `w` to the weight `A ↦ w (Φ A)`.
- `Weight.sum` : the sum of a family of weights.
- `ProbabilisticTheory.State.toWeight_comap` : states evolve in the same way as weights.

## iii. Table of contents

- A. The evolution of weights
- B. The evolution of states

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory

variable {P Q : ProbabilisticTheory}

/-! ## A. The evolution of weights -/

namespace Weight

@[ext]
lemma ext {v w : Weight P} (h : ∀ A, v A = w A) : v = w := LinearMap.ext h

/-- The weight `A ↦ w (T A)` for a positive linear map `T`. -/
def comp (w : Weight Q) (T : P.Observables →ₚ[ℝ] Q.Observables) : Weight P where
  toFun A := w ⟨T A, map_nonneg T A.2⟩
  map_add' A B := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' c A := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp

/-- A channel `Φ` evolves the weight `w` to the weight `A ↦ w (Φ A)`. -/
def comap (w : Weight Q) (Φ : Channel P Q) : Weight P := w.comp Φ.toPositiveLinearMap

/-- The sum `A ↦ ∑ wᵢ A` of a family of weights. -/
noncomputable def sum {ι : Type*} (w : ι → Weight P) : Weight P where
  toFun A := ∑' i, w i A
  map_add' A B := by simp only [map_add, tsum_add]
  map_smul' c A := by simp only [map_smul, ENNReal.smul_def, smul_eq_mul, ENNReal.tsum_mul_left,
    RingHom.id_apply]

end Weight

/-! ## B. The evolution of states -/

namespace ProbabilisticTheory.State

/-- The weight of the evolved state `ω ∘ Φ` is the evolved weight of `ω`. -/
lemma toWeight_comap (ω : Q.State) (Φ : Channel P Q) :
    (ω.comap Φ).toWeight = ω.toWeight.comap Φ := rfl

/-- A state is determined by its weight. -/
lemma toWeight_injective : Function.Injective (toWeight (P := P)) := fun _ _ h ↦
  Weight.stateEquiv.symm.injective (Subtype.ext h)

end ProbabilisticTheory.State
