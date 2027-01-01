/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Physlib.ProbabilisticTheory.OrderUnit.Basic
public import Physlib.ProbabilisticTheory.State.Basic

/-!
# Extension of states to larger systems

A state of a system extends to every larger system that contains it.

## i. Overview

A state of a large system restricts to a state of every system it contains. Conversely every state
of the smaller system is the restriction of some state of the large one.

## ii. Key results

- `ProbabilisticTheory.State.exists_comap_eq` : every state of a system is the restriction of a
  state of the larger system.

## iii. Table of contents

- A. Extension of states

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.State

variable {P Q : ProbabilisticTheory}

/-! ## A. Extension of states -/

/-- Let `Φ` embed a system into a larger one. Every state of the system is then the restriction of
a state of the larger system. -/
lemma exists_comap_eq {Φ : Channel P Q} (hΦ : ∀ {a b}, Φ a ≤ Φ b → a ≤ b) (α : P.State) :
    ∃ ω : Q.State, ω.comap Φ = α := by
  let e := LinearEquiv.ofInjective Φ.toLinearMap
    fun _ _ h ↦ le_antisymm (hΦ h.le) (hΦ h.ge)
  have he (y) : Φ (e.symm y) = y := congrArg Subtype.val (e.apply_symm_apply y)
  have he1 : (e 1 : Q.Observables) = 1 := map_one Φ
  obtain ⟨g, hg, hg0⟩ := riesz_extension (.positive ℝ Q.Observables)
    ⟨Φ.toLinearMap.range, α.toLinearMap ∘ₗ e.symm.toLinearMap⟩
    (fun y hy ↦ map_nonneg α (hΦ (by simpa [he] using hy)))
    (fun y ↦ (exists_real_shift_nonneg y).imp' (fun r ↦ e (r • 1)) (by simp [he1]))
  have hgΦ (a) : g (Φ a) = α a := (hg (e a)).trans (congrArg α (e.symm_apply_apply a))
  exact ⟨.ofLinearMap g hg0 (by rw [← map_one Φ, hgΦ, map_one]), DFunLike.ext _ _ hgΦ⟩

end ProbabilisticTheory.State
