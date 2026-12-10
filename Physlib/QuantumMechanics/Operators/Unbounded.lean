/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Physlib.QuantumMechanics.Operators.Basic
/-!

# Unbounded operators

## i. Overview

We take a more narrow definition of *unbounded operator* to be a partially-defined linear map
which is both densely-defined and closable.

## ii. Key results

- `IsUnbounded` : The definition of an unbounded operator as being both densely defined
  and closable.
- `IsUnbounded.adjoint` : The adjoint of an unbounded operator is unbounded.
- `IsUnbounded.adjoint_closure_eq_adjoint` : The identity `U.closure† = U†` for unbounded `U`.
- `IsUnbounded.adjoint_adjoint_eq_closure` : The identity `U†† = U.closure` for unbounded `U`.

## iii. Table of contents

- A. Definition of unbounded operator
- B. Unbounded from dense domain and closable
- C. Properties of unbounded operators
  - C.1. Algebraic
  - C.2. Adjoints and closures
  - C.3. Range, kernel and orthogonal subspaces

## iv. References

-/

@[expose] public section

namespace LinearPMap

open InnerProductSpaceSubmodule Submodule

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {U : H →ₗ.[ℂ] H'}

/-!
## A. Definition of unbounded operator
-/

/-- A `LinearPMap` is an unbounded operator if it has dense domain and is closable. -/
def IsUnbounded (U : H →ₗ.[ℂ] H') : Prop := U.HasDenseDomain ∧ U.IsClosable

lemma isUnbounded_def : U.IsUnbounded ↔ U.HasDenseDomain ∧ U.IsClosable := Iff.rfl

/-!
## B. Unbounded from dense domain and closable
-/

/-- A densely defined operators is unbounded *if and only if* it is closable. -/
lemma HasDenseDomain.isUnbounded_iff_isClosable (h : U.HasDenseDomain) :
    U.IsUnbounded ↔ U.IsClosable :=
  and_iff_right h

/-- A closable operator is unbounded *if and only if* it is densely defined. -/
lemma IsClosable.isUnbounded_iff_hasDenseDomain (h : U.IsClosable) :
    U.IsUnbounded ↔ U.HasDenseDomain :=
  and_iff_left h

/-- A closed operator is unbounded *if and only if* it is densely defined. -/
lemma IsClosed.isUnbounded_iff_hasDenseDomain (h : U.IsClosed) : U.IsUnbounded ↔ U.HasDenseDomain :=
  and_iff_left h.isClosable

/-!
## C. Properties of unbounded operators
-/

namespace IsUnbounded

variable (h : U.IsUnbounded)

include h

/-- An unbounded operator is densely defined. -/
lemma hasDenseDomain : U.HasDenseDomain := h.1

/-- An unbounded operator is closable. -/
lemma isClosable : U.IsClosable := h.2

/-!
### C.1. Algebraic
-/

@[aesop safe apply]
protected lemma smul (c : ℂ) : (c • U).IsUnbounded := ⟨h.1.smul c, h.2.smul c⟩

@[aesop safe apply]
protected lemma neg : (-U).IsUnbounded := ⟨h.1.neg, h.2.neg⟩

/-!
### C.2. Adjoints and closures
-/

/-- The adjoint of an unbounded operator is unbounded. -/
lemma adjoint [CompleteSpace H] [CompleteSpace H'] : U†.IsUnbounded := by
  refine ⟨?_, (adjoint_isClosed h.1).isClosable⟩
  by_contra h_adj
  obtain ⟨y, hy⟩ := not_forall.mp h_adj
  have h_ne_bot : U†.domainᗮ = ⊥ → False := by
    rw [← orthogonal_eq_top_iff, orthogonal_orthogonal_eq_closure]
    exact fun a ↦ ne_of_mem_of_not_mem' mem_top hy a.symm
  obtain ⟨x, hx, hx'⟩ := exists_mem_ne_zero_of_ne_bot h_ne_bot
  apply hx'
  refine graph_fst_eq_zero_snd U.closure ?_ rfl
  rw [← IsClosable.graph_closure_eq_closure_graph h.2,
    mem_submodule_closure_iff_mem_submoduleToLp_closure, ← orthogonal_orthogonal_eq_closure,
    ← mem_submodule_adjoint_adjoint_iff_mem_submoduleToLp_orthogonal_orthogonal,
    ← adjoint_graph_eq_graph_adjoint h.1, mem_submodule_adjoint_iff_mem_submoduleToLp_orthogonal]
  rintro ⟨y, Uy⟩ hy
  simp only [neg_zero, WithLp.prod_inner_apply, inner_zero_right, add_zero]
  exact hx y (mem_domain_of_mem_graph hy)

/-- The closure of an unbounded operator is unbounded. -/
lemma closure : U.closure.IsUnbounded := ⟨h.1.closure, h.2.closureIsClosable⟩

/-- An unbounded operator has the same adjoint as its closure. -/
@[simp]
lemma adjoint_closure_eq_adjoint [CompleteSpace H] : U.closure† = U† := by
  refine eq_of_eq_graph ?_
  ext
  rw [adjoint_graph_eq_graph_adjoint h.1, adjoint_graph_eq_graph_adjoint h.1.closure,
    ← IsClosable.graph_closure_eq_closure_graph h.2,
    mem_submodule_closure_adjoint_iff_mem_submoduleToLp_closure_orthogonal, orthogonal_closure,
    mem_submodule_adjoint_iff_mem_submoduleToLp_orthogonal]

/-- The double adjoint of an unbounded operator is its closure. -/
@[simp]
lemma adjoint_adjoint_eq_closure [CompleteSpace H] [CompleteSpace H'] : U†† = U.closure := by
  refine eq_of_eq_graph ?_
  ext
  rw [adjoint_graph_eq_graph_adjoint h.adjoint.1, adjoint_graph_eq_graph_adjoint h.1,
    ← IsClosable.graph_closure_eq_closure_graph h.2,
    mem_submodule_adjoint_adjoint_iff_mem_submoduleToLp_orthogonal_orthogonal,
    orthogonal_orthogonal_eq_closure, mem_submodule_closure_iff_mem_submoduleToLp_closure]

lemma le_adjoint_adjoint [CompleteSpace H] [CompleteSpace H'] : U ≤ U†† :=
  h.adjoint_adjoint_eq_closure ▸ U.le_closure

lemma isClosed_iff [CompleteSpace H] [CompleteSpace H'] : U.IsClosed ↔ U†† = U :=
  h.adjoint_adjoint_eq_closure ▸ h.2.isClosed_iff

/-!
### C.3. Range, kernel and orthogonal subspaces
-/

/-- `U†.rangeᗮ = U.closure.ker` -/
lemma orthogonal_adjoint_range [CompleteSpace H] [CompleteSpace H'] :
    U†.toFun.rangeᗮ = U.closure.toFun.ker.map U.closure.domain.subtype :=
  h.adjoint_adjoint_eq_closure ▸ h.adjoint.hasDenseDomain.orthogonal_range

/-- `U.closure.kerᗮ = U†.range` -/
lemma orthogonal_closure_ker [CompleteSpace H] [CompleteSpace H'] :
    (U.closure.toFun.ker.map U.closure.domain.subtype)ᗮ = U†.toFun.range.closure :=
  h.adjoint_adjoint_eq_closure ▸ h.adjoint.hasDenseDomain.orthogonal_adjoint_ker

end IsUnbounded

end LinearPMap
