/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Lemmas

/-!
# Index raising and the inverse metric

On a finite-dimensional real pseudo-inner product space `E`, the inverse of the musical isomorphism
`PseudoInnerProductSpace.flatEquiv ℝ E` raises indices; over `ℝ` it is the real-linear
equivalence `PseudoInnerProductSpace.sharpEquiv E : E⋆ ≃L[ℝ] E`.

## i. Overview

Raising both indices of a pair of
covectors gives the inverse metric on `E⋆`, a pseudo-inner product of the same index.

* `PseudoInnerProductSpace.sharpEquiv`, `PseudoInnerProductSpace.sharpL`: index raising
  `♯ : E⋆ ≃L[ℝ] E`, as an equivalence and as a continuous linear map.
* `PseudoInnerProductSpace.dualPseudoInnerSL`, `PseudoInnerProductSpace.dual`: the induced form
  on `E⋆`, that is the inverse metric.

**Implementation notes**

`sharpEquiv` and `sharpL` are elaborated with four short-circuit instance proofs on `ℝ` as local
instances: Mathlib's `instIsTopologicalAddGroupReal`, and `continuousAdd_real`,
`continuousConstSMul_real` and `smulCommClass_real`, stated here because Mathlib has no named
instance of these types. `sharpEquiv` reads `flatEquiv ℝ E` at that real type through a `let`.
Their values then contain no auxiliary proof (`_proof_n`). Lean shares an auxiliary proof
between the definitions of one file; without one here, the definitions that raise indices with
these maps, such as the Ricci and scalar curvatures, have the same constants in this library as in
a single-file copy of their definitions.

## ii. Key results

* `PseudoInnerProductSpace.pseudoInner_sharpL_right`, `pseudoInner_sharpL_left`: pairing with a
  raised covector is evaluation.
* `PseudoInnerProductSpace.index_dual_eq`: the inverse metric has the same index.

## iii. Table of contents

- A. Index raising
- B. The induced form on the dual

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press,
  1983, chapter 3, Lemma 6.
-/

@[expose] public section

open Module QuadraticMap

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E]

/-!
## A. Index raising
-/

section Musical

/-!
Short-circuit instances for the two definitions of this section, next to Mathlib's
`instIsTopologicalAddGroupReal`; see the implementation notes.
-/

/-- Short-circuit instance: addition on `ℝ` is continuous. -/
lemma continuousAdd_real : ContinuousAdd ℝ :=
  inferInstance

/-- Short-circuit instance: multiplication by a constant on `ℝ` is continuous. -/
lemma continuousConstSMul_real : ContinuousConstSMul ℝ ℝ :=
  inferInstance

/-- Short-circuit instance: the actions of `ℝ` on itself commute. -/
lemma smulCommClass_real : SMulCommClass ℝ ℝ ℝ :=
  inferInstance

attribute [local instance high] continuousAdd_real instIsTopologicalAddGroupReal
  continuousConstSMul_real smulCommClass_real

variable (E) in
/-- The musical isomorphism `♯ : E⋆ ≃L[ℝ] E`, inverse to `flatEquiv ℝ E`. -/
noncomputable def sharpEquiv : (E →L[ℝ] ℝ) ≃L[ℝ] E :=
  let flat : E ≃L⋆[ℝ] (E →L[ℝ] ℝ) := flatEquiv ℝ E
  flat.symm

variable (E) in
/-- Index raising `♯ : E⋆ →L[ℝ] E`, as a continuous linear map. -/
noncomputable def sharpL : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (sharpEquiv E).toContinuousLinearMap

end Musical

/-- `sharpL` applies `sharpEquiv`. -/
lemma sharpL_apply (η : E →L[ℝ] ℝ) : sharpL E η = sharpEquiv E η :=
  rfl

/-- Lowering an index with `(sharpEquiv E).symm` is pairing. -/
@[simp]
lemma sharpEquiv_symm_apply (v w : E) : (sharpEquiv E).symm v w = pseudoInner ℝ v w :=
  rfl

/-- Raising the index of `⟪v, ·⟫` gives back `v`. -/
@[simp]
lemma sharpL_pseudoInnerSL (v : E) : sharpL E (pseudoInnerSL (𝕜 := ℝ) (E := E) v) = v :=
  (sharpEquiv E).apply_symm_apply v

/-- Lowering the index of a raised covector gives it back. -/
@[simp]
lemma pseudoInnerSL_sharpL (η : E →L[ℝ] ℝ) :
    pseudoInnerSL (𝕜 := ℝ) (E := E) (sharpL E η) = η :=
  (sharpEquiv E).symm_apply_apply η

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma pseudoInner_sharpL_left (v : E) (η : E →L[ℝ] ℝ) : pseudoInner ℝ (sharpL E η) v = η v :=
  pseudoInner_flatEquiv_symm_left η v

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma pseudoInner_sharpL_right (v : E) (η : E →L[ℝ] ℝ) : pseudoInner ℝ v (sharpL E η) = η v := by
  rw [real_pseudoInner_comm, pseudoInner_sharpL_left]

/-!
## B. The induced form on the dual
-/

variable (E) in
/-- The form induced on `E⋆` by raising both indices, `(ω₁, ω₂) ↦ ω₁ (ω₂♯)`; for a metric tensor,
the inverse metric `g^{ab}`. -/
noncomputable def dualPseudoInnerSL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] ℝ) (F' := (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    { toFun := fun ω : E →L[ℝ] ℝ ↦ ω.comp (sharpL E)
      map_add' := fun ω₁ ω₂ ↦ by ext ω; simp
      map_smul' := fun c ω ↦ by ext ω'; simp }

@[simp]
lemma dualPseudoInnerSL_apply (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualPseudoInnerSL E ω₁ ω₂ = ω₁ (sharpL E ω₂) :=
  rfl

lemma dualPseudoInnerSL_eq_pseudoInner_sharpL (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualPseudoInnerSL E ω₁ ω₂ = pseudoInner ℝ (sharpL E ω₁) (sharpL E ω₂) := by
  rw [dualPseudoInnerSL_apply, pseudoInner_sharpL_left]

lemma dualPseudoInnerSL_symm (ω₁ ω₂ : E →L[ℝ] ℝ) :
    dualPseudoInnerSL E ω₁ ω₂ = dualPseudoInnerSL E ω₂ ω₁ := by
  simp only [dualPseudoInnerSL_eq_pseudoInner_sharpL]
  exact real_pseudoInner_comm _ _

lemma dualPseudoInnerSL_nondegenerate (ω : E →L[ℝ] ℝ)
    (h : ∀ η : E →L[ℝ] ℝ, dualPseudoInnerSL E ω η = 0) : ω = 0 := by
  ext v
  simpa only [dualPseudoInnerSL_apply, sharpL_pseudoInnerSL, zero_apply]
    using h (pseudoInnerSL (𝕜 := ℝ) (E := E) v)

variable (E) in
/-- `E⋆` with the inverse form. Deliberately a `def`: as an instance it would let typeclass
inference loop through iterated duals. -/
noncomputable abbrev dual : PseudoInnerProductSpace ℝ (E →L[ℝ] ℝ) where
  pseudoInnerSL := dualPseudoInnerSL E
  pseudoInner_conj_symm ω η := dualPseudoInnerSL_symm η ω
  pseudoInner_nondegenerate := dualPseudoInnerSL_nondegenerate

/-- Raising both indices is an isometry, so the inverse metric on `E⋆` has the same index. -/
lemma index_dual_eq :
    letI := dual E
    index (E →L[ℝ] ℝ) = index E := by
  let _ := dual E
  refine (QuadraticMap.Equivalent.sigNeg_eq
    ⟨{ toLinearEquiv := (sharpEquiv E).symm.toLinearEquiv, map_app' := fun v ↦ ?_ }⟩).symm
  exact (congrArg ((sharpEquiv E).symm v) ((sharpEquiv E).apply_symm_apply v)).trans
    (sharpEquiv_symm_apply v v)

end PseudoInnerProductSpace
