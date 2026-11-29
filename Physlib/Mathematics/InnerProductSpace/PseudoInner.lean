/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
meta import Lean.Util.CollectAxioms

/-!
# Pseudo-inner products and their inertia

A continuous symmetric nondegenerate real bilinear form gives a fibre its pseudo-inner product.

## i. Overview

The form can have either sign. Its index and coindex are derived from the quadratic form.
A symmetric nonsingular real matrix supplies the structure on its coordinate space.

## ii. Key results

- `PseudoInnerProductSpace.ofMatrix` realizes a coordinate metric on the existing vector space.
- `Matrix.quadraticForm_equivalent_of_congruence` transports inertia through an invertible coframe.

## iii. Table of contents

- A. The fibre form
- B. Coordinate representations

## iv. References

See Mathlib's signature theory for Sylvester's law of inertia.
-/

@[expose] public section

open Matrix

/-!
## A. The fibre form
-/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The quadratic form `v ↦ B v v` of a continuous bilinear form. No symmetry is required: the
companion is `(v, w) ↦ B v w + B w v`. -/
def toQuadraticForm (B : E →L[𝕜] E →L[𝕜] 𝕜) : QuadraticForm 𝕜 E := B.toBilinForm.toQuadraticMap

@[simp]
lemma toQuadraticForm_apply (B : E →L[𝕜] E →L[𝕜] 𝕜) (v : E) : B.toQuadraticForm v = B v v := rfl

end ContinuousLinearMap

/-- A real topological vector space with a continuous symmetric nondegenerate bilinear form.
Positivity is not assumed, so the topology of `E` is independent data.

`Pseudo` weakens positive definiteness to nondegeneracy, as in "pseudo-Riemannian".
In finite dimension, positive-definite forms have index zero. -/
class PseudoInnerProductSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  /-- The pseudo-inner product, as a continuous bilinear map. -/
  pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ
  /-- The pseudo-inner product is symmetric. -/
  pseudoInner_symm : ∀ v w : E, pseudoInnerSL v w = pseudoInnerSL w v
  /-- The pseudo-inner product is nondegenerate: a vector pairing to zero with everything is
  itself zero. -/
  pseudoInner_nondegenerate : ∀ v : E, (∀ w : E, pseudoInnerSL v w = 0) → v = 0

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The pseudo-inner product `⟪v, w⟫` of two vectors of a pseudo-inner product space. -/
noncomputable def pseudoInner [PseudoInnerProductSpace E] (v w : E) : ℝ :=
  PseudoInnerProductSpace.pseudoInnerSL v w

namespace PseudoInnerProductSpace

variable (E) [PseudoInnerProductSpace E]

/-- Index lowering `♭ : v ↦ pseudoInner v ·`, definitionally the pseudo-inner product.

A `def` rather than an `abbrev`: a reducible `flatL` would give `flatL_apply` the same left-hand
side as the unfolding of `pseudoInner`, and any simp set containing `pseudoInner` would loop. -/
def flatL : E →L[ℝ] (E →L[ℝ] ℝ) := PseudoInnerProductSpace.pseudoInnerSL

@[simp]
lemma flatL_apply (v w : E) : flatL E v w = pseudoInner v w := rfl

/-- The quadratic form `v ↦ pseudoInner v v`. Its `QuadraticForm.sigNeg` is the index. -/
noncomputable def toQuadraticForm : QuadraticForm ℝ E := (flatL E).toQuadraticForm

@[simp]
lemma toQuadraticForm_apply (v : E) : toQuadraticForm E v = pseudoInner v v := rfl

/-- The negative inertia in finite dimension. -/
noncomputable def index : ℕ := sigNeg (toQuadraticForm E)

lemma index_eq_sigNeg : index E = sigNeg (toQuadraticForm E) := rfl

/-- The positive inertia in finite dimension. -/
noncomputable def coindex : ℕ := sigPos (toQuadraticForm E)

lemma coindex_eq_sigPos : coindex E = sigPos (toQuadraticForm E) := rfl

end PseudoInnerProductSpace

/-!
## B. Coordinate representations
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric nondegenerate matrix gives a pseudo-inner product on its coordinate space. -/
@[instance_reducible]
noncomputable def PseudoInnerProductSpace.ofMatrix (g : Matrix ι ι ℝ) (hs : g.IsSymm)
    (hn : g.Nondegenerate) : PseudoInnerProductSpace (ι → ℝ) where
  pseudoInnerSL := g.toBilin'.toContinuousBilinearMap
  pseudoInner_symm := (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs).eq
  pseudoInner_nondegenerate := (Matrix.nondegenerate_toBilin'_iff.mpr hn).1

/-- An invertible change of coframe preserves the isometry class of the metric quadratic form. -/
lemma Matrix.quadraticForm_equivalent_of_congruence (g P : Matrix ι ι ℝ) (hP : IsUnit P) :
    (Pᵀ * g * P).toBilin'.toQuadraticMap.Equivalent g.toBilin'.toQuadraticMap := by
  let e := P.toLinearEquiv' hP.nonempty_invertible.some
  refine ⟨{ toLinearEquiv := e, map_app' := fun x => ?_ }⟩
  rw [← Matrix.toBilin'_comp]
  rfl

/-- The diagonal matrix represents the weighted sum of coordinate squares. -/
lemma Matrix.toQuadraticMap_diagonal (w : ι → ℝ) :
    (Matrix.diagonal w).toBilin'.toQuadraticMap = QuadraticMap.weightedSumSquares ℝ w := by
  ext x
  change (Matrix.diagonal w).toBilin' x x = _
  rw [Matrix.toBilin'_apply', QuadraticMap.weightedSumSquares_apply]
  simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm]

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ContinuousLinearMap.toQuadraticForm_apply, ``PseudoInnerProductSpace.flatL_apply,
      ``PseudoInnerProductSpace.toQuadraticForm_apply, ``PseudoInnerProductSpace.index_eq_sigNeg,
      ``PseudoInnerProductSpace.coindex_eq_sigPos, ``PseudoInnerProductSpace.ofMatrix,
      ``Matrix.quadraticForm_equivalent_of_congruence,
      ``Matrix.toQuadraticMap_diagonal] do
    let extra := (← collectAxioms decl).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError "{decl} depends on {extra}"
