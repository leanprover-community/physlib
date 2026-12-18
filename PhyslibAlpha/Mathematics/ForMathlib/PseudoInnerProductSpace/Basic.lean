/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Star

/-!
# Pseudo-inner product spaces

A pseudo-inner product is a nondegenerate Hermitian form, continuous in the curried sense
described below. It need not be positive.

## i. Overview

The class equips a vector space `E` over `𝕜 = ℝ` or `ℂ` carrying a topology with a nondegenerate
Hermitian form. The map `v ↦ pseudoInner 𝕜 v` is a continuous conjugate-linear map into the space
of continuous linear functionals. Results that require continuity of addition or scalar
multiplication assume those properties separately. Every inner product space has an instance
with `pseudoInner 𝕜` equal to `inner 𝕜` by `rfl`.

The following variable block is the standard way to say "let `E` be a pseudo-inner product
space":
```
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E]
```

The class does not extend `Inner`. On a space which already carries an inner product, such as a
tangent space of a Riemannian manifold, the inner product and an indefinite form coexist, and
`inner 𝕜` keeps its meaning. O'Neill's scalar products correspond to the real,
finite-dimensional case with the usual vector space topology.

## ii. Key results

- `PseudoInnerProductSpace 𝕜 E` : a continuous, conjugate-symmetric, nondegenerate form on `E`.
- `pseudoInner 𝕜 v w` : the form evaluated at two vectors.
- `InnerProductSpace.toPseudoInnerProductSpace` : an inner product space is a pseudo-inner
  product space, and `pseudoInner_eq_inner` holds by `rfl`.
- `PseudoInnerProductSpace.ofBilinForm` : a Hermitian form with trivial left kernel on a
  finite-dimensional space.
- `PseudoInnerProductSpace.neg` : the negated form.
- `PseudoInnerProductSpace.flatEquiv` : the musical isomorphism `v ↦ pseudoInner 𝕜 v ·` from `E`
  onto `StrongDual 𝕜 E` in finite dimension; its inverse raises indices.

## iii. Table of contents

- A. The class
- B. Algebraic identities
- C. Inner product spaces
- D. Construction from a sesquilinear form
- E. The negated form
- F. Musical isomorphisms

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 2, Definitions 17 and 20.

-/

@[expose] public section

open ComplexConjugate Module

/-!

## A. The class

-/

/-- A *pseudo-inner product space* is a vector space with a topology and a nondegenerate
Hermitian form whose curried map into the continuous dual is continuous. The class imposes
no positivity condition or continuity assumptions on the vector space operations. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] where
  /-- The form as a continuous sesquilinear map, conjugate-linear in its first argument. -/
  pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The form is conjugate-symmetric. -/
  protected pseudoInner_conj_symm (v w : E) : conj (pseudoInnerSL w v) = pseudoInnerSL v w
  /-- The form is nondegenerate: only `0` is orthogonal to every vector. -/
  protected pseudoInner_nondegenerate (v : E) : (∀ w, pseudoInnerSL v w = 0) → v = 0

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The curried sesquilinear form determines the pseudo-inner product structure. -/
@[ext]
lemma PseudoInnerProductSpace.ext {g g' : PseudoInnerProductSpace 𝕜 E}
    (h : @PseudoInnerProductSpace.pseudoInnerSL 𝕜 E _ _ _ _ g =
      @PseudoInnerProductSpace.pseudoInnerSL 𝕜 E _ _ _ _ g') : g = g' := by
  cases g
  cases g'
  congr

variable (𝕜) in
/-- The pseudo-inner product of `v` and `w`, conjugate-linear in `v` and linear in `w`. -/
def pseudoInner [PseudoInnerProductSpace 𝕜 E] (v w : E) : 𝕜 :=
  PseudoInnerProductSpace.pseudoInnerSL v w

/-!

## B. Algebraic identities

-/

section Basic

variable [PseudoInnerProductSpace 𝕜 E]

@[simp]
lemma PseudoInnerProductSpace.pseudoInnerSL_apply (v w : E) :
    pseudoInnerSL v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInner_conj_symm (v w : E) : conj (pseudoInner 𝕜 w v) = pseudoInner 𝕜 v w :=
  PseudoInnerProductSpace.pseudoInner_conj_symm v w

lemma pseudoInner_self_conj (v : E) : conj (pseudoInner 𝕜 v v) = pseudoInner 𝕜 v v :=
  pseudoInner_conj_symm v v

lemma pseudoInner_eq_zero_symm {v w : E} : pseudoInner 𝕜 v w = 0 ↔ pseudoInner 𝕜 w v = 0 := by
  rw [← pseudoInner_conj_symm]
  exact star_eq_zero

lemma real_pseudoInner_comm {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (v w : F) : pseudoInner ℝ w v = pseudoInner ℝ v w :=
  pseudoInner_conj_symm v w

@[simp]
lemma pseudoInner_zero_left (w : E) : pseudoInner 𝕜 0 w = 0 := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_zero_right (v : E) : pseudoInner 𝕜 v 0 = 0 := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_add_left (u v w : E) :
    pseudoInner 𝕜 (u + v) w = pseudoInner 𝕜 u w + pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_add_right (u v w : E) :
    pseudoInner 𝕜 u (v + w) = pseudoInner 𝕜 u v + pseudoInner 𝕜 u w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_neg_left (v w : E) : pseudoInner 𝕜 (-v) w = -pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_neg_right (v w : E) : pseudoInner 𝕜 v (-w) = -pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_sub_left (u v w : E) :
    pseudoInner 𝕜 (u - v) w = pseudoInner 𝕜 u w - pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_sub_right (u v w : E) :
    pseudoInner 𝕜 u (v - w) = pseudoInner 𝕜 u v - pseudoInner 𝕜 u w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_smul_left (r : 𝕜) (v w : E) :
    pseudoInner 𝕜 (r • v) w = conj r * pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_smul_right (r : 𝕜) (v w : E) :
    pseudoInner 𝕜 v (r • w) = r * pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma real_pseudoInner_smul_left {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (r : ℝ) (v w : F) :
    pseudoInner ℝ (r • v) w = r * pseudoInner ℝ v w :=
  pseudoInner_smul_left r v w

lemma ext_pseudoInner_right {u v : E} (h : ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w) :
    u = v :=
  sub_eq_zero.mp <| PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) _ fun w ↦ by
    simp [h w]

lemma ext_pseudoInner_left {u v : E} (h : ∀ w, pseudoInner 𝕜 w u = pseudoInner 𝕜 w v) :
    u = v :=
  ext_pseudoInner_right (𝕜 := 𝕜) fun w ↦ by
    rw [← pseudoInner_conj_symm, h, pseudoInner_conj_symm]

lemma PseudoInnerProductSpace.injective_pseudoInnerSL :
    Function.Injective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E) :=
  fun _ _ h ↦ ext_pseudoInner_right fun w ↦ congr($h w)

end Basic

/-!

## C. Inner product spaces

-/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- An inner product space is a pseudo-inner product space, whose form is the inner product. -/
noncomputable instance (priority := 100) InnerProductSpace.toPseudoInnerProductSpace :
    PseudoInnerProductSpace 𝕜 F where
  pseudoInnerSL := innerSL 𝕜
  pseudoInner_conj_symm := inner_conj_symm
  pseudoInner_nondegenerate v h := inner_self_eq_zero.mp (h v)

@[simp]
lemma pseudoInner_eq_inner (v w : F) : pseudoInner 𝕜 v w = inner 𝕜 v w :=
  rfl

end InnerProductSpace

namespace PseudoInnerProductSpace

/-!

## D. Construction from a sesquilinear form

-/

section OfBilinForm

variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The pseudo-inner product given by a Hermitian form with trivial left kernel on a
finite-dimensional space, where continuity is automatic. Over `ℝ` the form is a symmetric bilinear
form. -/
abbrev ofBilinForm (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (hB : B.IsSymm) (hB' : B.SeparatingLeft) :
    PseudoInnerProductSpace 𝕜 E where
  pseudoInnerSL :=
    { toLinearMap := LinearMap.toContinuousLinearMap.toLinearMap.comp B
      cont := by
        have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := E)
        exact IsModuleTopology.continuous_of_linearMapₛₗ (RCLike.continuous_conj (K := 𝕜)) _ }
  pseudoInner_conj_symm v w := hB.eq w v
  pseudoInner_nondegenerate := hB'

@[simp]
lemma pseudoInner_ofBilinForm (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (hB : B.IsSymm)
    (hB' : B.SeparatingLeft) (v w : E) :
    (letI := ofBilinForm B hB hB'; pseudoInner 𝕜 v w) = B v w :=
  rfl

end OfBilinForm

/-!

## E. The negated form

-/

section Neg

variable (𝕜 E) in
/-- The negated form `-pseudoInner 𝕜`, the same metric with the opposite sign convention. -/
abbrev neg [PseudoInnerProductSpace 𝕜 E] : PseudoInnerProductSpace 𝕜 E where
  pseudoInnerSL := -pseudoInnerSL
  pseudoInner_conj_symm v w := by simp
  pseudoInner_nondegenerate v h := ext_pseudoInner_right (𝕜 := 𝕜) fun w ↦ by simpa using h w

@[simp]
lemma pseudoInner_neg [PseudoInnerProductSpace 𝕜 E] (v w : E) :
    (letI := neg 𝕜 E; pseudoInner 𝕜 v w) = -pseudoInner 𝕜 v w :=
  rfl

end Neg

/-!

## F. Musical isomorphisms

-/

section Musical

variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [PseudoInnerProductSpace 𝕜 E]

/-- In finite dimension every continuous linear functional is `pseudoInner 𝕜 v ·` for some `v`. -/
lemma surjective_pseudoInnerSL :
    Function.Surjective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E) := by
  let φ : E →ₗ⋆[𝕜] StrongDual 𝕜 E := (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E).toLinearMap
  let e := LinearEquiv.ofInjective φ injective_pseudoInnerSL
  have hrank := lift_rank_eq_of_equiv_equiv (starRingEnd 𝕜) e.toAddEquiv
    (starRingAut (R := 𝕜)).bijective fun r v ↦ map_smulₛₗ e r v
  rw [← finrank_eq_rank, ← finrank_eq_rank, Cardinal.lift_natCast, Cardinal.lift_natCast,
    Nat.cast_inj] at hrank
  have hdual : finrank 𝕜 (StrongDual 𝕜 E) = finrank 𝕜 E :=
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := 𝕜)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
  rw [hdual, hrank]

variable (𝕜 E) in
/-- The musical isomorphism `♭ : v ↦ pseudoInner 𝕜 v ·` from `E` onto its dual. It is
conjugate-linear, and its inverse `♯` raises indices. -/
noncomputable def flatEquiv : E ≃L⋆[𝕜] StrongDual 𝕜 E :=
  let e : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E :=
    .ofBijective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E).toLinearMap
      ⟨injective_pseudoInnerSL, surjective_pseudoInnerSL⟩
  haveI := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
  { e with
    continuous_toFun := pseudoInnerSL.continuous
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMapₛₗ (RCLike.continuous_conj (K := 𝕜))
        e.symm.toLinearMap }

@[simp]
lemma flatEquiv_apply (v w : E) : flatEquiv 𝕜 E v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInner_flatEquiv_symm_left (η : StrongDual 𝕜 E) (v : E) :
    pseudoInner 𝕜 ((flatEquiv 𝕜 E).symm η) v = η v := by
  rw [← flatEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
lemma pseudoInner_flatEquiv_symm_right (η : StrongDual 𝕜 E) (v : E) :
    pseudoInner 𝕜 v ((flatEquiv 𝕜 E).symm η) = conj (η v) := by
  rw [← pseudoInner_conj_symm, pseudoInner_flatEquiv_symm_left]

end Musical

end PseudoInnerProductSpace
