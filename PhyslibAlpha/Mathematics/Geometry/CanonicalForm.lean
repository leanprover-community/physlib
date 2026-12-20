/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Canonical form in momentum-position coordinates

The one-form at `(p, q)` sends a displacement `(δp, δq)` to the inner product of `p` and `δq`.

## i. Overview

The exterior derivative of the canonical one-form gives the symplectic form `dp ∧ dq`.
We use momentum first, so the vector associated with a differential has components
`(-∂q, ∂p)`. The separate map `pairing` is the ordinary dot product
on real coordinate vectors.

## ii. Key results

- `symplecticSharp_pair` recovers a covector from its associated vector.
- `skew_pullForm` computes the exterior derivative after a smooth parametrisation.
- `pairing_coords` recovers a linear functional from its coordinate values.

## iii. Table of contents

- A. The inverse symplectic pairing
- B. The canonical one-form and its pullback
- C. Pairing in real coordinates

## iv. References

The identification with the continuous dual uses `Mathlib.Analysis.InnerProductSpace.Dual`.
-/

@[expose] public section
open InnerProductSpace ContinuousLinearMap
open scoped ContDiff
namespace CanonicalForm
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)

/-!

## A. The inverse symplectic pairing

-/

/-- The inverse symplectic pairing sends a covector to its Hamiltonian velocity. -/
noncomputable def symplecticSharp (d : ℕ) :
    (Phase(d) →L[ℝ] ℝ) →L[ℝ] Phase(d) :=
  let A := EuclideanSpace ℝ (Fin d)
  let R : (A →L[ℝ] ℝ) →L[ℝ] A :=
    (toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun i => R.comp ((compL ℝ A (A × A) ℝ).flip i)
  (-(L (inr ℝ A A))).prod (L (inl ℝ A A))

/-- The symplectic pairing with the associated vector evaluates the covector. -/
lemma symplecticSharp_pair (a : Phase(d) →L[ℝ] ℝ) (v : Phase(d)) :
    ⟪(symplecticSharp d a).2, v.1⟫_ℝ - ⟪(symplecticSharp d a).1, v.2⟫_ℝ = a v := by
  show ⟪(toDual ℝ Coord(d)).symm (a.comp (inl ℝ Coord(d) Coord(d))), v.1⟫_ℝ -
    ⟪-((toDual ℝ Coord(d)).symm (a.comp (inr ℝ Coord(d) Coord(d)))), v.2⟫_ℝ = _
  rw [inner_neg_left, sub_neg_eq_add, toDual_symm_apply, toDual_symm_apply,
    comp_apply, comp_apply, ← map_add]
  simp

/-- The induced pairing of covectors is antisymmetric. -/
lemma symplecticSharp_skew (a b : Phase(d) →L[ℝ] ℝ) :


    a (symplecticSharp d b) = -b (symplecticSharp d a) := by
  rw [← symplecticSharp_pair a, ← symplecticSharp_pair b, neg_sub,
    real_inner_comm (symplecticSharp d a).2, real_inner_comm (symplecticSharp d a).1]

/-!

## B. The canonical one-form and its pullback

-/

/-- The canonical one-form in momentum-position order. -/
noncomputable def liouvilleForm : Phase(d) →L[ℝ] Phase(d) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Phase(d) Coord(d) ℝ).flip
    (ContinuousLinearMap.snd ℝ _ _)).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ _ _))

section Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → Phase(d))

/-- Pull back the canonical one-form along a parametrisation. -/
noncomputable def pullForm (z : E) : E →L[ℝ] ℝ :=
  (liouvilleForm (f z)).comp (fderiv ℝ f z)

/-- Pulling back the canonical one-form along a smooth map gives a smooth one-form. -/
lemma smooth_pullForm {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (pullForm f) z :=
  (liouvilleForm.contDiff.contDiffAt.comp z hf).clm_comp (hf.fderiv_right (by simp))

/-- In the alternating derivative the second derivatives of the map cancel. -/
lemma skew_pullForm {z : E} (hf : ContDiffAt ℝ ∞ f z) (v w : E) :
    fderiv ℝ (pullForm f) z v w - fderiv ℝ (pullForm f) z w v =
      liouvilleForm (fderiv ℝ f z v) (fderiv ℝ f z w) -
        liouvilleForm (fderiv ℝ f z w) (fderiv ℝ f z v) := by
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have h := (liouvilleForm.hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (h₂.differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (pullForm f) z = _ from h.fderiv]
  simp [hf.isSymmSndFDerivAt (by simp) v w]

end Pullback

/-!

## C. Pairing in real coordinates

-/

/-- The dot product as a continuous bilinear map on real coordinate vectors. -/
noncomputable def pairing : Times →L[ℝ] Times →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).toContinuousBilinearMap

/-- In coordinates the pairing is the sum of componentwise products. -/
lemma pairing_apply (v w : Times) : pairing v w = ∑ i, v i * w i := rfl

/-- Interchanging two coordinate vectors preserves their dot product. -/
lemma pairing_comm (v w : Times) : pairing v w = pairing w v :=
  dotProduct_comm v w

/-- Pairing with the unit vector in direction `i` extracts coordinate `i`. -/
lemma pairing_single (v : Times) (i : Fin d) : pairing (Pi.single i 1) v = v i :=
  single_one_dotProduct i v

/-- A linear functional is the dot product with its values on the coordinate vectors. -/
lemma pairing_coords (f : Times →L[ℝ] ℝ) (w : Times) :
    pairing (fun i => f (Pi.single i 1)) w = f w := by
  have he : w = ∑ i, w i • (Pi.single i 1 : Times) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [he]
  simp [pairing_apply, mul_comm]

end CanonicalForm
