/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Aesop
public import Mathlib.Tactic.Lemma
/-!

# Lorentz covectors

The real Lorentz covectors `α_μ` in `1 + d` dimensions, as a structure around their components.

## i. Overview

`Lorentz.CoVector d` is a one-field structure around the components `Fin 1 ⊕ Fin d → ℝ` of a
covector with a lower index, so that a covector is not a vector (`Lorentz.Vector d`). It is a real
vector space, a normed space and an inner product space through its components (A). Its standard
basis is labelled by `Fin 1 ⊕ Fin d` (B).

## ii. Key results

- `Lorentz.CoVector` : a real Lorentz covector, a structure around its components.
- `Lorentz.CoVector.basis` : the standard basis.

## iii. Table of contents

- A. The vector space
- B. The basis

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

open Module
open Matrix
open MatrixGroups
open Complex
open TensorProduct

noncomputable section

namespace Lorentz

/-!

## A. The vector space

-/

/-- Real covariant Lorentz vector. -/
structure CoVector (d : ℕ := 3) where
  /-- The components of the covector. -/
  val : Fin 1 ⊕ Fin d → ℝ

namespace CoVector

instance {d} : CoeFun (CoVector d) (fun _ => Fin 1 ⊕ Fin d → ℝ) where
  coe := val

@[ext]
lemma eq_of_apply_eq {d : ℕ} {v w : CoVector d} (h : ∀ i, v i = w i) : v = w := by
  cases v; cases w; congr; exact funext h

/-- The equivalence between `CoVector d` and its components `Fin 1 ⊕ Fin d → ℝ`. -/
def valEquiv (d : ℕ) : CoVector d ≃ (Fin 1 ⊕ Fin d → ℝ) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {d} : AddCommGroup (CoVector d) := (valEquiv d).addCommGroup

instance {d} : Module ℝ (CoVector d) := AddEquiv.module ℝ { valEquiv d with map_add' _ _ := rfl }

/-- The linear equivalence between `CoVector d` and its components `Fin 1 ⊕ Fin d → ℝ`. -/
def valLinearEquiv (d : ℕ) : CoVector d ≃ₗ[ℝ] (Fin 1 ⊕ Fin d → ℝ) :=
  AddEquiv.linearEquiv ℝ { valEquiv d with map_add' _ _ := rfl }

@[simp]
lemma valLinearEquiv_apply {d : ℕ} (v : CoVector d) : valLinearEquiv d v = v.val := rfl

@[simp]
lemma valLinearEquiv_symm_apply {d : ℕ} (f : Fin 1 ⊕ Fin d → ℝ) :
    (valLinearEquiv d).symm f = ⟨f⟩ := rfl

instance {d} : FiniteDimensional ℝ (CoVector d) :=
  (valLinearEquiv d).symm.finiteDimensional

/-- The equivalence between `CoVector d` and `EuclideanSpace ℝ (Fin 1 ⊕ Fin d)`. -/
def equivEuclid (d : ℕ) :
    CoVector d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin d) :=
  (valLinearEquiv d).trans (WithLp.linearEquiv _ _ _).symm

instance (d : ℕ) : Norm (CoVector d) where
  norm := fun v => ‖equivEuclid d v‖

lemma norm_eq_equivEuclid (d : ℕ) (v : CoVector d) :
    ‖v‖ = ‖equivEuclid d v‖ := rfl

instance isNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (CoVector d) where
  dist_self x := by simp [norm_eq_equivEuclid]
  dist_comm x y := by
    simpa [norm_eq_equivEuclid, ← dist_eq_norm_neg_add] using
      dist_comm (equivEuclid d x) (equivEuclid d y)
  dist_triangle x y z := by
    simpa [norm_eq_equivEuclid, ← dist_eq_norm_neg_add] using dist_triangle
      ((equivEuclid d) x) ((equivEuclid d) y) ((equivEuclid d) z)
  eq_of_dist_eq_zero {x y} := by
    simp only [norm_eq_equivEuclid, map_add]
    intro h
    apply (equivEuclid d).injective
    simp at h
    rw [← neg_add_eq_zero, h]

instance isNormedSpace (d : ℕ) : NormedSpace ℝ (CoVector d) where
  norm_smul_le c v := by
    simp only [norm_eq_equivEuclid, map_smul]
    exact norm_smul_le c (equivEuclid d v)

open InnerProductSpace

instance (d : ℕ) : Inner ℝ (CoVector d) where
  inner := fun v w => ⟪equivEuclid d v, equivEuclid d w⟫_ℝ

lemma inner_eq_equivEuclid (d : ℕ) (v w : CoVector d) :
    ⟪v, w⟫_ℝ = ⟪equivEuclid d v, equivEuclid d w⟫_ℝ := rfl

/-- The Euclidean inner product structure on `CoVector`. -/
instance innerProductSpace (d : ℕ) : InnerProductSpace ℝ (CoVector d) where
  norm_sq_eq_re_inner v := by
    simp only [inner_eq_equivEuclid, norm_eq_equivEuclid]
    exact InnerProductSpace.norm_sq_eq_re_inner (equivEuclid d v)
  conj_inner_symm x y := by
    simp only [inner_eq_equivEuclid]
    exact InnerProductSpace.conj_inner_symm (equivEuclid d x) (equivEuclid d y)
  add_left x y z := by
    simp only [inner_eq_equivEuclid, map_add]
    exact InnerProductSpace.add_left (equivEuclid d x) (equivEuclid d y) (equivEuclid d z)
  smul_left x y r := by
    simp only [inner_eq_equivEuclid, map_smul]
    exact InnerProductSpace.smul_left (equivEuclid d x) (equivEuclid d y) r

/-- The instance of a `ChartedSpace` on `CoVector d`. -/
instance : ChartedSpace (CoVector d) (CoVector d) := chartedSpaceSelf (CoVector d)

@[simp]
lemma apply_smul {d : ℕ} (c : ℝ) (v : CoVector d) (i : Fin 1 ⊕ Fin d) :
    (c • v) i = c * v i := rfl

@[simp]
lemma apply_add {d : ℕ} (v w : CoVector d) (i : Fin 1 ⊕ Fin d) :
    (v + w) i = v i + w i := rfl

@[simp]
lemma apply_sub {d : ℕ} (v w : CoVector d) (i : Fin 1 ⊕ Fin d) :
    (v - w) i = v i - w i := by rfl

@[simp]
lemma apply_sum {d : ℕ} {ι : Type} [Fintype ι] (f : ι → CoVector d) (i : Fin 1 ⊕ Fin d) :
    (∑ j, f j) i = ∑ j, f j i := by
  change valLinearEquiv d (∑ j, f j) i = _
  rw [map_sum, Finset.sum_apply]
  rfl

@[simp]
lemma neg_apply {d : ℕ} (v : CoVector d) (i : Fin 1 ⊕ Fin d) :
    (-v) i = - v i := rfl

@[simp]
lemma zero_apply {d : ℕ} (i : Fin 1 ⊕ Fin d) :
    (0 : CoVector d) i = 0 := rfl

/-!

## B. The basis

-/

/-- The basis on `CoVector d` indexed by `Fin 1 ⊕ Fin d`. -/
def basis {d : ℕ} : Basis (Fin 1 ⊕ Fin d) ℝ (CoVector d) :=
  (Pi.basisFun ℝ _).map (valLinearEquiv d).symm

@[simp]
lemma basis_apply {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    basis μ ν = if μ = ν then 1 else 0 := by
  simp [basis, Pi.single_apply, eq_comm]

lemma basis_repr_apply {d : ℕ} (p : CoVector d) (μ : Fin 1 ⊕ Fin d) :
    basis.repr p μ = p μ := by
  simp [basis]

lemma map_apply_eq_basis_mulVec {d : ℕ} (f : CoVector d →ₗ[ℝ] CoVector d) (p : CoVector d) :
    (f p) = (LinearMap.toMatrix basis basis) f *ᵥ p := by
  exact Eq.symm (LinearMap.toMatrix_mulVec_repr basis basis f p)

end CoVector

end Lorentz
