/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.Matrix
public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.TaylorSeries
/-!
# Taylor series of matrix-valued functions on spacetime

Taking Taylor series entrywise sends a smooth matrix-valued function to a matrix of jets.

## i. Overview

Each entry of a matrix-valued function on spacetime has a scalar Taylor series at `x₀`.
Taking a matrix entry is a continuous linear map, so it commutes with iterated derivatives
of smooth functions. The Taylor data of the resulting matrix of jets are therefore the
iterated derivatives of the original function at `x₀`.

For smooth functions this construction preserves matrix multiplication, since each entry
of a product is a finite sum of products of entries. It also turns spacetime derivatives
into entrywise formal partial derivatives.

## ii. Key results

- `SpaceTimeAlgebra.taylorSeriesMatrix` : the entrywise Taylor series at a spacetime point.
- `SpaceTimeAlgebra.taylorSeriesMatrix_eq_taylorMatrix` : reconstruction from the iterated
  derivatives of a smooth matrix-valued function at the base point.
- `SpaceTimeAlgebra.taylorSeriesMatrix_mul` : Taylor series preserve matrix multiplication.
- `SpaceTimeAlgebra.taylorSeriesMatrix_deriv` : derivatives become formal partial derivatives.

## iii. Table of contents

- A. Definition and Taylor data
- B. Algebraic and differential properties

## iv. References

* None.

-/

@[expose] public section

namespace SpaceTimeAlgebra

open MvPowerSeries SpaceTime
open scoped ContDiff Matrix.Norms.Operator

variable {κ : Type}

/-!

## A. Definition and Taylor data

-/

/-- The entrywise Taylor series at `x₀` of a matrix-valued function on spacetime. -/
noncomputable def taylorSeriesMatrix (x₀ : SpaceTime) (f : SpaceTime → Matrix κ κ ℂ) :
    Matrix κ κ SpaceTimeAlgebra :=
  Matrix.of fun i j => taylorSeries x₀ fun x => f x i j

@[simp]
lemma taylorSeriesMatrix_apply (x₀ : SpaceTime) (f : SpaceTime → Matrix κ κ ℂ) (i j : κ) :
    taylorSeriesMatrix x₀ f i j = taylorSeries x₀ fun x => f x i j := rfl

/-- Evaluating the entrywise Taylor series at the base point recovers the original matrix. -/
lemma mapMatrix_constantCoeff_taylorSeriesMatrix [Fintype κ] [DecidableEq κ] (x₀ : SpaceTime)
    (f : SpaceTime → Matrix κ κ ℂ) :
    (constantCoeff : SpaceTimeAlgebra →+* ℂ).mapMatrix (taylorSeriesMatrix x₀ f) = f x₀ := by
  ext i j
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using
    constantCoeff_iteratedPDeriv_taylorSeries x₀ (fun x => f x i j) 0

variable [Fintype κ]

/-- The Taylor data of a smooth matrix-valued function are its iterated derivatives at `x₀`. -/
lemma derivValueMatrix_taylorSeriesMatrix (x₀ : SpaceTime) (s : Multiset (Fin 1 ⊕ Fin 3))
    {f : SpaceTime → Matrix κ κ ℂ} (hf : ContDiff ℝ ∞ f) :
    derivValueMatrix s (taylorSeriesMatrix x₀ f) = iteratedDeriv s f x₀ := by
  ext i j
  rw [derivValueMatrix, Matrix.map_apply, taylorSeriesMatrix_apply,
    constantCoeff_iteratedPDeriv_taylorSeries]
  exact congrFun
    (iteratedDeriv_clm_comp s (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap hf) x₀

/-- The entrywise Taylor series of a smooth matrix-valued function is the matrix of jets whose
  Taylor data are the iterated derivatives of the function at the base point. -/
lemma taylorSeriesMatrix_eq_taylorMatrix (x₀ : SpaceTime) {f : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) :
    taylorSeriesMatrix x₀ f = taylorMatrix fun s => iteratedDeriv s f x₀ :=
  matrix_ext_of_derivValueMatrix fun s => by
    rw [derivValueMatrix_taylorSeriesMatrix x₀ s hf, derivValueMatrix,
      map_constantCoeff_iteratedPDeriv_taylorMatrix]

/-!

## B. Algebraic and differential properties

-/

/-- The Taylor series of a constant matrix-valued function is a matrix of constant series. -/
@[simp]
lemma taylorSeriesMatrix_const [DecidableEq κ] (x₀ : SpaceTime) (M : Matrix κ κ ℂ) :
    taylorSeriesMatrix x₀ (fun _ => M) = (C : ℂ →+* SpaceTimeAlgebra).mapMatrix M := by
  ext i j : 1
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The Taylor series of the constant identity matrix is the identity matrix. -/
@[simp]
lemma taylorSeriesMatrix_one [DecidableEq κ] (x₀ : SpaceTime) :
    taylorSeriesMatrix x₀ (1 : SpaceTime → Matrix κ κ ℂ) = 1 :=
  (taylorSeriesMatrix_const x₀ 1).trans (map_one _)

/-- Taking Taylor series entrywise preserves sums of smooth matrix-valued functions. -/
@[to_fun]
lemma taylorSeriesMatrix_add (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (f + g) = taylorSeriesMatrix x₀ f + taylorSeriesMatrix x₀ g := by
  ext i j : 1
  exact taylorSeries_add x₀
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hf)
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hg)

/-- Taking Taylor series entrywise preserves differences of smooth matrix-valued functions. -/
@[to_fun]
lemma taylorSeriesMatrix_sub (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (f - g) = taylorSeriesMatrix x₀ f - taylorSeriesMatrix x₀ g := by
  ext i j : 1
  exact taylorSeries_sub x₀
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hf)
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hg)

/-- Taking Taylor series entrywise preserves products of smooth matrix-valued functions. -/
@[to_fun]
lemma taylorSeriesMatrix_mul (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (f * g) = taylorSeriesMatrix x₀ f * taylorSeriesMatrix x₀ g := by
  ext i j : 1
  simp only [taylorSeriesMatrix_apply, Pi.mul_apply, Matrix.mul_apply]
  have hfi (k : κ) : ContDiff ℝ ∞ fun x => f x i k :=
    (Matrix.entryLinearMap ℝ ℂ i k).toContinuousLinearMap.contDiff.comp hf
  have hgj (k : κ) : ContDiff ℝ ∞ fun x => g x k j :=
    (Matrix.entryLinearMap ℝ ℂ k j).toContinuousLinearMap.contDiff.comp hg
  rw [← Finset.sum_fn, taylorSeries_sum x₀ (Finset.univ : Finset κ) fun k _ =>
    (hfi k).mul (hgj k)]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_mul x₀ (hfi k) (hgj k)

/-- A spacetime derivative becomes an entrywise formal partial derivative. -/
lemma taylorSeriesMatrix_deriv (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3)
    {f : SpaceTime → Matrix κ κ ℂ} (hf : ContDiff ℝ ∞ f) :
    taylorSeriesMatrix x₀ (∂_ μ f) = (taylorSeriesMatrix x₀ f).map (pderiv μ) := by
  ext i j : 1
  rw [Matrix.map_apply, taylorSeriesMatrix_apply, taylorSeriesMatrix_apply]
  exact (congrArg (taylorSeries x₀)
    (deriv_clm_comp μ (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
      (hf.differentiable (by simp))).symm).trans
    (taylorSeries_deriv x₀ μ
      ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hf))

end SpaceTimeAlgebra
