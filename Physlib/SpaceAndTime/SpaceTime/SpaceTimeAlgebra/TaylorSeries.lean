/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.Taylor
/-!

# Taylor series of functions on spacetime

## i. Overview

The Taylor series of a complex-valued function `f` on spacetime at a point `x₀` is the element of
the spacetime algebra whose base-point derivative values are the iterated derivatives of `f` at
`x₀`. For smooth `f` it is additive and `ℂ`-homogeneous in `f`, and it takes the derivative of `f`
along a direction to the formal partial derivative of the series along the same direction. It
also sends constant functions to constant series and products of smooth functions to products of
series. Applied entrywise, it sends a matrix-valued function to a matrix of series, whose
base-point Taylor data are the iterated derivatives of the function, and for smooth
matrix-valued functions it preserves sums, differences, products and the identity matrix.

## ii. Key results

- `SpaceTimeAlgebra.taylorSeries` : the Taylor series of a function at a point.
- `SpaceTimeAlgebra.constantCoeff_iteratedPDeriv_taylorSeries` : derivative values of `f` at `x₀`.
- `SpaceTimeAlgebra.taylorSeries_deriv` : derivatives become formal partial derivatives.
- `SpaceTimeAlgebra.taylorSeries_mul` : the Taylor series of a product is the product of the
  Taylor series.
- `SpaceTimeAlgebra.taylorSeriesMatrix` : the entrywise Taylor series of a matrix-valued function.
- `SpaceTimeAlgebra.taylorSeriesMatrix_eq_taylorMatrix` : for smooth `f`, it is the matrix of
  jets with the iterated derivatives of `f` at `x₀` as Taylor data.
- `SpaceTimeAlgebra.taylorSeriesMatrix_mul` : the entrywise Taylor series of a product of smooth
  matrix-valued functions is the product of their entrywise Taylor series.
- `SpaceTimeAlgebra.taylorSeriesMatrix_deriv` : derivatives of matrix-valued functions become
  entrywise formal partial derivatives.

## iii. Table of contents

- A. The Taylor series of a function
- B. Taylor series of derivatives
- C. Taylor series of constants and products
- D. Taylor series of matrix-valued functions
  - D.1. Definition and Taylor data
  - D.2. Algebraic and differential properties

## iv. References

* None.
-/

@[expose] public section

namespace SpaceTimeAlgebra

open MvPowerSeries SpaceTime

open scoped ContDiff

/-!

## A. The Taylor series of a function

The iterated derivatives `iteratedDeriv s f` of a function are indexed by multisets of directions,
like the iterated formal partial derivatives of a series. The Taylor series of `f` at `x₀` is the
series `ofDerivValues` built from their values at `x₀`, so that its coefficient of `x^s` is
`(∂^s f)(x₀)` divided by `s!` and the base point of the spacetime algebra is identified with `x₀`.
For smooth functions, iterated derivatives distribute over sums and scalar multiples, and so does
the Taylor series.

-/

/-- The Taylor series at `x₀` of a complex-valued function on spacetime. -/
noncomputable def taylorSeries (x₀ : SpaceTime) (f : SpaceTime → ℂ) : SpaceTimeAlgebra :=
  ofDerivValues fun s => iteratedDeriv s f x₀

lemma coeff_taylorSeries (x₀ : SpaceTime) (f : SpaceTime → ℂ) (m : (Fin 1 ⊕ Fin 3) →₀ ℕ) :
    coeff m (taylorSeries x₀ f) =
      ((∏ ν, (m ν).factorial : ℕ) : ℂ)⁻¹ * iteratedDeriv (Finsupp.toMultiset m) f x₀ :=
  rfl

/-- The base-point derivative values of `taylorSeries x₀ f` are the derivatives of `f` at `x₀`. -/
lemma constantCoeff_iteratedPDeriv_taylorSeries (x₀ : SpaceTime) (f : SpaceTime → ℂ)
    (s : Multiset (Fin 1 ⊕ Fin 3)) :
    constantCoeff (iteratedPDeriv s (taylorSeries x₀ f)) = iteratedDeriv s f x₀ :=
  constantCoeff_iteratedPDeriv_ofDerivValues _ s

TODO "Prove Borel's lemma for spacetime, showing that every formal complex series is the Taylor
  series at any chosen point of a smooth complex-valued function on real spacetime."

lemma taylorSeries_add (x₀ : SpaceTime) {f g : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    taylorSeries x₀ (f + g) = taylorSeries x₀ f + taylorSeries x₀ g := by
  simp only [taylorSeries, ← derivValuesEquiv_symm_apply, iteratedDeriv_add _ hf hg,
    Pi.add_apply, ← map_add]
  rfl

lemma taylorSeries_const_smul (x₀ : SpaceTime) (c : ℂ) {f : SpaceTime → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    taylorSeries x₀ (c • f) = c • taylorSeries x₀ f := by
  simp only [taylorSeries, ← derivValuesEquiv_symm_apply, iteratedDeriv_const_smul _ c hf,
    Pi.smul_apply, ← map_smul]
  rfl

/-- The Taylor series of the zero function is zero. -/
@[simp]
lemma taylorSeries_zero (x₀ : SpaceTime) :
    taylorSeries x₀ (0 : SpaceTime → ℂ) = 0 := by
  simpa only [zero_smul] using taylorSeries_const_smul x₀ (0 : ℂ) (contDiff_const (c := (0 : ℂ)))

/-- The Taylor series of the negation of a smooth function is the negation of its Taylor
  series. -/
@[to_fun]
lemma taylorSeries_neg (x₀ : SpaceTime) {f : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f) :
    taylorSeries x₀ (-f) = -taylorSeries x₀ f := by
  simpa [neg_one_smul] using taylorSeries_const_smul x₀ (-1) hf

/-- The Taylor series of a difference of smooth functions is the difference of their Taylor
  series. -/
@[to_fun]
lemma taylorSeries_sub (x₀ : SpaceTime) {f g : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    taylorSeries x₀ (f - g) = taylorSeries x₀ f - taylorSeries x₀ g := by
  rw [sub_eq_add_neg, taylorSeries_add x₀ hf (g := -g) hg.neg, taylorSeries_neg x₀ hg,
    sub_eq_add_neg]

/-- The Taylor series of a finite sum of smooth functions is the sum of their Taylor series. -/
@[to_fun]
lemma taylorSeries_sum {ι : Type*} (x₀ : SpaceTime) (t : Finset ι) {f : ι → SpaceTime → ℂ}
    (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i)) :
    taylorSeries x₀ (∑ i ∈ t, f i) = ∑ i ∈ t, taylorSeries x₀ (f i) := by
  induction t using Finset.cons_induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact taylorSeries_zero x₀
  | cons a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
      simpa only [← Finset.sum_fn] using
        ContDiff.sum fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, taylorSeries_add x₀ hfa hfs,
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

/-!

## B. Taylor series of derivatives

Applying `∂^s` after `∂_μ` is the same as applying `∂^(μ ::ₘ s)`, both for smooth functions and
for series. Hence the Taylor series of `∂_μ f` and the formal partial derivative `pderiv μ` of the
Taylor series of `f` have the same base-point derivative values, namely `(∂^(μ ::ₘ s) f)(x₀)` at
each `s`. A series is determined by its base-point derivative values, so the two are equal.

-/

/-- The Taylor series of a derivative is the formal partial derivative of the Taylor series. -/
lemma taylorSeries_deriv (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) {f : SpaceTime → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    taylorSeries x₀ (∂_ μ f) = pderiv μ (taylorSeries x₀ f) :=
  ext_of_constantCoeff_iteratedPDeriv fun s => by
    rw [constantCoeff_iteratedPDeriv_taylorSeries, ← iteratedPDeriv_cons,
      constantCoeff_iteratedPDeriv_taylorSeries, iteratedDeriv_cons μ s hf]

/-!

## C. Taylor series of constants and products

A constant function has vanishing derivatives, so its Taylor series has vanishing formal partial
derivatives and is the constant series with the same base-point value. For a product of smooth
functions, the Leibniz rule `SpaceTime.iteratedDeriv_mul` for iterated derivatives matches the
Leibniz rule `iteratedPDeriv_mul` for series, so the Taylor series of `f g` and the product of the
Taylor series have the same base-point derivative values. Together with additivity, this makes the
Taylor series a ring homomorphism on smooth functions.

-/

/-- The Taylor series of a constant function is the constant series. -/
@[simp]
lemma taylorSeries_const (x₀ : SpaceTime) (c : ℂ) :
    taylorSeries x₀ (fun _ => c) = C c := by
  rw [eq_C_of_pderiv_eq_zero (f := taylorSeries x₀ fun _ => c) fun μ => by
    rw [← taylorSeries_deriv x₀ μ contDiff_const, SpaceTime.deriv_const, taylorSeries_zero]]
  exact congrArg C (by simpa using constantCoeff_iteratedPDeriv_taylorSeries x₀ (fun _ => c) 0)

/-- The Taylor series of the constant function `1` is `1`. -/
@[simp]
lemma taylorSeries_one (x₀ : SpaceTime) :
    taylorSeries x₀ (1 : SpaceTime → ℂ) = 1 :=
  (taylorSeries_const x₀ 1).trans (map_one _)

/-- The Taylor series of a product of smooth functions is the product of their Taylor series. -/
@[to_fun]
lemma taylorSeries_mul (x₀ : SpaceTime) {f g : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    taylorSeries x₀ (f * g) = taylorSeries x₀ f * taylorSeries x₀ g := by
  refine ext_of_constantCoeff_iteratedPDeriv fun s => ?_
  rw [constantCoeff_iteratedPDeriv_taylorSeries, SpaceTime.iteratedDeriv_mul s hf hg,
    constantCoeff_iteratedPDeriv_mul, Pi.multiset_sum_apply, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  simp [constantCoeff_iteratedPDeriv_taylorSeries]

/-!

## D. Taylor series of matrix-valued functions

Applying `taylorSeries x₀` to each entry of a matrix-valued function gives a matrix of series.
Taking an entry is a continuous linear map, so by `SpaceTime.iteratedDeriv_clm_comp` it commutes
with iterated derivatives of smooth functions. The base-point Taylor data of the matrix of series
are therefore the iterated derivatives of the function, and the scalar results of sections A to C
carry over entrywise, a matrix product being a finite sum of products of entries.

-/

section Matrix

open scoped Matrix.Norms.Operator

variable {κ : Type}

/-!

### D.1. Definition and Taylor data

-/

/-- The entrywise Taylor series at `x₀` of a matrix-valued function on spacetime. -/
noncomputable def taylorSeriesMatrix (x₀ : SpaceTime) (f : SpaceTime → Matrix κ κ ℂ) :
    Matrix κ κ SpaceTimeAlgebra :=
  Matrix.of fun i j => taylorSeries x₀ fun x => f x i j

@[simp]
lemma taylorSeriesMatrix_apply (x₀ : SpaceTime) (f : SpaceTime → Matrix κ κ ℂ) (i j : κ) :
    taylorSeriesMatrix x₀ f i j = taylorSeries x₀ fun x => f x i j := rfl

/-- Evaluating the entrywise Taylor series of a matrix-valued function at the base point
  recovers its value at that point. -/
lemma mapMatrix_constantCoeff_taylorSeriesMatrix [Fintype κ] [DecidableEq κ] (x₀ : SpaceTime)
    (f : SpaceTime → Matrix κ κ ℂ) :
    (constantCoeff : SpaceTimeAlgebra →+* ℂ).mapMatrix (taylorSeriesMatrix x₀ f) = f x₀ := by
  ext i j
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using
    constantCoeff_iteratedPDeriv_taylorSeries x₀ (fun x => f x i j) 0

variable [Fintype κ]

/-- Taking the `(i, j)` entry of a complex matrix, as a continuous real-linear map. -/
private noncomputable abbrev entryCLM (i j : κ) : Matrix κ κ ℂ →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

private lemma contDiff_entry {f : SpaceTime → Matrix κ κ ℂ} (hf : ContDiff ℝ ∞ f) (i j : κ) :
    ContDiff ℝ ∞ fun x => f x i j :=
  (entryCLM i j).contDiff.comp hf

/-- The base-point Taylor data of the entrywise Taylor series of a smooth matrix-valued function
  are its iterated derivatives at that point. -/
lemma derivValueMatrix_taylorSeriesMatrix (x₀ : SpaceTime) (s : Multiset (Fin 1 ⊕ Fin 3))
    {f : SpaceTime → Matrix κ κ ℂ} (hf : ContDiff ℝ ∞ f) :
    derivValueMatrix s (taylorSeriesMatrix x₀ f) = iteratedDeriv s f x₀ := by
  ext i j
  rw [derivValueMatrix, Matrix.map_apply, taylorSeriesMatrix_apply,
    constantCoeff_iteratedPDeriv_taylorSeries]
  exact congrFun (iteratedDeriv_clm_comp s (entryCLM i j) hf) x₀

/-- The entrywise Taylor series of a smooth matrix-valued function is the matrix of jets whose
  Taylor data are the iterated derivatives of the function at the base point. -/
lemma taylorSeriesMatrix_eq_taylorMatrix (x₀ : SpaceTime) {f : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) :
    taylorSeriesMatrix x₀ f = taylorMatrix fun s => iteratedDeriv s f x₀ :=
  matrix_ext_of_derivValueMatrix fun s => by
    rw [derivValueMatrix_taylorSeriesMatrix x₀ s hf, derivValueMatrix,
      map_constantCoeff_iteratedPDeriv_taylorMatrix]

/-!

### D.2. Algebraic and differential properties

-/

/-- The entrywise Taylor series of a constant matrix-valued function is the constant matrix of
  series. -/
@[simp]
lemma taylorSeriesMatrix_const [DecidableEq κ] (x₀ : SpaceTime) (M : Matrix κ κ ℂ) :
    taylorSeriesMatrix x₀ (fun _ => M) = (C : ℂ →+* SpaceTimeAlgebra).mapMatrix M := by
  ext i j : 1
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The entrywise Taylor series of the constant identity matrix is the identity matrix. -/
lemma taylorSeriesMatrix_one [DecidableEq κ] (x₀ : SpaceTime) :
    taylorSeriesMatrix x₀ (fun _ => (1 : Matrix κ κ ℂ)) = 1 := by
  rw [taylorSeriesMatrix_const, map_one]

/-- The entrywise Taylor series of a sum of smooth matrix-valued functions is the sum of their
  entrywise Taylor series. -/
lemma taylorSeriesMatrix_add (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (fun x => f x + g x) =
      taylorSeriesMatrix x₀ f + taylorSeriesMatrix x₀ g := by
  ext i j : 1
  exact taylorSeries_add x₀ (contDiff_entry hf i j) (contDiff_entry hg i j)

/-- The entrywise Taylor series of a difference of smooth matrix-valued functions is the
  difference of their entrywise Taylor series. -/
lemma taylorSeriesMatrix_sub (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (fun x => f x - g x) =
      taylorSeriesMatrix x₀ f - taylorSeriesMatrix x₀ g := by
  ext i j : 1
  exact taylorSeries_sub x₀ (contDiff_entry hf i j) (contDiff_entry hg i j)

/-- The entrywise Taylor series of a product of smooth matrix-valued functions is the product of
  their entrywise Taylor series. -/
lemma taylorSeriesMatrix_mul (x₀ : SpaceTime) {f g : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylorSeriesMatrix x₀ (fun x => f x * g x) =
      taylorSeriesMatrix x₀ f * taylorSeriesMatrix x₀ g := by
  ext i j : 1
  simp only [taylorSeriesMatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_fn, taylorSeries_sum x₀ (Finset.univ : Finset κ) fun k _ =>
    (contDiff_entry hf i k).mul (contDiff_entry hg k j)]
  exact Finset.sum_congr rfl fun k _ =>
    taylorSeries_mul x₀ (contDiff_entry hf i k) (contDiff_entry hg k j)

/-- The entrywise Taylor series of a derivative is the entrywise formal partial derivative of the
  entrywise Taylor series. -/
lemma taylorSeriesMatrix_deriv (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3)
    {f : SpaceTime → Matrix κ κ ℂ} (hf : ContDiff ℝ ∞ f) :
    (taylorSeriesMatrix x₀ f).map (pderiv μ) = taylorSeriesMatrix x₀ (∂_ μ f) := by
  ext i j : 1
  rw [Matrix.map_apply, taylorSeriesMatrix_apply, taylorSeriesMatrix_apply,
    ← taylorSeries_deriv x₀ μ (contDiff_entry hf i j)]
  exact congrArg (taylorSeries x₀)
    (deriv_clm_comp μ (entryCLM i j) (hf.differentiable (by simp)))

end Matrix

end SpaceTimeAlgebra
