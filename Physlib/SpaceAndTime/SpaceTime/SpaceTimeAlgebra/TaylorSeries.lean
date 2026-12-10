/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.Basic
/-!

# Taylor series of functions on spacetime

## i. Overview

The Taylor series of a complex-valued function `f` on spacetime at a point `x₀` is the element of
the spacetime algebra whose base-point derivative values are the iterated derivatives of `f` at
`x₀`. For smooth `f` it is additive and `ℂ`-homogeneous in `f`, and it takes the derivative of `f`
along a direction to the formal partial derivative of the series along the same direction. It
also sends constant functions to constant series and products of smooth functions to products of
series.

## ii. Key results

- `SpaceTimeAlgebra.taylorSeries` : the Taylor series of a function at a point.
- `SpaceTimeAlgebra.constantCoeff_iteratedPDeriv_taylorSeries` : derivative values of `f` at `x₀`.
- `SpaceTimeAlgebra.taylorSeries_deriv` : derivatives become formal partial derivatives.
- `SpaceTimeAlgebra.taylorSeries_mul` : the Taylor series of a product is the product of the
  Taylor series.

## iii. Table of contents

- A. The Taylor series of a function
- B. Taylor series of derivatives
- C. Taylor series of constants and products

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

/-- The Taylor series of a difference of smooth functions is the difference of their Taylor
  series. -/
lemma taylorSeries_sub (x₀ : SpaceTime) {f g : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    taylorSeries x₀ (fun x => f x - g x) = taylorSeries x₀ f - taylorSeries x₀ g := by
  have hneg : taylorSeries x₀ (-g) = -taylorSeries x₀ g := by
    simpa [neg_one_smul] using taylorSeries_const_smul x₀ (-1) hg
  have hng : ContDiff ℝ ∞ (-g) := hg.neg
  have hfun : (fun x => f x - g x) = f + -g := by
    ext x
    simp [sub_eq_add_neg]
  rw [hfun, taylorSeries_add x₀ hf hng, hneg, sub_eq_add_neg]

/-- The Taylor series of a finite sum of smooth functions is the sum of their Taylor series. -/
lemma taylorSeries_sum {ι : Type*} (x₀ : SpaceTime) (t : Finset ι) {f : ι → SpaceTime → ℂ}
    (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i)) :
    taylorSeries x₀ (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, taylorSeries x₀ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact taylorSeries_zero x₀
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hfun, taylorSeries_add x₀ hfa hfs, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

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
  have hderiv (μ : Fin 1 ⊕ Fin 3) : ∂_ μ (fun _ : SpaceTime => c) = 0 :=
    funext fun x => SpaceTime.deriv_const c μ x
  rw [eq_C_of_pderiv_eq_zero (f := taylorSeries x₀ fun _ => c) fun μ => by
    rw [← taylorSeries_deriv x₀ μ contDiff_const, hderiv, taylorSeries_zero]]
  exact congrArg C (by simpa using constantCoeff_iteratedPDeriv_taylorSeries x₀ (fun _ => c) 0)

/-- The Taylor series of the constant function `1` is `1`. -/
@[simp]
lemma taylorSeries_one (x₀ : SpaceTime) :
    taylorSeries x₀ (1 : SpaceTime → ℂ) = 1 :=
  (taylorSeries_const x₀ 1).trans (map_one _)

/-- The Taylor series of a product of smooth functions is the product of their Taylor series. -/
lemma taylorSeries_mul (x₀ : SpaceTime) {f g : SpaceTime → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    taylorSeries x₀ (fun x => f x * g x) = taylorSeries x₀ f * taylorSeries x₀ g := by
  refine ext_of_constantCoeff_iteratedPDeriv fun s => ?_
  rw [constantCoeff_iteratedPDeriv_taylorSeries, SpaceTime.iteratedDeriv_mul s hf hg,
    constantCoeff_iteratedPDeriv_mul]
  have hsum : ∀ (m : Multiset (SpaceTime → ℂ)), m.sum x₀ = (m.map fun h => h x₀).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons h t ih => simp [ih]
  rw [hsum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  simp [constantCoeff_iteratedPDeriv_taylorSeries]

end SpaceTimeAlgebra
