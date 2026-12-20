/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.Mathematics.ForMathlib.Cutoff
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
series. By Borel's lemma, every formal series in `SpaceTimeAlgebra` arises as the Taylor series at
`x₀` of a smooth, compactly supported complex-valued function on spacetime.

## ii. Key results

- `SpaceTimeAlgebra.taylorSeries` : the Taylor series of a function at a point.
- `SpaceTimeAlgebra.constantCoeff_iteratedPDeriv_taylorSeries` : derivative values of `f` at `x₀`.
- `SpaceTimeAlgebra.taylorSeries_eq_of_eventuallyEq` : Taylor series depend only on the germ at
  `x₀`.
- `SpaceTimeAlgebra.taylorSeries_comp_sub` : shifting a function transports its Taylor series.
- `SpaceTimeAlgebra.taylorSeries_deriv` : derivatives become formal partial derivatives.
- `SpaceTimeAlgebra.taylorSeries_mul` : the Taylor series of a product is the product of the
  Taylor series.
- `SpaceTimeAlgebra.exists_contDiff_tsupport_subset_ball_taylorSeries_eq` : localized Borel's
  lemma on spacetime inside any ball around `x₀`.
- `SpaceTimeAlgebra.exists_contDiff_hasCompactSupport_taylorSeries_eq` : Borel's lemma on
  spacetime with compact support.
- `SpaceTimeAlgebra.exists_contDiff_taylorSeries_eq` : Borel's lemma on spacetime.
- `SpaceTimeAlgebra.taylorSeries_surjective` : surjectivity of the Taylor series map.

## iii. Table of contents

- A. The Taylor series of a function
- B. Taylor series of derivatives
- C. Taylor series of constants and products
- D. Borel's lemma on spacetime
  - D.1. Coordinate monomials and their derivatives
  - D.2. Homogeneous polynomials of a formal series
  - D.3. Cutoff scaling and derivative bounds
  - D.4. Borel's lemma

## iv. References

* None.
-/

@[expose] public section

namespace SpaceTimeAlgebra

open MvPowerSeries SpaceTime Topology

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

/-- Functions that agree on a neighbourhood of `x₀` have the same Taylor series at `x₀`. -/
lemma taylorSeries_eq_of_eventuallyEq (x₀ : SpaceTime) {f g : SpaceTime → ℂ}
    (h : f =ᶠ[nhds x₀] g) :
    taylorSeries x₀ f = taylorSeries x₀ g :=
  ext_of_constantCoeff_iteratedPDeriv fun s => by
    simp only [constantCoeff_iteratedPDeriv_taylorSeries,
      (iteratedDeriv_eventuallyEq s h).self_of_nhds]

/-- Shifting a function by `x₀` transports its Taylor series from `0` to `x₀`. -/
lemma taylorSeries_comp_sub (x₀ : SpaceTime) (f : SpaceTime → ℂ) :
    taylorSeries x₀ (fun x => f (x - x₀)) = taylorSeries 0 f := by
  simp only [taylorSeries, iteratedDeriv_comp_sub, sub_self]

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

## D. Borel's lemma on spacetime

Every formal series `p` in `SpaceTimeAlgebra` is the Taylor series at any chosen spacetime point
`x₀` of a smooth, compactly supported complex-valued function on spacetime. We decompose `p` into
its degree-`k` homogeneous polynomial parts `homPoly p k`, multiply each by a rescaled smooth
cutoff `χ (r_k • x)` supported in the unit ball with `χ = 1` near the origin, and choose the
scales `r_k` large enough that all iterated Fréchet derivatives of order `j < k` are bounded by
`(1 / 2) ^ k`. The resulting series converges in `C^∞` and matches the prescribed derivatives at
the base point.

### D.1. Coordinate monomials and their derivatives

-/

end SpaceTimeAlgebra

namespace SpaceTime

open scoped ContDiff

/-- The coordinate monomial `x ↦ ∏ ν, (x ν) ^ (m ν)` on `SpaceTime d`. -/
def monomial {d : ℕ} (m : (Fin 1 ⊕ Fin d) →₀ ℕ) (x : SpaceTime d) : ℂ :=
  ∏ ν : Fin 1 ⊕ Fin d, (x ν : ℂ) ^ m ν

@[fun_prop]
lemma contDiff_monomial {d : ℕ} (m : (Fin 1 ⊕ Fin d) →₀ ℕ) :
    ContDiff ℝ ∞ (monomial m) := by
  classical
  suffices h : ∀ s : Finset (Fin 1 ⊕ Fin d),
      ContDiff ℝ ∞ (fun x : SpaceTime d => ∏ ν ∈ s, (x ν : ℂ) ^ m ν) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : SpaceTime d => (1 : ℂ))
  | insert a J ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((Complex.ofRealCLM.contDiff.comp (Lorentz.Vector.coord_contDiff a)).pow (m a)).mul ih

lemma monomial_zero {d : ℕ} (m : (Fin 1 ⊕ Fin d) →₀ ℕ) :
    monomial m 0 = if m = 0 then 1 else 0 := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp [monomial]
  · rw [ite_eq_right hm]
    obtain ⟨ν, hν⟩ : ∃ ν, m ν ≠ 0 := by
      by_contra! h
      exact hm (Finsupp.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp [zero_pow hν])

lemma monomial_smul {d : ℕ} (m : (Fin 1 ⊕ Fin d) →₀ ℕ) (r : ℝ) (x : SpaceTime d) :
    monomial m (r • x) = (r : ℂ) ^ (∑ ν, m ν) * monomial m x := by
  simp only [monomial, Lorentz.Vector.apply_smul, Complex.ofReal_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Differentiating `SpaceTime.monomial m` along `μ` brings down the factor `m μ` and decrements
  the `μ`-exponent. -/
lemma deriv_monomial {d : ℕ} (μ : Fin 1 ⊕ Fin d) (m : (Fin 1 ⊕ Fin d) →₀ ℕ) :
    ∂_ μ (monomial m) = (m μ : ℂ) • monomial (m - Finsupp.single μ 1) := by
  classical
  ext x
  let γ : ℝ → SpaceTime d := fun t => x + t • Lorentz.Vector.basis μ
  let C : ℂ := ∏ ν ∈ ({μ}ᶜ : Finset (Fin 1 ⊕ Fin d)), (x ν : ℂ) ^ m ν
  have hγ : HasDerivAt γ (Lorentz.Vector.basis μ) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (Lorentz.Vector.basis μ)).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hf : HasFDerivAt (monomial m) (fderiv ℝ (monomial m) x) (γ 0) :=
    hγ0.symm ▸ ((contDiff_monomial m).differentiable (by simp) x).hasFDerivAt
  have hcomp1 : HasDerivAt (monomial m ∘ γ) (∂_ μ (monomial m) x) 0 := by
    simpa [SpaceTime.deriv_eq] using hf.comp_hasDerivAt (0 : ℝ) hγ
  have hline : monomial m ∘ γ =
      fun t : ℝ => (Complex.ofRealCLM ∘ fun s : ℝ => x μ + s) t ^ m μ * C := by
    ext t
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, monomial,
      Fintype.prod_eq_mul_prod_compl μ]
    congr 1
    · simp [γ]
    · refine Finset.prod_congr rfl fun ν hν => ?_
      have hne : ν ≠ μ := by simpa using hν
      simp [γ, Lorentz.Vector.basis_apply, hne.symm]
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_add (x μ))
  have h2 := (hc.pow (m μ)).mul_const C
  rw [hline] at hcomp1
  rw [hcomp1.unique h2]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, add_zero, Complex.ofReal_one, mul_one,
    Pi.smul_apply, smul_eq_mul, mul_assoc]
  rcases eq_or_ne (m μ) 0 with hm0 | hm0
  · simp [hm0]
  · congr 1
    rw [monomial, Fintype.prod_eq_mul_prod_compl μ]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun ν hν => ?_
      have hne : ν ≠ μ := by simpa using hν
      simp [hne]

/-- At `0`, the iterated derivative `∂^s` of `SpaceTime.monomial m` equals `∏ ν, (m ν)!` when
  `Multiset.toFinsupp s = m`, and `0` otherwise. -/
lemma iteratedDeriv_monomial_zero {d : ℕ} (s : Multiset (Fin 1 ⊕ Fin d))
    (m : (Fin 1 ⊕ Fin d) →₀ ℕ) :
    iteratedDeriv s (monomial m) 0 =
      if Multiset.toFinsupp s = m then ((∏ ν, (m ν).factorial : ℕ) : ℂ) else 0 := by
  classical
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [monomial_zero]
    · simp [monomial_zero, hm, hm.symm]
  | cons μ t ih =>
    rw [iteratedDeriv_cons μ t (contDiff_monomial m), deriv_monomial,
      iteratedDeriv_const_smul t _ (contDiff_monomial _), Pi.smul_apply, smul_eq_mul, ih]
    rcases Nat.eq_zero_or_pos (m μ) with hm0 | hmpos
    · have hne : Multiset.toFinsupp (μ ::ₘ t) ≠ m := fun h => by
        have hμ := congrArg (fun f => f μ) h
        simp [hm0] at hμ
      simp [hm0, ite_eq_right hne]
    · have heq : (Multiset.toFinsupp t = m - Finsupp.single μ 1) ↔
          Multiset.toFinsupp (μ ::ₘ t) = m := by
        simp only [Finsupp.ext_iff, Multiset.toFinsupp_apply, Finsupp.tsub_apply]
        refine ⟨fun h ν => ?_, fun h ν => ?_⟩
        · have hν := h ν
          rcases eq_or_ne ν μ with rfl | hne
          · simp only [Multiset.count_cons_self, Finsupp.single_eq_same] at hν ⊢
            omega
          · simpa [Multiset.count_cons_of_ne hne, hne] using hν
        · have hν := h ν
          rcases eq_or_ne ν μ with rfl | hne
          · simp only [Multiset.count_cons_self, Finsupp.single_eq_same] at hν ⊢
            omega
          · simpa [Multiset.count_cons_of_ne hne, hne] using hν
      simp only [heq]
      split_ifs with h
      · rw [← Nat.cast_mul]
        congr 1
        rw [Fintype.prod_eq_mul_prod_compl μ,
          Fintype.prod_eq_mul_prod_compl μ (fun ν => (m ν).factorial), ← mul_assoc]
        congr 1
        · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.mul_factorial_pred hmpos.ne'
        · refine Finset.prod_congr rfl fun ν hν => ?_
          have hne : ν ≠ μ := by simpa using hν
          simp [hne]
      · simp

end SpaceTime

namespace SpaceTimeAlgebra

open MvPowerSeries SpaceTime Topology

open scoped ContDiff

/-!

### D.2. Homogeneous polynomials of a formal series

-/

/-- The degree-`k` homogeneous polynomial function `SpaceTime → ℂ` extracted from a formal power
series `p : SpaceTimeAlgebra`, obtained by summing `coeff m p * SpaceTime.monomial m x` over all
spacetime multi-indices `m` of total degree `k` (indexed by `Sym (Fin 1 ⊕ Fin 3) k`).

For example, if `p` has formal expansion `c₀ + ∑ μ, c_μ X^μ + ∑ μ ≤ ν, c_{μν} X^μ X^ν + ⋯`, then:
- `homPoly p 0 x = c₀` (the constant term),
- `homPoly p 1 x = ∑ μ, c_μ (x μ : ℂ)` (the linear part),
- `homPoly p 2 x = ∑ μ ≤ ν, c_{μν} (x μ : ℂ) (x ν : ℂ)` (the quadratic part). -/
noncomputable def homPoly (p : SpaceTimeAlgebra) (k : ℕ) (x : SpaceTime) : ℂ :=
  ∑ s : Sym (Fin 1 ⊕ Fin 3) k,
    coeff (Multiset.toFinsupp s.toMultiset) p *
      SpaceTime.monomial (Multiset.toFinsupp s.toMultiset) x

lemma contDiff_homPoly (p : SpaceTimeAlgebra) (k : ℕ) : ContDiff ℝ ∞ (homPoly p k) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (SpaceTime.contDiff_monomial _)

lemma homPoly_smul (p : SpaceTimeAlgebra) (k : ℕ) (r : ℝ) (x : SpaceTime) :
    homPoly p k (r • x) = (r ^ k : ℝ) • homPoly p k x := by
  simp only [homPoly, Complex.real_smul, Complex.ofReal_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hdeg : ∑ ν : Fin 1 ⊕ Fin 3, Multiset.toFinsupp s.toMultiset ν = k :=
    ((Finsupp.sum_fintype _ _ (fun _ => rfl)).symm.trans (Multiset.toFinsupp_sum_eq _)).trans
      s.card_coe
  rw [SpaceTime.monomial_smul, hdeg]
  ring

/-- At `0`, `∂^s (homPoly p k)` equals `(∂^s p)(0)` when `k = s.card` and vanishes otherwise. -/
lemma iteratedDeriv_homPoly_zero (p : SpaceTimeAlgebra) (k : ℕ)
    (s : Multiset (Fin 1 ⊕ Fin 3)) :
    iteratedDeriv s (homPoly p k) 0 =
      if k = s.card then constantCoeff (iteratedPDeriv s p) else 0 := by
  classical
  have hsum := congrFun (iteratedDeriv_sum
    (f := fun t : Sym (Fin 1 ⊕ Fin 3) k =>
      coeff (Multiset.toFinsupp t.toMultiset) p •
        SpaceTime.monomial (Multiset.toFinsupp t.toMultiset))
    s Finset.univ (fun _ _ => contDiff_const.smul (SpaceTime.contDiff_monomial _))) 0
  have hfun : homPoly p k = fun x => ∑ t : Sym (Fin 1 ⊕ Fin 3) k,
      (coeff (Multiset.toFinsupp t.toMultiset) p •
        SpaceTime.monomial (Multiset.toFinsupp t.toMultiset)) x := rfl
  rw [hfun, hsum]
  have hterm : ∀ t : Sym (Fin 1 ⊕ Fin 3) k,
      iteratedDeriv s (coeff (Multiset.toFinsupp t.toMultiset) p •
          SpaceTime.monomial (Multiset.toFinsupp t.toMultiset)) 0 =
        if Multiset.toFinsupp s = Multiset.toFinsupp t.toMultiset then
          coeff (Multiset.toFinsupp t.toMultiset) p *
            ((∏ ν, (Multiset.toFinsupp t.toMultiset ν).factorial : ℕ) : ℂ) else 0 := by
    intro t
    rw [iteratedDeriv_const_smul s _ (SpaceTime.contDiff_monomial _),
      Pi.smul_apply, smul_eq_mul, SpaceTime.iteratedDeriv_monomial_zero]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hk : k = s.card
  · rw [ite_eq_left hk]
    let t₀ : Sym (Fin 1 ⊕ Fin 3) k := ⟨s, hk.symm⟩
    rw [Finset.sum_eq_single t₀
      (fun t _ ht => ite_eq_right fun h =>
        ht (Sym.ext (Multiset.toFinsupp.injective h.symm)))
      (fun h => absurd (Finset.mem_univ t₀) h)]
    simp only [t₀, Sym.coe_mk, ↓reduceIte, constantCoeff_iteratedPDeriv,
      Multiset.toFinsupp_apply, mul_comm]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun t _ => ite_eq_right fun hst => hk ?_
    rw [← t.card_coe, ← Multiset.toFinsupp.injective hst]

/-!

### D.3. Cutoff scaling and derivative bounds

-/

/-- The degree-`k` homogeneous polynomial `homPoly p k` of a formal series `p` localized by
pointwise scalar multiplication with a real cutoff function `χ : SpaceTime → ℝ`, sending
`x ↦ χ x • homPoly p k x`.

For example, when `χ` is a smooth bump function equal to `1` near `0` and supported in the unit
ball `Metric.ball 0 1`, `bumpedHomPoly χ p k` agrees with `homPoly p k` near `0` (so it has the
same Taylor derivatives at `0`) and vanishes outside `Metric.ball 0 1` (so all its derivatives are
uniformly bounded on spacetime). -/
noncomputable def bumpedHomPoly (χ : SpaceTime → ℝ) (p : SpaceTimeAlgebra) (k : ℕ)
    (x : SpaceTime) : ℂ :=
  χ x • homPoly p k x

lemma contDiff_bumpedHomPoly {χ : SpaceTime → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : SpaceTimeAlgebra) (k : ℕ) :
    ContDiff ℝ ∞ (bumpedHomPoly χ p k) :=
  hχ.smul (contDiff_homPoly p k)

lemma iteratedFDeriv_bumpedHomPoly_eq_zero_of_one_le_norm {χ : SpaceTime → ℝ}
    (hsupp : tsupport χ ⊆ Metric.ball (0 : SpaceTime) 1) (p : SpaceTimeAlgebra)
    (k j : ℕ) {z : SpaceTime} (hz : 1 ≤ ‖z‖) :
    iteratedFDeriv ℝ j (bumpedHomPoly χ p k) z = 0 := by
  have hz_not_ball : z ∉ Metric.ball (0 : SpaceTime) 1 := by
    simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hz]
  have hχ0 : χ =ᶠ[nhds z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hz_not_ball (hsupp h)
  have hb0 : bumpedHomPoly χ p k =ᶠ[nhds z] 0 := by
    filter_upwards [hχ0] with y hy
    simp [bumpedHomPoly, hy]
  simpa using (hb0.iteratedFDeriv ℝ j).self_of_nhds

/-- All iterated Fréchet derivatives of `bumpedHomPoly χ p k` of order `j ≤ k` are uniformly
  bounded on spacetime when `χ` is smooth and supported in the unit ball. -/
lemma exists_norm_iteratedFDeriv_bumpedHomPoly_le {χ : SpaceTime → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Metric.ball (0 : SpaceTime) 1) (p : SpaceTimeAlgebra) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ z : SpaceTime,
      ‖iteratedFDeriv ℝ j (bumpedHomPoly χ p k) z‖ ≤ M := by
  have hbound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ z : SpaceTime,
      ‖iteratedFDeriv ℝ j (bumpedHomPoly χ p k) z‖ ≤ B := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : SpaceTime) 1).exists_bound_of_continuousOn
      (((contDiff_bumpedHomPoly hχ p k).continuous_iteratedFDeriv (by simp)).continuousOn)
    refine ⟨max C 0, le_max_right C 0, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hC z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans
        (le_max_left C 0)
    · rw [iteratedFDeriv_bumpedHomPoly_eq_zero_of_one_le_norm hsupp p k j (le_of_not_ge hz),
        norm_zero]
      exact le_max_right C 0
  choose B hB_nonneg hB using hbound
  refine ⟨∑ j ∈ Finset.range (k + 1), B j, Finset.sum_nonneg fun j _ => hB_nonneg j,
    fun j hj z => (hB j z).trans ?_⟩
  exact Finset.single_le_sum (fun i _ => hB_nonneg i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The `k`-th Borel summand `x ↦ χ (r • x) • homPoly p k x`, obtained by rescaling the cutoff
`χ` by `r` before multiplying `homPoly p k`.

When `χ = 1` near `0` and `tsupport χ ⊆ Metric.ball 0 1`, taking a large scale `r ≥ 1` shrinks the
support into `Metric.ball 0 r⁻¹` while leaving `homPoly p k` unchanged on a neighbourhood of `0`,
suppressing all Fréchet derivatives of order `< k` by a factor of at least `r⁻¹`. -/
noncomputable def scaledBumpedHomPoly (χ : SpaceTime → ℝ) (p : SpaceTimeAlgebra)
    (k : ℕ) (r : ℝ) (x : SpaceTime) : ℂ :=
  χ (r • x) • homPoly p k x

lemma contDiff_scaledBumpedHomPoly {χ : SpaceTime → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : SpaceTimeAlgebra) (k : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (scaledBumpedHomPoly χ p k r) :=
  (hχ.comp (contDiff_id.const_smul r)).smul (contDiff_homPoly p k)

lemma scaledBumpedHomPoly_eq_smul_bumpedHomPoly (χ : SpaceTime → ℝ) (p : SpaceTimeAlgebra)
    (k : ℕ) {r : ℝ} (hr : 0 < r) (x : SpaceTime) :
    scaledBumpedHomPoly χ p k r x = (r ^ k)⁻¹ • bumpedHomPoly χ p k (r • x) := by
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
  simp only [scaledBumpedHomPoly, bumpedHomPoly, homPoly_smul, smul_smul]
  congr 1
  field_simp [hrk]

/-- Choosing the scale `r = 2 ^ k * (M + 1)` forces every `j`-th Fréchet derivative of
  `scaledBumpedHomPoly` with `j + 1 ≤ k` to be uniformly bounded by `(1 / 2) ^ k`. -/
lemma norm_iteratedFDeriv_scaledBumpedHomPoly_le {χ : SpaceTime → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : SpaceTimeAlgebra) {k j : ℕ} (hjk : j + 1 ≤ k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ≤ k, ∀ z : SpaceTime, ‖iteratedFDeriv ℝ i (bumpedHomPoly χ p k) z‖ ≤ M)
    (x : SpaceTime) :
    ‖iteratedFDeriv ℝ j (scaledBumpedHomPoly χ p k ((2 : ℝ) ^ k * (M + 1))) x‖ ≤
      (1 / 2 : ℝ) ^ k := by
  set r : ℝ := (2 : ℝ) ^ k * (M + 1)
  have hr1 : 1 ≤ r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hfun : scaledBumpedHomPoly χ p k r =
      fun y => (r ^ k)⁻¹ • bumpedHomPoly χ p k (r • y) :=
    funext (scaledBumpedHomPoly_eq_smul_bumpedHomPoly χ p k hr0)
  have hcomp_smooth : ContDiff ℝ j (fun y : SpaceTime => bumpedHomPoly χ p k (r • y)) :=
    ((contDiff_bumpedHomPoly hχ p k).comp (contDiff_id.const_smul r)).of_le (by simp)
  rw [hfun, iteratedFDeriv_const_smul_apply' hcomp_smooth.contDiffAt,
    iteratedFDeriv_comp_const_smul r ((contDiff_bumpedHomPoly hχ p k).of_le (by simp)),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hr0 k)), abs_of_pos (pow_pos hr0 j), ← mul_assoc]
  have hpow : (r ^ k)⁻¹ * r ^ j ≤ r⁻¹ := by
    rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hr0 k)]
    calc
      r ^ j = r ^ (j + 1) * r⁻¹ := by rw [pow_succ, mul_inv_cancel_right₀ hr0.ne']
      _ ≤ r ^ k * r⁻¹ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 hjk)
          (inv_nonneg.mpr hr0.le)
      _ = r⁻¹ * r ^ k := mul_comm _ _
  have hstep1 : (r ^ k)⁻¹ * r ^ j * ‖iteratedFDeriv ℝ j (bumpedHomPoly χ p k) (r • x)‖ ≤
      r⁻¹ * M :=
    mul_le_mul hpow (hM j (by omega) (r • x)) (norm_nonneg _) (inv_nonneg.mpr hr0.le)
  refine hstep1.trans ?_
  have hM_div : (M + 1)⁻¹ * M ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one (by linarith)]
    linarith
  calc
    r⁻¹ * M = (2 : ℝ)⁻¹ ^ k * ((M + 1)⁻¹ * M) := by
      simp only [r, mul_inv_rev, inv_pow]
      ring
    _ ≤ (2 : ℝ)⁻¹ ^ k * 1 :=
      mul_le_mul_of_nonneg_left hM_div (by positivity)
    _ = (1 / 2 : ℝ) ^ k := by norm_num

/-- Every individual `scaledBumpedHomPoly` with `1 ≤ r` has bounded `j`-th iterated Fréchet
  derivative on all of spacetime. -/
lemma exists_norm_iteratedFDeriv_scaledBumpedHomPoly_le_const {χ : SpaceTime → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Metric.ball (0 : SpaceTime) 1)
    (p : SpaceTimeAlgebra) (k j : ℕ) {r : ℝ} (hr1 : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SpaceTime,
      ‖iteratedFDeriv ℝ j (scaledBumpedHomPoly χ p k r) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : SpaceTime) 1).exists_bound_of_continuousOn
    (((contDiff_scaledBumpedHomPoly hχ p k r).continuous_iteratedFDeriv (by simp)).continuousOn)
  refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact (hC x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left C 0)
  · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
    have hrx : 1 ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr1)]
      nlinarith
    have hnot_ball : r • x ∉ Metric.ball (0 : SpaceTime) 1 := by
      simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hrx]
    have hχ0 : χ =ᶠ[nhds (r • x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hnot_ball (hsupp h)
    have hsc0 : scaledBumpedHomPoly χ p k r =ᶠ[nhds x] 0 := by
      filter_upwards [(continuous_id.const_smul r).continuousAt.preimage_mem_nhds hχ0] with y hy
      have hy0 : χ (r • y) = 0 := hy
      simp [scaledBumpedHomPoly, hy0]
    have hzero : iteratedFDeriv ℝ j (scaledBumpedHomPoly χ p k r) x = 0 := by
      simpa using (hsc0.iteratedFDeriv ℝ j).self_of_nhds
    rw [hzero, norm_zero]
    exact le_max_right C 0

/-- For every derivative order `j`, the Borel summands `scaledBumpedHomPoly χ p k (2^k * (M k + 1))`
  admit a uniform summable bound across all `k` and `x`. -/
lemma exists_summable_norm_iteratedFDeriv_scaledBumpedHomPoly {χ : SpaceTime → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Metric.ball (0 : SpaceTime) 1)
    (p : SpaceTimeAlgebra) {M : ℕ → ℝ} (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ k, ∀ i ≤ k, ∀ z : SpaceTime, ‖iteratedFDeriv ℝ i (bumpedHomPoly χ p k) z‖ ≤ M k)
    (j : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x,
      ‖iteratedFDeriv ℝ j (scaledBumpedHomPoly χ p k ((2 : ℝ) ^ k * (M k + 1))) x‖ ≤ u k := by
  have hr1 : ∀ k, 1 ≤ (2 : ℝ) ^ k * (M k + 1) := fun k =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [hM0 k])
  choose C _ hC using fun k =>
    exists_norm_iteratedFDeriv_scaledBumpedHomPoly_le_const hχ hsupp p k j (hr1 k)
  refine ⟨fun k => (1 / 2 : ℝ) ^ k + if k ∈ Finset.range (j + 1) then C k else 0,
    summable_geometric_two.add (summable_of_ne_finset_zero fun k hk => ite_eq_right hk),
    fun k x => ?_⟩
  dsimp only
  by_cases hjk : k ∈ Finset.range (j + 1)
  · rw [ite_eq_left hjk]
    exact (hC k x).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right hjk, add_zero]
    exact norm_iteratedFDeriv_scaledBumpedHomPoly_le hχ p
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hjk)) (hM0 k) (hM k) x

/-!

### D.4. Borel's lemma

-/

/-- Borel's lemma at the origin with compact support. -/
lemma exists_contDiff_hasCompactSupport_taylorSeries_zero_eq (p : SpaceTimeAlgebra) :
    ∃ f : SpaceTime → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ taylorSeries 0 f = p := by
  obtain ⟨χ, N, hχ, hN_open, h0N_sub, -, hχ_one, hχ_supp⟩ :=
    (isCompact_singleton (x := (0 : SpaceTime))).exists_cutoff
      Metric.isOpen_ball (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
  have h0N : (0 : SpaceTime) ∈ N := h0N_sub (Set.mem_singleton 0)
  choose M hM0 hM using exists_norm_iteratedFDeriv_bumpedHomPoly_le hχ hχ_supp p
  let r : ℕ → ℝ := fun k => (2 : ℝ) ^ k * (M k + 1)
  have hr1 : ∀ k, 1 ≤ r k := fun k =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [hM0 k])
  let G : ℕ → SpaceTime → ℂ := fun k => scaledBumpedHomPoly χ p k (r k)
  have hG_smooth : ∀ k, ContDiff ℝ ∞ (G k) := fun k => contDiff_scaledBumpedHomPoly hχ p k (r k)
  have hb := exists_summable_norm_iteratedFDeriv_scaledBumpedHomPoly hχ hχ_supp p hM0 hM
  let f : SpaceTime → ℂ := fun x => ∑' k, G k x
  have hf_smooth : ContDiff ℝ ∞ f := by
    choose u hu hbu using hb
    exact contDiff_tsum hG_smooth (fun j _ => hu j) (fun j k x _ => hbu j k x)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceTime) 1)
      fun x hx => ?_
    by_contra hx_ball
    have hx1 : 1 < ‖x‖ :=
      lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball)
    have hGk : ∀ k, G k x = 0 := fun k => by
      have hrx : 1 ≤ ‖r k • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hr1 k))]
        nlinarith [hr1 k]
      have hnot_ball : r k • x ∉ Metric.ball (0 : SpaceTime) 1 := by
        simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hrx]
      have hχx0 : χ (r k • x) = 0 := by
        by_contra hne
        exact hnot_ball (hχ_supp (subset_tsupport χ hne))
      simp [G, scaledBumpedHomPoly, hχx0]
    exact hx (by simp [f, hGk])
  refine ⟨f, hf_smooth, hf_supp, ext_of_constantCoeff_iteratedPDeriv fun s => ?_⟩
  rw [constantCoeff_iteratedPDeriv_taylorSeries, iteratedDeriv_tsum s hG_smooth hb 0]
  have hterm : ∀ k, iteratedDeriv s (G k) 0 =
      if k = s.card then constantCoeff (iteratedPDeriv s p) else 0 := by
    intro k
    have hmem : ∀ᶠ y : SpaceTime in nhds 0, r k • y ∈ N :=
      (continuous_id.const_smul (r k)).continuousAt.preimage_mem_nhds
        (hN_open.mem_nhds (by simpa using h0N))
    have hev : G k =ᶠ[nhds 0] homPoly p k := by
      filter_upwards [hmem] with y hy
      simp [G, scaledBumpedHomPoly, hχ_one _ hy]
    rw [(iteratedDeriv_eventuallyEq s hev).self_of_nhds, iteratedDeriv_homPoly_zero]
  simp_rw [hterm]
  rw [tsum_eq_single s.card (fun k hk => ite_eq_right hk), ite_eq_left rfl]

/-- Borel's lemma with compact support: every formal complex series in `SpaceTimeAlgebra` is the
  Taylor series at `x₀` of a smooth, compactly supported complex-valued function on spacetime. -/
lemma exists_contDiff_hasCompactSupport_taylorSeries_eq (x₀ : SpaceTime) (p : SpaceTimeAlgebra) :
    ∃ f : SpaceTime → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ taylorSeries x₀ f = p := by
  obtain ⟨g, hg_smooth, hg_supp, hgp⟩ := exists_contDiff_hasCompactSupport_taylorSeries_zero_eq p
  refine ⟨fun x => g (x - x₀), hg_smooth.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact hg_supp.comp_homeomorph (Homeomorph.subRight x₀)
  · rw [taylorSeries_comp_sub, hgp]

/-- Localized Borel's lemma: for any `0 < ε`, every formal complex series in `SpaceTimeAlgebra`
  is the Taylor series at `x₀` of a smooth, compactly supported complex-valued function whose
  topological support lies inside `Metric.ball x₀ ε`. -/
lemma exists_contDiff_tsupport_subset_ball_taylorSeries_eq (x₀ : SpaceTime) {ε : ℝ}
    (hε : 0 < ε) (p : SpaceTimeAlgebra) :
    ∃ f : SpaceTime → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball x₀ ε ∧ taylorSeries x₀ f = p := by
  obtain ⟨g, hg_smooth, -, hgp⟩ := exists_contDiff_hasCompactSupport_taylorSeries_eq x₀ p
  obtain ⟨ρ, N, hρ, hN_open, hx₀N, -, hρ_one, hρ_supp⟩ :=
    (isCompact_singleton (x := x₀)).exists_cutoff
      Metric.isOpen_ball (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
  have hsub : tsupport (fun x => ρ x • g x) ⊆ Metric.ball x₀ ε :=
    (closure_mono (s := Function.support fun x => ρ x • g x) (t := Function.support ρ)
      fun x hx h0 => hx (by simp [h0])).trans hρ_supp
  refine ⟨fun x => ρ x • g x, hρ.smul hg_smooth, ?_, hsub, ?_⟩
  · exact (isCompact_closedBall x₀ ε).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans Metric.ball_subset_closedBall)
  · have hev : (fun x => ρ x • g x) =ᶠ[nhds x₀] g := by
      filter_upwards [hN_open.mem_nhds (hx₀N (Set.mem_singleton x₀))] with y hy
      simp [hρ_one y hy]
    rw [taylorSeries_eq_of_eventuallyEq x₀ hev, hgp]

/-- Borel's lemma on spacetime: every formal complex series is the Taylor series at any chosen
  point `x₀` of a smooth complex-valued function on real spacetime. -/
lemma exists_contDiff_taylorSeries_eq (x₀ : SpaceTime) (p : SpaceTimeAlgebra) :
    ∃ f : SpaceTime → ℂ, ContDiff ℝ ∞ f ∧ taylorSeries x₀ f = p := by
  obtain ⟨f, hf, -, hp⟩ := exists_contDiff_hasCompactSupport_taylorSeries_eq x₀ p
  exact ⟨f, hf, hp⟩

/-- The Taylor series map at any point `x₀` on spacetime is surjective. -/
lemma taylorSeries_surjective (x₀ : SpaceTime) :
    Function.Surjective (taylorSeries x₀) :=
  fun p => let ⟨f, _, hp⟩ := exists_contDiff_taylorSeries_eq x₀ p; ⟨f, hp⟩

end SpaceTimeAlgebra
