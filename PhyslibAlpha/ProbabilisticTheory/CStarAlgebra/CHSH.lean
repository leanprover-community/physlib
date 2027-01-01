/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Mathlib.Algebra.Star.CHSH
public import Mathlib.Analysis.CStarAlgebra.Classes
public import PhyslibAlpha.ProbabilisticTheory.StarAlgebra.Statistics
/-!

# The CHSH inequality and the Tsirelson bound

## i. Overview

Two distant observers each choose between two measurements with outcomes `±1`: the first measures
`A₀` or `A₁`, the second `B₀` or `B₁`. The CHSH value of a state is the combination of correlations

  `S = ⟨A₀ B₀⟩ + ⟨A₀ B₁⟩ + ⟨A₁ B₀⟩ - ⟨A₁ B₁⟩`.

If all four observables have definite values, as in classical physics, then `|S| ≤ 2`. In the
algebraic language, a classical system is one whose observables commute. A quantum state can reach
larger values, but not arbitrarily large ones: `|S| ≤ 2 √2`, the Tsirelson bound. Experiments
which measure `|S| > 2` rule out the explanation of the correlations by definite values which are
fixed in advance and do not depend on what the distant observer chooses to measure.

The two bounds for operators are in Mathlib, as `CHSH_inequality_of_comm` and
`tsirelson_inequality`. Here they are stated for the expectation values in a state.

## ii. Key results

- `UnitalPositiveLinearMap.chshValue`: the CHSH value `S` of a state.
- `UnitalPositiveLinearMap.abs_chshValue_le_two`: `|S| ≤ 2` for a classical system.
- `UnitalPositiveLinearMap.abs_chshValue_le_two_mul_sqrt_two`: `|S| ≤ 2 √2` for a quantum system.

## iii. Table of contents

- A. The CHSH value of a state
- B. The classical bound
- C. The quantum bound

## iv. References

* None.

-/

@[expose] public section

namespace PhyslibAlpha.ProbabilisticTheory

open scoped ComplexOrder

/-!

## A. The CHSH value of a state

-/

/-- Reversing the outcomes of the first observer gives again a CHSH tuple. -/
lemma _root_.IsCHSHTuple.neg_left {R : Type*} [Ring R] [StarRing R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) : IsCHSHTuple (-A₀) (-A₁) B₀ B₁ where
  A₀_inv := by rw [neg_sq, T.A₀_inv]
  A₁_inv := by rw [neg_sq, T.A₁_inv]
  B₀_inv := T.B₀_inv
  B₁_inv := T.B₁_inv
  A₀_sa := by rw [star_neg, T.A₀_sa]
  A₁_sa := by rw [star_neg, T.A₁_sa]
  B₀_sa := T.B₀_sa
  B₁_sa := T.B₁_sa
  A₀B₀_commutes := by rw [neg_mul, mul_neg, T.A₀B₀_commutes]
  A₀B₁_commutes := by rw [neg_mul, mul_neg, T.A₀B₁_commutes]
  A₁B₀_commutes := by rw [neg_mul, mul_neg, T.A₁B₀_commutes]
  A₁B₁_commutes := by rw [neg_mul, mul_neg, T.A₁B₁_commutes]

namespace UnitalPositiveLinearMap

/-- The CHSH value `⟨A₀ B₀⟩ + ⟨A₀ B₁⟩ + ⟨A₁ B₀⟩ - ⟨A₁ B₁⟩` of a state, where the first observer
  measures `A₀` or `A₁` and the second observer `B₀` or `B₁`. For a CHSH tuple the operator is
  self-adjoint, so its expectation value is real and nothing is lost by taking the real part. -/
noncomputable def chshValue {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ω : 𝓢[ℂ, A]) (A₀ A₁ B₀ B₁ : A) : ℝ :=
  (ω (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).re

/-- An upper bound on the CHSH operator is an upper bound on the CHSH value of every state. -/
lemma chshValue_le_of_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ω : 𝓢[ℂ, A]) {A₀ A₁ B₀ B₁ : A} {b : ℝ}
    (h : A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ (b : ℂ) • (1 : A)) :
    ω.chshValue A₀ A₁ B₀ B₁ ≤ b := by
  have h1 := (Complex.le_def.mp (OrderHomClass.mono ω h)).1
  rwa [map_smul, map_one, smul_eq_mul, mul_one, Complex.ofReal_re] at h1

/-- Reversing the outcomes of the first observer reverses the sign of the CHSH value. -/
lemma chshValue_neg_left {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ω : 𝓢[ℂ, A]) (A₀ A₁ B₀ B₁ : A) :
    ω.chshValue (-A₀) (-A₁) B₀ B₁ = -ω.chshValue A₀ A₁ B₀ B₁ := by
  rw [chshValue, chshValue, ← Complex.neg_re, ← map_neg]
  congr 2
  noncomm_ring

/-!

## B. The classical bound

-/

/-- The CHSH inequality: in every state of a classical system, one whose observables commute,
  `|S| ≤ 2`. -/
lemma abs_chshValue_le_two {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : 𝓢[ℂ, A]) {A₀ A₁ B₀ B₁ : A} (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    |ω.chshValue A₀ A₁ B₀ B₁| ≤ 2 := by
  have key : ∀ {A₀ A₁ : A}, IsCHSHTuple A₀ A₁ B₀ B₁ → ω.chshValue A₀ A₁ B₀ B₁ ≤ 2 := by
    intro A₀ A₁ T
    refine ω.chshValue_le_of_le ((CHSH_inequality_of_comm A₀ A₁ B₀ B₁ T).trans_eq ?_)
    rw [← Algebra.algebraMap_eq_smul_one, Complex.ofReal_ofNat, map_ofNat]
  rw [abs_le']
  exact ⟨key T, ω.chshValue_neg_left A₀ A₁ B₀ B₁ ▸ key T.neg_left⟩

/-!

## C. The quantum bound

-/

/-- The Tsirelson bound: in every state of a quantum system, `|S| ≤ 2 √2`. -/
lemma abs_chshValue_le_two_mul_sqrt_two {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : 𝓢[ℂ, A]) {A₀ A₁ B₀ B₁ : A} (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    |ω.chshValue A₀ A₁ B₀ B₁| ≤ 2 * √2 := by
  have key : ∀ {A₀ A₁ : A}, IsCHSHTuple A₀ A₁ B₀ B₁ → ω.chshValue A₀ A₁ B₀ B₁ ≤ 2 * √2 := by
    intro A₀ A₁ T
    refine ω.chshValue_le_of_le ((tsirelson_inequality A₀ A₁ B₀ B₁ T).trans_eq ?_)
    rw [Complex.coe_smul, pow_succ, Real.sq_sqrt zero_le_two]
  rw [abs_le']
  exact ⟨key T, ω.chshValue_neg_left A₀ A₁ B₀ B₁ ▸ key T.neg_left⟩

end UnitalPositiveLinearMap

end PhyslibAlpha.ProbabilisticTheory
