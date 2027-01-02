/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Nikolai Kashcheev
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Centered
public import Physlib.ProbabilisticTheory.CStarAlgebra.State

/-!
# Commutators of observables

The commutator observable and its expectation in a state.

## i. Overview

The commutator of two observables is skew-adjoint, so `-i ⁅a, b⁆` is again an observable.
Half its expectation is the imaginary part of the expectation of `a b`.

## ii. Key results

- `ProbabilisticTheory.commutatorObservable` : the observable `-i ⁅a, b⁆`.
- `ProbabilisticTheory.State.commutatorMatrix` : the matrix of half the commutator expectations.
- `ProbabilisticTheory.State.extend_lie_eq_mul_commutatorObservable` : the complex commutator
  expectation.

## iii. Table of contents

- A. The commutator observable
- B. Commutators in a state

## iv. References

-/

@[expose] public section

namespace ProbabilisticTheory

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. The commutator observable -/

/-- The observable `-i ⁅a, b⁆` of two observables `a` and `b`. -/
noncomputable def commutatorObservable (a b : (ofCStarAlgebra 𝒜).Observables) :
    (ofCStarAlgebra 𝒜).Observables :=
  ⟨-(Complex.I • ⁅(a : 𝒜), (b : 𝒜)⁆), by
    rw [selfAdjoint.mem_iff, star_neg, star_smul, Ring.lie_def, star_sub, star_mul, star_mul,
      a.2.star_eq, b.2.star_eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]⟩

/-- The commutator observable as an operator. -/
lemma coe_commutatorObservable (a b : (ofCStarAlgebra 𝒜).Observables) :
    (commutatorObservable a b : 𝒜) = -(Complex.I • ⁅(a : 𝒜), (b : 𝒜)⁆) :=
  rfl

/-- Swapping the observables changes the sign of the commutator observable. -/
lemma commutatorObservable_swap (a b : (ofCStarAlgebra 𝒜).Observables) :
    commutatorObservable b a = -commutatorObservable a b := by
  ext
  simp only [NegMemClass.coe_neg, coe_commutatorObservable, Ring.lie_def]
  module

/-- An observable commutes with itself. -/
@[simp]
lemma commutatorObservable_self (a : (ofCStarAlgebra 𝒜).Observables) :
    commutatorObservable a a = 0 := by
  ext
  simp [coe_commutatorObservable, Ring.lie_def]

/-! ## B. Commutators in a state -/

namespace State

/-- The commutator matrix of a family of observables with entries `ω ⁅aᵢ, aⱼ⁆ / 2i`. -/
noncomputable def commutatorMatrix (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ω (commutatorObservable (a i) (a j)) / 2

/-- Centering does not change the commutator observable. -/
lemma commutatorObservable_centered (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    commutatorObservable (ω.centered a) (ω.centered b) = commutatorObservable a b := by
  ext
  simp only [coe_commutatorObservable, coe_centered, Ring.lie_def, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- The complex expectation of `⁅a, b⁆` is `i` times that of the observable `-i ⁅a, b⁆`. -/
lemma extend_lie_eq_mul_commutatorObservable (ω : (ofCStarAlgebra 𝒜).State)
    (a b : selfAdjoint 𝒜) :
    ω.extend (⁅(a : 𝒜), (b : 𝒜)⁆) = Complex.I * (ω (commutatorObservable a b) : ℂ) := by
  have h := ω.extend_apply (commutatorObservable a b)
  rw [coe_commutatorObservable, map_neg, map_smul, smul_eq_mul] at h
  rw [← h]
  simp [mul_neg, ← mul_assoc, Complex.I_mul_I]

/-- The imaginary part of the value of `ω` on a product of observables is half the value on the
commutator observable `-i ⁅a, b⁆`. -/
lemma im_extend_mul (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    (ω.extend ((a : 𝒜) * b)).im = ω (commutatorObservable a b) / 2 := by
  have h := congrArg Complex.im (ω.extend_lie_eq_mul_commutatorObservable a b)
  rw [Ring.lie_def, map_sub, extend_mul_swap ω a b] at h
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.I_mul_im,
    Complex.ofReal_re] at h
  rw [← h, sub_neg_eq_add, add_self_div_two]

end State

end ProbabilisticTheory
