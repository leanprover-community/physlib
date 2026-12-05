/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.QuantumMarkovSemigroups.ChristensenEvans
public import PhyslibAlpha.QuantumMarkovSemigroups.HilbertKernel

import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Christensen–Evans decomposition on bounded operators

Every bounded generator of unital completely positive dynamics on `B(H)` has the
Christensen–Evans form.

## i. Overview

A unit vector in the Hilbert space gives a rank-one correction of a conditionally
completely positive map. The corrected map is completely positive.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Stinespring/Converse.lean`
at `6bdd7cb48`.

## ii. Key results

* `ContinuousLinearMap.IsConditionallyCompletelyPositive.exists_cp_add_multipliers`
  recovers the completely positive part and the multiplier.
* `ContinuousLinearMap.exists_christensenEvans_of_ucp_semigroup` extracts the Hamiltonian
  and jump map from a semigroup on bounded operators.

## iii. Table of contents

- A. Rank-one correction
- B. Hamiltonian and jump map

## iv. References

E. Christensen and D. E. Evans, *Cohomology of operator algebras and quantum dynamical
semigroups*, J. London Math. Soc. (2) 20 (1979), 358–368.
-/

public section

open InnerProductSpace
open scoped CStarAlgebra ComplexStarModule InnerProductSpace

namespace ContinuousLinearMap

/-! ## A. Rank-one correction -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "B" => (H →L[ℂ] H)

/-- A rank-one correction of an adjoint-preserving conditionally completely positive map on
the bounded operators of a Hilbert space with a unit vector gives a CP map and a multiplier. -/
lemma IsConditionallyCompletelyPositive.exists_cp_add_multipliers {L : B →L[ℂ] B}
    (hL : L.IsConditionallyCompletelyPositive) (hstar : ∀ a, L (star a) = star (L a))
    (e : H) (he : ‖e‖ = 1) :
    ∃ (J : B →L[ℂ] B) (K : B), J.IsCompletelyPositive ∧
      ∀ a, L a = J a + K * a + a * star K := by
  let R : H →L[ℂ] B := (rankOne ℂ).flip e
  let V : B := ContinuousLinearMap.apply ℂ H e ∘L L ∘L R
  let c : ℝ := (⟪e, L (R e) e⟫_ℂ).re
  let J : B →L[ℂ] B := L - mul ℂ B V - (mul ℂ B).flip (star V) + c • 1
  have hJ (a : B) : J a = L a - V * a - a * star V + c • a := rfl
  have hJstar (a : B) : J (star a) = star (J a) := by
    simp only [hJ, hstar, star_add, star_sub, star_mul, star_star, star_smul, star_trivial]
    abel
  have hJcp : J.IsCompletelyPositive := by
    apply isCompletelyPositive_of_re_inner_gram_nonneg J hJstar
    intro n a v
    let y : H := ∑ i, a i (v i)
    let a' : Fin (n + 1) → B := Fin.cons (-R y) a
    let v' : Fin (n + 1) → H := Fin.cons e v
    have hsum : (∑ i, a' i (v' i)) = 0 := by
      simp [Fin.sum_univ_succ, a', v', R, inner_self_eq_norm_sq_to_K, he, y]
    have hq := hL.re_inner_gram_nonneg_of_sum_eq_zero e he (n + 1) a' v' hsum
    have hR (a : B) : a * R y = R (a y) := comp_rankOne y e a
    have hc₀ : (⟪e, L (star (-R y) * -R y) e⟫_ℂ).re = c * ‖y‖ ^ 2 := by
      have hy : star (R y) * R y = ⟪y, y⟫_ℂ • R e := by
        simpa [R, star_eq_adjoint, mul_def] using rankOne_comp_rankOne (𝕜 := ℂ) e y y e
      rw [star_neg, neg_mul_neg, hy, map_smul, smul_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp [c, Complex.mul_re, mul_comm, pow_two]
    have hc₁ (j : Fin n) : ⟪e, L (star (-R y) * a j) (v j)⟫_ℂ =
        -⟪y, a j (star V (v j))⟫_ℂ := by
      have hr : star (R y) * a j = star (R (star (a j) y)) := by
        rw [← hR (star (a j)), star_mul, star_star]
      rw [star_neg, neg_mul, map_neg, neg_apply, inner_neg_right, hr, hstar,
        star_eq_adjoint, adjoint_inner_right]
      change -⟪V (star (a j) y), v j⟫_ℂ = _
      congr 1
      calc
        ⟪V (star (a j) y), v j⟫_ℂ = ⟪star (a j) y, star V (v j)⟫_ℂ :=
          (adjoint_inner_right V _ _).symm
        _ = ⟪y, a j (star V (v j))⟫_ℂ := adjoint_inner_left _ _ _
    have hc₂ (i : Fin n) : ⟪v i, L (star (a i) * -R y) e⟫_ℂ =
        -⟪v i, V (star (a i) y)⟫_ℂ := by
      rw [mul_neg, map_neg, neg_apply, inner_neg_right, hR]
      rfl
    have hleft : (∑ i, ∑ j, ⟪v i, (V * (star (a i) * a j)) (v j)⟫_ℂ) =
        ∑ i, ⟪v i, V (star (a i) y)⟫_ℂ := by
      simp [y, mul_apply_eq_comp, map_sum]
    have hright : (∑ i, ∑ j, ⟪v i, ((star (a i) * a j) * star V) (v j)⟫_ℂ) =
        ∑ j, ⟪y, a j (star V (v j))⟫_ℂ := by
      rw [Finset.sum_comm]
      simp [y, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
    have hid : (∑ i, ∑ j, ⟪v i, (star (a i) * a j) (v j)⟫_ℂ) = ⟪y, y⟫_ℂ := by
      simp only [y, mul_apply_eq_comp, sum_inner, inner_sum, star_eq_adjoint, adjoint_inner_right]
      exact Finset.sum_comm
    simp only [Fin.sum_univ_succ, a', v', Fin.cons_zero, Fin.cons_succ] at hq
    rw [Complex.add_re, Complex.add_re, hc₀] at hq
    simp only [hc₁, hc₂, Finset.sum_neg_distrib, Finset.sum_add_distrib, Complex.add_re,
      Complex.neg_re] at hq
    simp only [hJ, add_apply, sub_apply, inner_add_right, inner_sub_right,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hleft, hright]
    have hdiag : (∑ i, ∑ j, ⟪v i, (c • (star (a i) * a j)) (v j)⟫_ℂ).re =
        c * ‖y‖ ^ 2 := by
      have hreal (x z : H) : (⟪x, c • z⟫_ℂ).re = c * (⟪x, z⟫_ℂ).re := by
        change (⟪x, (c : ℂ) • z⟫_ℂ).re = _
        simp [Complex.mul_re]
      simp only [show ∀ (T : B) (x : H), (c • T) x = c • T x from fun _ _ => rfl,
        Complex.re_sum, hreal, ← Finset.mul_sum]
      have hre := congrArg Complex.re hid
      simp only [Complex.re_sum] at hre
      rw [hre, inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    rw [Complex.add_re, hdiag, Complex.sub_re, Complex.sub_re]
    convert hq using 1
    abel
  refine ⟨J, V - (c / 2) • 1, hJcp, fun a => ?_⟩
  rw [hJ, star_sub, star_smul, star_one, star_trivial (c / 2 : ℝ), sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hc : (c / 2 : ℝ) + c / 2 = c := by ring
  have ha : (c / 2 : ℝ) • a + (c / 2 : ℝ) • a = c • a := by rw [← add_smul, hc]
  rw [← ha]
  abel

/-! ## B. Hamiltonian and jump map -/

/-- A bounded generator on `B(H)` that annihilates the unit, preserves the adjoint
and is conditionally completely positive has a Christensen–Evans decomposition. -/
lemma IsConditionallyCompletelyPositive.exists_christensenEvans {L : B →L[ℂ] B}
    (hL : L.IsConditionallyCompletelyPositive) (hone : L 1 = 0)
    (hstar : ∀ a, L (star a) = star (L a)) :
    ∃ (H₀ : selfAdjoint B) (J : B →L[ℂ] B), J.IsCompletelyPositive ∧
      L = christensenEvansGenerator H₀ J := by
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    let J : B →L[ℂ] B := 0
    refine ⟨0, J, ?_, ?_⟩
    · intro n M _
      simp [J]
    · exact Subsingleton.elim _ _
  | inr hn =>
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    obtain ⟨J, K, hJ, hK⟩ := hL.exists_cp_add_multipliers hstar (NormedSpace.normalize x)
      (NormedSpace.norm_normalize hx)
    have hKunit : K + star K = -J 1 := by
      have hh := hK 1
      rw [hone, mul_one, one_mul] at hh
      rw [← add_eq_zero_iff_eq_neg]
      rw [add_comm, ← add_assoc, ← hh]
    have hcoeff : christensenEvansCoefficient (ℑ K) J = K := by
      rw [christensenEvansCoefficient]
      conv_rhs => rw [← realPart_add_I_smul_imaginaryPart K]
      rw [realPart_apply_coe, hKunit]
      simp only [one_div, smul_neg, sub_eq_add_neg, add_comm]
    refine ⟨ℑ K, J, hJ, ?_⟩
    ext a y
    rw [christensenEvansGenerator_apply_of_coefficient, hcoeff, hK]

/-- Every norm-continuous UCP semigroup on the bounded operators of a complex Hilbert space
is the exponential of a bounded Christensen–Evans generator. -/
lemma exists_christensenEvans_of_ucp_semigroup (T : ℝ → B →L[ℂ] B)
    (hT : ContinuousOn T (Set.Ici 0)) (hzero : T 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    (hone : ∀ t : ℝ, 0 ≤ t → T t 1 = 1)
    (hcp : ∀ t : ℝ, 0 ≤ t → (T t).IsCompletelyPositive) :
    ∃ (H₀ : selfAdjoint B) (J : B →L[ℂ] B), J.IsCompletelyPositive ∧
      HasDerivWithinAt T (christensenEvansGenerator H₀ J) (Set.Ici 0) 0 ∧
      ∀ t : ℝ, 0 ≤ t → T t = NormedSpace.exp (t • christensenEvansGenerator H₀ J) := by
  obtain ⟨L, ⟨hd, hexp, hLone, hLstar, hL⟩, _⟩ :=
    existsUnique_generator_of_ucp_semigroup T hT hzero hadd hone hcp
  obtain ⟨H₀, J, hJ, rfl⟩ := hL.exists_christensenEvans hLone hLstar
  exact ⟨H₀, J, hJ, hd, hexp⟩

end ContinuousLinearMap
