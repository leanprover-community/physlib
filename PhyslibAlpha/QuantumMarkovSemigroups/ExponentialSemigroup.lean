/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Norm-continuous semigroups in Banach algebras

A norm-continuous semigroup in a Banach algebra is the exponential of its bounded derivative at
zero.

## i. Overview

A continuous semigroup in a real Banach algebra has a unique right derivative at zero,
and this derivative determines the semigroup through the algebra exponential.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Semigroup.lean` at
`6bdd7cb48`.

## ii. Key results

* `existsUnique_generator_of_continuous_semigroup` gives the derivative and exponential formula.

## iii. Table of contents

- A. Integrated semigroups

## iv. References

The integrated-semigroup argument is adapted from `NormedAlgebraSemigroup` in
`unbounded-alpha-public`, commit `d2a64f9c4`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace NormedAlgebra

/-!

## A. Integrated semigroups

-/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private noncomputable def integrated (T : ℝ → A) (t : ℝ) : A :=
  ∫ x in (0 : ℝ)..t, T x

private lemma hasDerivAt_integrated (T : ℝ → A) (hT : Continuous T) (t : ℝ) :
    HasDerivAt (integrated T) (T t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hT.intervalIntegrable _ _) (hT.stronglyMeasurableAtFilter volume (𝓝 t)) hT.continuousAt

private lemma integrated_add_sub (T : ℝ → A) (hT : Continuous T)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    integrated T (t + a) - integrated T t = T t * integrated T a := by
  calc
    integrated T (t + a) - integrated T t = ∫ x in t..t + a, T x := by
      unfold integrated
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hT.intervalIntegrable 0 t) (hT.intervalIntegrable t (t + a))]
      abel
    _ = ∫ x in 0..a, T (x + t) := by
      rw [intervalIntegral.integral_comp_add_right]
      simp [add_comm]
    _ = ∫ x in 0..a, T t * T x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ha] at hx
      change T (x + t) = T t * T x
      rw [add_comm, hadd t x ht hx.1]
    _ = T t * integrated T a := by
      change (∫ x in 0..a, ContinuousLinearMap.mul ℝ A (T t) (T x)) = _
      rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (hT.intervalIntegrable 0 a)]
      rfl

private lemma exists_pos_isUnit_integrated (T : ℝ → A) (hT : Continuous T) (hzero : T 0 = 1) :
    ∃ a : ℝ, 0 < a ∧ IsUnit (integrated T a) := by
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have htendsto : Tendsto (fun t : ℝ => t⁻¹ • integrated T t) (𝓝[>] 0) (𝓝 (1 : A)) := by
    simpa [integrated, hzero] using (hasDerivAt_integrated T hT 0).tendsto_slope_zero_right
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), IsUnit (t⁻¹ • integrated T t) :=
    htendsto.eventually (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨a, hau, ha⟩ := (hevent.and self_mem_nhdsWithin).exists
  have ha0 : a ≠ 0 := ne_of_gt ha
  refine ⟨a, ha, ?_⟩
  simpa [smul_smul, ha0] using IsUnit.smul (Units.mk0 a ha0) hau

/-- A semigroup continuous on the nonnegative real line has a unique generator in the norm
topology. Its right derivative at zero generates all of its time maps by exponentiation. -/
lemma existsUnique_generator_of_continuous_semigroup (T : ℝ → A)
    (hT : ContinuousOn T (Ici 0)) (hzero : T 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) :
    ∃! L : A, HasDerivWithinAt T L (Ici 0) 0 ∧
      ∀ t : ℝ, 0 ≤ t → T t = exp (t • L) := by
  let U : ℝ → A := fun t => T (max t 0)
  have hU : Continuous U :=
    hT.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
  have heq : EqOn U T (Ici 0) := fun _ h => congrArg T (max_eq_left h)
  have hU0 : U 0 = 1 := by simpa [U] using hzero
  have hUadd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : U (s + t) = U s * U t := by
    simpa [U, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)] using
      hadd s t hs ht
  obtain ⟨a, ha, hau⟩ := exists_pos_isUnit_integrated U hU hU0
  let v : A := ↑(hau.unit⁻¹)
  have hv : integrated U a * v = 1 := IsUnit.mul_val_inv hau
  let L : A := (U a - 1) * v
  let F : ℝ → A := fun t => (integrated U (t + a) - integrated U t) * v
  have hF : EqOn F T (Ici 0) := by
    intro t ht
    dsimp [F]
    rw [integrated_add_sub U hU hUadd ht ha.le, mul_assoc, hv, mul_one, heq ht]
  have hderiv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt T (T t * L) (Ici 0) t := by
    have hshift : HasDerivAt (fun s : ℝ => integrated U (s + a)) (U (t + a)) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hasDerivAt_integrated U hU (t + a)).scomp t ((hasDerivAt_id t).add_const a)
    have hFderiv : HasDerivAt F ((U (t + a) - U t) * v) t :=
      (hshift.sub (hasDerivAt_integrated U hU t)).mul_const v
    rw [hUadd t a ht ha.le, ← mul_sub_one, mul_assoc, heq ht] at hFderiv
    exact hFderiv.hasDerivWithinAt.congr (fun s hs => (hF hs).symm) (hF ht).symm
  have hL : HasDerivWithinAt T L (Ici 0) 0 := by
    simpa [hzero] using hderiv 0 le_rfl
  let W : ℝ → A := fun t => T t * exp (t • (-L))
  have hW (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt W 0 (Ici 0) t := by
    have h := (hderiv t ht).mul (hasDerivAt_exp_smul_const' (-L) t).hasDerivWithinAt
    simpa [W, Pi.mul_def, mul_assoc] using h
  refine ⟨L, ⟨hL, ?_⟩, fun M hM => ?_⟩
  swap
  · exact (hM.1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hL.derivWithin (uniqueDiffWithinAt_Ici 0))
  intro t ht
  have hW0 (s : ℝ) (hs : s ∈ Ici 0) : fderivWithin ℝ W (Ici 0) s = 0 := by
    rw [(hW s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ s hs)]
    simp
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hW s hs).differentiableWithinAt) hW0 ht (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hprod : exp (t • (-L)) * exp (t • L) = (1 : A) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • L)).neg_left, neg_add_cancel, exp_zero]
  have hWone : W t = 1 := by simpa [W, hzero] using hconst
  calc
    T t = W t * exp (t • L) := by
      change T t = (T t * exp (t • (-L))) * exp (t • L)
      rw [mul_assoc, hprod, mul_one]
    _ = exp (t • L) := by rw [hWone, one_mul]

end NormedAlgebra
