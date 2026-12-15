/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Evolution from a singular endpoint

Construct a solution of a bounded linear system on the positive half-line.

## i. Overview

The time-dependent operator may oscillate without a limit at zero.
The series of iterated integrals converges uniformly on compact intervals.
The derivative is only asserted in the open half-line.

## ii. Key results

- `System` specifies the bounded linear evolution on the positive half-line.
- `solution` sums the Picard iterates for the given initial value.
- `estimate` gives a factorial bound on each iterate.
- `initial` and `evolves` give the endpoint value and the equation.

## iii. Table of contents

- A. Iterated integrals
- B. Summation and evolution

## iv. References

- Mathlib, `hasSum_integral_of_dominated_convergence` and
  `intervalIntegral.integral_hasDerivAt_right`.
-/

open Set MeasureTheory Filter
open scoped Topology
@[expose] public noncomputable section
namespace BoundedEvolution

/-!
## A. Iterated integrals
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A bounded family of linear maps, continuous on the open ray. -/
structure System (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Time-dependent generator. -/
  A : ℝ → E →L[ℝ] E
  /-- Uniform operator bound. -/
  C : ℝ
  /-- The bound is nonnegative. -/
  pos : 0 ≤ C
  /-- Bound on the action of the generator. -/
  bound : ∀ x : ℝ, 0 ≤ x → ∀ v, ‖A x v‖ ≤ C * ‖v‖
  /-- Continuity is needed only away from zero. -/
  cont : ∀ f : ℝ → E, ContinuousOn f (Ioi 0) →
    ContinuousOn (fun t => A t (f t)) (Ioi 0)

variable (S : System E) (v : E)

/-- The Picard series, with constant zeroth term. -/
def term : ℕ → ℝ → E
  | 0, _ => v
  | n+1, t => ∫ x in (0:ℝ)..t, S.A x (term n x)

/-- Scalar majorant, uniform up to time t. -/
def major (t : ℝ) (n : ℕ) := ‖v‖ * ((S.C * t)^n / n.factorial)

lemma estimate (n : ℕ) :
    ContinuousOn (term S v n) (Ioi 0) ∧
    (∀ t : ℝ, 0 ≤ t → ‖term S v n t‖ ≤ major S v t n) := by
  induction n with
  | zero => simp [term, major, continuousOn_const]
  | succ n ih =>
    let f := fun x => S.A x (term S v n x)
    have hc : ContinuousOn f (Ioi 0) := S.cont _ ih.1
    have hh (x : ℝ) (hx : 0 ≤ x) : ‖f x‖ ≤ S.C * major S v x n :=
      (S.bound x hx _).trans (mul_le_mul_of_nonneg_left (ih.2 _ hx) S.pos)
    have hi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
      have hg : Continuous (fun x => S.C * major S v x n) := by unfold major; fun_prop
      apply Integrable.mono' (hg.integrableOn_Icc (a := 0) (b := t) |>.mono_set Ioo_subset_Icc_self)
        ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hh x hx.1.le
    constructor
    · intro t ht
      have h := intervalIntegral.integral_hasDerivAt_right (hi t (mem_Ioi.mp ht).le)
        (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))
      exact h.continuousAt.continuousWithinAt
    intro t ht
    let c := S.C * ‖v‖ * S.C^n / n.factorial
    apply (intervalIntegral.norm_integral_le_integral_norm (f := f) ht).trans
    apply (intervalIntegral.integral_mono_on ht (hi t ht).norm
      (show IntervalIntegrable (fun x => c*x^n) volume 0 t from
        (by fun_prop : Continuous (fun x : ℝ => c*x^n)).intervalIntegrable 0 t) ?_).trans_eq
    · rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [major, c, Nat.factorial_succ, pow_succ, mul_pow, div_eq_mul_inv]
      ring
    · intro x hx
      apply (hh x hx.1).trans_eq
      simp only [c, major, mul_pow]
      ring

/-!
## B. Summation and evolution
-/

/-- Sum of the successive approximations. -/
def solution (t : ℝ) := ∑' n, term S v n t

omit [CompleteSpace E] in
lemma summable (t : ℝ) : Summable (major S v t) :=
  (Real.summable_pow_div_factorial _).mul_left _

lemma uniform {x t : ℝ} (hx : x ∈ Icc 0 t) (n : ℕ) :
    ‖term S v n x‖ ≤ major S v t n := by
  apply ((estimate S v n).2 x hx.1).trans
  have := S.pos
  have := hx.1
  unfold major
  gcongr
  exact hx.2

lemma hasSum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => term S v n x) (solution S v x) :=
  (Summable.of_norm_bounded (summable S v x) (uniform S v (right_mem_Icc.mpr hx))).hasSum

lemma continuousOn_solution : ContinuousOn (solution S v) (Ioi 0) := by
  intro x hx
  let t := x + 1
  have h : ContinuousOn (solution S v) (Ioo 0 t) :=
    continuousOn_tsum (fun n => (estimate S v n).1.mono Ioo_subset_Ioi_self)
      (summable S v t) (fun n _ hu => uniform S v (Ioo_subset_Icc_self hu) n)
  exact (h.continuousAt (Ioo_mem_nhds hx (by unfold t; linarith))).continuousWithinAt

lemma intervalIntegrable_apply_solution {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x => S.A x (solution S v x)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have hc := S.cont _ (continuousOn_solution S v)
  apply Integrable.mono' (integrableOn_const (C := S.C * ∑' n, major S v t n)
    (measure_Ioo_lt_top (μ := volume) (a := 0) (b := t)).ne)
    ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  apply (S.bound x hx.1.le _).trans
  exact mul_le_mul_of_nonneg_left ((hasSum S v hx.1.le).norm_le_of_bounded
    (summable S v t).hasSum (uniform S v (Ioo_subset_Icc_self hx))) S.pos

lemma integral_eq {t : ℝ} (ht : 0 ≤ t) :
    solution S v t = v + ∫ x in (0:ℝ)..t, S.A x (solution S v x) := by
  have h := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 t)) (F := fun n x => S.A x (term S v n x))
    (f := fun x => S.A x (solution S v x)) (fun n _ => S.C * major S v t n)
    (fun n => ((S.cont _ (estimate S v n).1).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (S.bound x hx.1.le _).trans (mul_le_mul_of_nonneg_left
        (uniform S v (Ioc_subset_Icc_self hx) n) S.pos))
    (Filter.Eventually.of_forall fun _ => (summable S v t).mul_left S.C)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (S.A x).hasSum (hasSum S v hx.1.le))
  rw [solution, (hasSum S v ht).summable.tsum_eq_zero_add, intervalIntegral.integral_of_le ht,
    ← h.tsum_eq]
  simp only [term, intervalIntegral.integral_of_le ht]

lemma initial : Tendsto (solution S v) (𝓝[>] 0) (𝓝 v) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_apply_solution S v zero_le_one)
    left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h
  have ht := (h 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  simp only [intervalIntegral.integral_same] at ht
  simpa using ((ht.const_add v).congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (integral_eq S v (mem_Ioi.mp hx).le).symm :
      (fun t => v + ∫ x in (0:ℝ)..t, S.A x (solution S v x)) =ᶠ[𝓝[>] 0] solution S v))

lemma evolves {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solution S v) (S.A t (solution S v t)) t := by
  have hc := S.cont _ (continuousOn_solution S v)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_apply_solution S v ht.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))
  exact (hd.const_add v).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) fun _ hx => integral_eq S v (mem_Ioi.mp hx).le)

end BoundedEvolution
