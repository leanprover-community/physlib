/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.QuantumMarkovSemigroups.Generator

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positivity of the exponential of a dissipative map

The exponential of a map with positive dissipative kernel is positive.

## i. Overview

On a unital C⋆-algebra a bounded dissipative map preserving the involution and
annihilating the unit generates a positive unital evolution.

## ii. Key results

* `ContinuousLinearMap.exp_apply_nonneg_of_dissipationKernel_nonneg` proves positivity
  of the exponential from positivity of the dissipation on squares.

## iii. Table of contents

- A. Exponentiating bounded maps
- B. Positivity by continuous induction

## iv. References

* None.

-/

public section

open Filter NormedSpace Set
open scoped CStarAlgebra Topology

namespace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ## A. Exponentiating bounded maps -/

omit [PartialOrder A] [StarOrderedRing A] in
/-- The exponential of a real multiple of a bounded map annihilating the unit fixes the unit. -/
lemma exp_smul_apply_one {L : A →L[ℂ] A} (hL : L 1 = 0) (t : ℝ) :
    exp (t • L) 1 = 1 := by
  let M := t • L
  have hM : M 1 = 0 := by simp [M, hL]
  have hpow (n : ℕ) : (M ^ (n + 1)) 1 = 0 := by
    rw [pow_succ, mul_apply_eq_comp, hM, map_zero]
  let e := ContinuousLinearMap.apply ℂ A (1 : A)
  change e (exp M) = 1
  rw [exp_eq_tsum ℂ, e.map_tsum (expSeries_summable' M)]
  simp only [e, ContinuousLinearMap.apply_apply, smul_apply]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hpow, smul_zero]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The exponential of a real multiple of an adjoint-preserving bounded map preserves
the adjoint. -/
lemma exp_smul_apply_star {L : A →L[ℂ] A} (hL : ∀ a, L (star a) = star (L a))
    (t : ℝ) (a : A) : exp (t • L) (star a) = star (exp (t • L) a) := by
  let M := t • L
  have hM (a : A) : M (star a) = star (M a) := by simp [M, hL, star_smul]
  have hpow (n : ℕ) : (M ^ n) (star a) = star ((M ^ n) a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hM]
  let e (a : A) := ContinuousLinearMap.apply ℂ A a
  change e (star a) (exp M) = star (e a (exp M))
  rw [exp_eq_tsum ℝ, (e _).map_tsum (expSeries_summable' M),
    (e _).map_tsum (expSeries_summable' M), tsum_star]
  apply tsum_congr
  intro n
  simp [e, hpow, star_smul]

/-! ## B. Positivity by continuous induction -/

private lemma nonneg_of_norm_sub_lt {a b : A} (ha : IsSelfAdjoint a) (hb : 0 ≤ b)
    {ε : ℝ} (h : ‖a - (b + ε • (1 : A))‖ < ε) : 0 ≤ a := by
  let d := b + ε • (1 : A)
  have hd : IsSelfAdjoint d := hb.isSelfAdjoint.add (by simp [star_smul, IsSelfAdjoint])
  have hbound : -(‖a - d‖ • (1 : A)) ≤ a - d := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (ha.sub hd).neg_algebraMap_norm_le_self (a - d)
  calc
    0 ≤ b + (ε - ‖a - d‖) • (1 : A) :=
      add_nonneg hb (smul_nonneg (sub_nonneg.mpr h.le) zero_le_one)
    _ = d + -(‖a - d‖ • (1 : A)) := by
      rw [sub_smul]
      simp [d, sub_eq_add_neg, add_assoc]
    _ ≤ d + (a - d) := add_le_add_right hbound d
    _ = a := by abel

/-- A unit-annihilating and adjoint-preserving bounded map whose dissipation on every square
is nonnegative generates positive maps at every nonnegative time. -/
lemma exp_apply_nonneg_of_dissipationKernel_nonneg {L : A →L[ℂ] A}
    (hone : L 1 = 0) (hstar : ∀ a, L (star a) = star (L a))
    (hL : ∀ a, 0 ≤ L.dissipationKernel a a) {x : A} (hx : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ exp (t • L) x := by
  have hperturb (ε : ℝ) (hε : 0 < ε) : 0 ≤ exp (t • L) x + (ε * (t + 1)) • (1 : A) := by
    let u (s : ℝ) := exp (s • L) x + (ε * (s + 1)) • (1 : A)
    have hu (s : ℝ) : HasDerivAt u (L (u s) + ε • (1 : A)) s := by
      have he := ((ContinuousLinearMap.apply ℂ A x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_exp_smul_const' L s)
      have hs := ((hasDerivAt_id s).add_const 1).const_mul ε
      simpa [u, hone, Pi.add_def, Function.comp_def] using he.add (hs.smul_const (1 : A))
    have hustar (s : ℝ) : IsSelfAdjoint (u s) := by
      refine IsSelfAdjoint.add ?_ (by simp [star_smul, IsSelfAdjoint])
      rw [IsSelfAdjoint, ← exp_smul_apply_star hstar, hx.isSelfAdjoint.star_eq]
    let S := {s : ℝ | 0 ≤ u s}
    have hS : IsClosed S := isClosed_Ici.preimage (continuous_iff_continuousAt.mpr
      fun s => (hu s).continuousAt)
    have hS0 : (0 : ℝ) ∈ S := by
      change 0 ≤ exp ((0 : ℝ) • L) x + (ε * (0 + 1)) • (1 : A)
      have hz : (0 : ℝ) • L = 0 := by
        ext a
        change (0 : ℝ) • L a = 0
        exact zero_smul ℝ _
      rw [hz, exp_zero, zero_add, mul_one]
      exact add_nonneg hx (smul_nonneg hε.le zero_le_one)
    have hright (s : ℝ) (hs : s ∈ S ∩ Ico 0 t) : S ∈ 𝓝[>] s := by
      obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.1
      let v (r : ℝ) := a + (r - s) • L a
      let g (r : ℝ) := u r - star (v r) * v r
      have hv : HasDerivAt v (L a) s := by
        simpa [v] using (((hasDerivAt_id s).sub_const s).smul_const (L a)).const_add a
      have hg0 : g s = 0 := by simp [g, v, ha]
      have hg : HasDerivAt g (L.dissipationKernel a a + ε • (1 : A)) s := by
        have h := (hu s).sub (hv.star.mul hv)
        change HasDerivAt g _ s at h
        simp only [v, sub_self, zero_smul, add_zero, ha, dissipationKernel] at h ⊢
        convert h using 1
        abel
      have hlim := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
      have hnear := hlim.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [hnear, self_mem_nhdsWithin] with r hr (hrs : s < r)
      have hsl : IsSelfAdjoint (slope g s r) := by
        rw [slope_def_module, hg0, sub_zero]
        exact (IsSelfAdjoint.all ((r - s)⁻¹ : ℝ)).smul
          ((hustar r).sub (.star_mul_self (v r)))
      have hslope := nonneg_of_norm_sub_lt hsl (hL a) (by simpa only [dist_eq_norm] using hr)
      rw [slope_def_module, hg0, sub_zero] at hslope
      have hgpos : 0 ≤ g r := by
        have := smul_nonneg (sub_nonneg.mpr hrs.le) hslope
        simpa [smul_smul, ne_of_gt (sub_pos.mpr hrs)] using this
      exact sub_nonneg.mp hgpos |>.trans' (star_mul_self_nonneg (v r))
    exact (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hS0 hright ⟨ht, le_rfl⟩
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlim : Tendsto (fun ε : ℝ => exp (t • L) x + (ε * (t + 1)) • (1 : A)) (𝓝[>] 0)
      (𝓝 (exp (t • L) x)) := by
    have hc : Continuous (fun ε : ℝ => exp (t • L) x + (ε * (t + 1)) • (1 : A)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin hperturb)

end ContinuousLinearMap
