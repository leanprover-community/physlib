/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation
import PhyslibAlpha.Mathematics.ForMathlib.Data.Real.Unbounded

/-!

# The transformations of a kinematical group preserving an interval

The transformations of a kinematical group which preserve an interval `t² - K |x|²` lead to all
velocities allowed by the interval, once one of them leads to a moving frame.

## i. Overview

This module is about a kinematical group in three or more space dimensions, and about those of its
transformations which have determinant one and preserve the interval `t² - K |x|²` for a constant
`K`. They form a subgroup. Suppose that one of them leads to a moving frame.

If a transformation is followed by a rotation and the same transformation, then the time dilation
of the product takes all values in a certain range as the rotation varies. Repeating this gives all
velocities allowed by the interval.

- For `K < 0` some product turns the time axis into a direction of space. This contradicts
  `KinematicalGroup.unitTime_fst_ne_zero`.
- For `K > 0` all velocities below the speed of light `1 / √K` occur. The kinematical group then
  has no other velocities, and all its transformations preserve the interval.

## ii. Key results

- `KinematicalGroup.intervalSubgroup` : The transformations of the group which have determinant one
  and preserve the interval with constant `K`.
- `KinematicalGroup.nonneg_of_mem_intervalSubgroup` : The constant `K` is not negative.
- `KinematicalGroup.exists_apply_unitTime_eq` : For `K > 0` all velocities below the speed of light
  occur.
- `KinematicalGroup.mem_intervalSubgroup_of_mem` : For `K > 0` every transformation of the group
  preserves the interval.

## iii. Table of contents

- A. The transformations of the group preserving an interval
- B. Velocities allowed by an interval
  - B.1. Time dilations of products
  - B.2. The constant is not negative
  - B.3. All velocities below the speed of light
- C. No other velocities

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace LinearFrameTransformation

namespace KinematicalGroup

variable {d : ℕ} (G : KinematicalGroup d) {K : ℝ} {L g : LinearFrameTransformation d}

/-!

## A. The transformations of the group preserving an interval

-/

/-- The transformations of a kinematical group which have determinant one and preserve the
interval `t² - K |x|²`. -/
def intervalSubgroup (K : ℝ) : Subgroup (LinearFrameTransformation d) where
  carrier := {L | L ∈ G.toSubgroup ∧ PreservesInterval K L ∧ LinearEquiv.det L = 1}
  one_mem' := ⟨one_mem _, fun _ => rfl, map_one _⟩
  mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, h.2.1.mul h'.2.1, by
    rw [map_mul, h.2.2, h'.2.2, one_mul]⟩
  inv_mem' := fun h => ⟨inv_mem h.1, h.2.1.inv, by rw [map_inv, h.2.2, inv_one]⟩

lemma mem_intervalSubgroup : L ∈ G.intervalSubgroup K ↔
    L ∈ G.toSubgroup ∧ PreservesInterval K L ∧ LinearEquiv.det L = 1 := Iff.rfl

lemma ofIsometry_mem_intervalSubgroup {R : Space d ≃ₗᵢ[ℝ] Space d}
    (hR : LinearMap.det R.toLinearMap = 1) : ofIsometry R ∈ G.intervalSubgroup K :=
  ⟨G.ofIsometry_mem hR, PreservesInterval.ofIsometry R, (det_ofIsometry_eq_one_iff R).2 hR⟩

/-!

## B. Velocities allowed by an interval

-/

/-!

### B.1. Time dilations of products

-/

/-- Suppose that a transformation of the group has determinant one, preserves the interval for some
`K ≠ 0` and has the time dilation factor `h`. If it is applied twice with a rotation in between,
then a suitable rotation gives any time dilation factor between `1` and `2 h² - 1`. -/
lemma exists_unitTime_fst_eq (hd : 3 ≤ d) (hK : K ≠ 0) (hL : L ∈ G.intervalSubgroup K) {k : ℝ}
    (hk : |(L unitTime).1.val ^ 2 - k| ≤ |(L unitTime).1.val ^ 2 - 1|) :
    ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val = k := by
  have hE := two_le_finrank_space hd
  have h2 := hL.2.1.inv.sq_sub_eq_one
  rw [hL.2.1.inv_unitTime_fst] at h2
  have h3 : ‖(L unitTime).2‖ = ‖(L⁻¹ unitTime).2‖ := norm_eq_of_interval_eq hK
    ((hL.2.1 _).trans (hL.2.1.inv _).symm) hL.2.1.inv_unitTime_fst.symm
  have hs : |((L unitTime).1.val ^ 2 - k) / K| ≤ ‖(L⁻¹ unitTime).2‖ ^ 2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hK)]
    refine hk.trans (le_of_eq ?_)
    rw [show (L unitTime).1.val ^ 2 - 1 = ‖(L⁻¹ unitTime).2‖ ^ 2 * K by linarith, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
  obtain ⟨y, hy, hyw⟩ := exists_norm_eq_inner_eq hE _ hs
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq hE (h3.trans hy.symm)
  refine ⟨L * (ofIsometry R * L),
    mul_mem hL (mul_mem (G.ofIsometry_mem_intervalSubgroup hR) hL), ?_⟩
  rw [mul_apply_eq_comp, hL.2.1.fst_apply, hL.2.1.inv_unitTime_fst, mul_apply_eq_comp,
    ofIsometry_apply]
  simp only [hRy, hyw]
  field_simp
  ring

/-!

### B.2. The constant is not negative

-/

/-- For `K < 0`, consider the transformations of the group which have determinant one and preserve
the interval. If one of them has a time dilation factor `h` with `h² < 1`, then another one has the
factor `2 h² - 1`, which is still positive. -/
lemma exists_unitTime_fst_eq_of_neg (hd : 3 ≤ d) (hK : K < 0) (hL : L ∈ G.intervalSubgroup K)
    (h1 : (L unitTime).1.val ^ 2 < 1) : ∃ M ∈ G.intervalSubgroup K,
      0 < (M unitTime).1.val ∧ (M unitTime).1.val = 2 * (L unitTime).1.val ^ 2 - 1 := by
  have hle : ∀ k, 2 * (L unitTime).1.val ^ 2 - 1 ≤ k → k ≤ 1 →
      |(L unitTime).1.val ^ 2 - k| ≤ |(L unitTime).1.val ^ 2 - 1| := by
    intro k h2 h3
    rw [abs_of_neg (by linarith : (L unitTime).1.val ^ 2 - 1 < 0), abs_le]
    constructor <;> linarith
  obtain ⟨M, hM, h2⟩ := G.exists_unitTime_fst_eq hd hK.ne hL (hle _ le_rfl (by linarith))
  refine ⟨M, hM, ?_, h2⟩
  by_contra hneg
  obtain ⟨N, hN, h0⟩ := G.exists_unitTime_fst_eq hd hK.ne hL (hle 0 (by linarith) zero_le_one)
  exact G.unitTime_fst_ne_zero hd hN.1 h0

/-- If a transformation of the group to a moving frame has determinant one and preserves the
interval `t² - K |x|²`, then `K` is not negative. -/
lemma nonneg_of_mem_intervalSubgroup (hd : 3 ≤ d) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) : 0 ≤ K := by
  by_contra! hK
  have h1 := hg.2.1.sq_sub_eq_one
  have h2 : (g unitTime).1.val ^ 2 < 1 := by
    nlinarith [mul_pos (neg_pos.2 hK) (pow_pos (norm_pos_iff.2 hv) 2)]
  obtain ⟨M, hM, h3, h4⟩ := G.exists_unitTime_fst_eq_of_neg hd hK hg h2
  obtain ⟨-, ⟨M', -, h5, rfl⟩, h6⟩ := not_bddAbove_iff.1 (Real.not_bddAbove_of_two_mul_le
    (S := {s | ∃ M ∈ G.intervalSubgroup K, 0 < (M unitTime).1.val ∧ 1 - (M unitTime).1.val = s})
    ⟨M, hM, h3, rfl⟩ (by linarith) (by
      rintro _ ⟨N, hN, h5, rfl⟩ h6
      obtain ⟨N', hN', h7, h8⟩ := G.exists_unitTime_fst_eq_of_neg hd hK hN (by nlinarith)
      exact ⟨_, ⟨N', hN', h7, rfl⟩, by nlinarith⟩)) 1
  linarith

/-!

### B.3. All velocities below the speed of light

-/

/-- For `K > 0`, consider the transformations of the group which have determinant one and preserve
the interval. If one of them has a time dilation factor `h` with `h² > 1`, then all factors between
`1` and `2 h² - 1` occur. -/
lemma exists_unitTime_fst_eq_of_pos (hd : 3 ≤ d) (hK : 0 < K) (hL : L ∈ G.intervalSubgroup K)
    (h1 : 1 < (L unitTime).1.val ^ 2) {k : ℝ} (h2 : 1 ≤ k)
    (h3 : k ≤ 2 * (L unitTime).1.val ^ 2 - 1) :
    ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val = k := by
  refine G.exists_unitTime_fst_eq hd hK.ne' hL ?_
  rw [abs_of_pos (by linarith : 0 < (L unitTime).1.val ^ 2 - 1), abs_le]
  constructor <;> linarith

/-- For `K > 0`, the time dilation factors are unbounded if the group has a transformation of
determinant one to a moving frame which preserves the interval. -/
lemma exists_lt_unitTime_fst (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (k : ℝ) : ∃ M ∈ G.intervalSubgroup K, k < (M unitTime).1.val := by
  have h1 := hg.2.1.sq_sub_eq_one
  have h2 : 1 < (g unitTime).1.val ^ 2 := by
    nlinarith [mul_pos hK (pow_pos (norm_pos_iff.2 hv) 2)]
  obtain ⟨M, hM, h3⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hg h2 (by linarith) le_rfl
  obtain ⟨-, ⟨M', hM', rfl⟩, h4⟩ := not_bddAbove_iff.1 (Real.not_bddAbove_of_two_mul_le
    (S := {s | ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val - 1 = s})
    ⟨M, hM, rfl⟩ (by linarith) (by
      rintro _ ⟨N, hN, rfl⟩ h5
      obtain ⟨N', hN', h6⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hN (by nlinarith)
        (by nlinarith) le_rfl
      exact ⟨_, ⟨N', hN', rfl⟩, by nlinarith⟩)) (k - 1)
  exact ⟨M', hM', by linarith⟩

/-- Suppose that `K > 0` and that the group has a transformation of determinant one to a moving
frame which preserves the interval. Then the unit of time is transformed to every event in the
future whose interval is one. -/
lemma exists_apply_unitTime_eq (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) {p : TimeAndSpace d} (hp : interval K p = 1)
    (hp0 : 0 < p.1.val) : ∃ M ∈ G.intervalSubgroup K, M unitTime = p := by
  have hp1 : 1 ≤ p.1.val := by
    rw [interval_eq] at hp
    nlinarith [mul_nonneg hK.le (sq_nonneg ‖p.2‖)]
  obtain ⟨M, hM, h1⟩ := G.exists_lt_unitTime_fst hd hK hg hv p.1.val
  obtain ⟨M', hM', h2⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hM (by nlinarith) hp1
    (by nlinarith)
  have h3 : ‖(M' unitTime).2‖ = ‖p.2‖ :=
    norm_eq_of_interval_eq hK.ne' (by rw [hM'.2.1, interval_unitTime, hp]) h2
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq (two_le_finrank_space hd) h3
  refine ⟨ofIsometry R * M', mul_mem (G.ofIsometry_mem_intervalSubgroup hR) hM', ?_⟩
  rw [mul_apply_eq_comp, ofIsometry_apply, hRy]
  exact Prod.ext (Time.ext h2) rfl

/-!

## C. No other velocities

-/

/-- If a transformation of the group to a moving frame has determinant one and preserves the
interval `t² - K |x|²` with `K > 0`, then no transformation of the group leads to a frame faster
than the speed of light `1 / √K`. -/
lemma interval_unitTime_nonneg (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (hL : L ∈ G.toSubgroup) :
    0 ≤ interval K (L unitTime) := by
  rw [interval_eq]
  by_contra! hq
  obtain ⟨t, ht⟩ : ∃ t, t = (L unitTime).1.val := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (L unitTime).2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = K * ‖u‖ ^ 2 := ⟨_, rfl⟩
  rw [← ht, ← hu, ← hN] at hq
  have hN0 : 0 < N := by nlinarith [sq_nonneg t]
  have hD : 0 < N ^ 2 - N * t ^ 2 := by nlinarith
  set r := √(N ^ 2 - N * t ^ 2)
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hr2 : r ^ 2 = N ^ 2 - N * t ^ 2 := Real.sq_sqrt hD.le
  obtain ⟨M, hM, hMe⟩ := G.exists_apply_unitTime_eq hd hK hg hv
    (p := (⟨N / r⟩, (t / r) • u)) (by
      simp only [interval_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      rw [show K * (t ^ 2 / r ^ 2 * ‖u‖ ^ 2) = t ^ 2 / r ^ 2 * N by rw [hN]; ring,
        show N ^ 2 / r ^ 2 - t ^ 2 / r ^ 2 * N = (N ^ 2 - N * t ^ 2) / r ^ 2 by ring, ← hr2]
      exact div_self (by positivity)) (by positivity)
  -- a clock at rest would tick at one instant in the frame reached by `M⁻¹ * L`
  refine G.unitTime_fst_ne_zero hd (mul_mem (inv_mem hM.1) hL) ?_
  rw [mul_apply_eq_comp, hM.2.1.inv.fst_apply, inv_inv, hMe, ← ht, ← hu]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hN]
  ring

/-- If a transformation of the group to a moving frame has determinant one and preserves the
interval `t² - K |x|²` with `K > 0`, then no transformation of the group leads to a frame moving
with the speed of light `1 / √K`. -/
lemma interval_unitTime_ne_zero (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (hL : L ∈ G.toSubgroup) :
    interval K (L unitTime) ≠ 0 := by
  intro hq
  have hE := two_le_finrank_space hd
  obtain ⟨z, hz, hvz⟩ := exists_ne_zero_inner_eq_zero hE (L unitTime).2
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h3K : (√(3 / K)) ^ 2 = 3 / K := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM, hMe⟩ := G.exists_apply_unitTime_eq hd hK hg hv
    (p := (⟨2⟩, (√(3 / K) / ‖z‖) • z)) (by
      simp only [interval_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, h3K]
      field_simp
      norm_num) (by norm_num)
  have h1 : (M⁻¹ (L unitTime)).1.val = 2 * (L unitTime).1.val := by
    rw [hM.2.1.inv.fst_apply, inv_inv, hMe]
    simp only [inner_smul_right, hvz]
    ring
  have h2 : ‖(M⁻¹ (L unitTime)).2‖ = ‖((2 : ℝ) • L unitTime).2‖ :=
    norm_eq_of_interval_eq hK.ne' (by rw [hM.2.1.inv, interval_smul, hq, mul_zero]) h1
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq hE h2
  -- two frames with the same velocity would have clocks running at different rates
  have h3 := (G.exists_eq_mul_ofIsometry (L := ofIsometry R * (M⁻¹ * L)) (M := L) (s := 2)
    (mul_mem (G.ofIsometry_mem hR) (mul_mem (inv_mem hM.1) hL)) hL (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ofIsometry_apply, hRy]
      exact Prod.ext (Time.ext h1) rfl)).1
  norm_num at h3

/-- If a transformation of the group to a moving frame has determinant one and preserves the
interval `t² - K |x|²` with `K > 0`, then every transformation of the group has these two
properties, and preserves the direction of time. -/
lemma mem_intervalSubgroup_of_mem (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (hL : L ∈ G.toSubgroup) :
    L ∈ G.intervalSubgroup K ∧ 0 < (L unitTime).1.val := by
  set q := interval K (L unitTime) with hq'
  have hq : 0 < q := (G.interval_unitTime_nonneg hd hK hg hv hL).lt_of_ne
    (G.interval_unitTime_ne_zero hd hK hg hv hL).symm
  obtain ⟨s, hs2, hsp⟩ : ∃ s : ℝ, s ^ 2 = q ∧ 0 < s⁻¹ * (L unitTime).1.val := by
    rcases lt_or_gt_of_ne (G.unitTime_fst_ne_zero hd hL) with h | h
    · exact ⟨-√q, by rw [neg_sq, Real.sq_sqrt hq.le], mul_pos_of_neg_of_neg
        (inv_lt_zero.2 (neg_neg_of_pos (Real.sqrt_pos.2 hq))) h⟩
    · exact ⟨√q, Real.sq_sqrt hq.le, by positivity⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hsp
  obtain ⟨M, hM, hMe⟩ := G.exists_apply_unitTime_eq hd hK hg hv (p := s⁻¹ • L unitTime) (by
    rw [interval_smul, inv_pow, hs2, ← hq', inv_mul_cancel₀ hq.ne']) hsp
  obtain ⟨h1, R, hdet, hR⟩ := G.exists_eq_mul_ofIsometry hL hM.1 (s := s) (by
    rw [hMe, smul_inv_smul₀ hs0])
  rw [h1, inv_one, one_mul] at hsp
  exact ⟨by rw [hR]; exact mul_mem hM (G.ofIsometry_mem_intervalSubgroup hdet), hsp⟩

end KinematicalGroup
