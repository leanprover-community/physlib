/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.InvariantInterval
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation

/-!

# The classification of the kinematical groups

In three or more space dimensions, a kinematical group consists of the rotations, of the products of
rotations and Galilean boosts, or of the restricted Lorentz transformations.

## i. Overview

The Lorentz transformations are usually derived from the constancy of the speed of light. Ignatowski
observed in 1910 that no assumption about light is needed. The principle of relativity and the
symmetry of space essentially leave only the Galilean and the Lorentz transformations. Gorini gave
this observation a precise form as a classification of groups. This module proves the classification
for a `KinematicalGroup d` with `3 ≤ d`. This includes the physical case of three space dimensions.

If the group has no moving frames, then it consists of the rotations. Otherwise the proof starts
from the interval `t² - K |x|²` found in
`PhyslibAlpha.Relativity.KinematicalGroup.InvariantInterval`. Two transformations with the same
velocity differ by a rotation, so that a kinematical group is determined by the velocities which it
contains. If a transformation is followed by a rotation and the same transformation, then the time
dilation of the product takes all values in a certain range as the rotation varies. Repeating this
gives all velocities allowed by the interval.

- For `K < 0` some product turns the time axis into a direction of space. This contradicts
  `KinematicalGroup.unitTime_fst_ne_zero`.
- For `K = 0` the group consists of the products of rotations and Galilean boosts.
- For `K > 0` the group is the restricted Lorentz group with the speed of light `1 / √K`.

## ii. Key results

- `KinematicalGroup.eq_galilean_of_mem` : A group with one Galilean transformation to a moving
  frame is the Galilean one.
- `KinematicalGroup.eq_lorentz_of_mem` : A group with one Lorentz transformation to a moving frame
  is the Lorentz one.
- `KinematicalGroup.ignatowski_theorem` : The classification.

## iii. Table of contents

- A. Groups with a Galilean transformation
- B. Velocities allowed by an interval
  - B.1. Time dilations of products
  - B.2. The constant is not negative
  - B.3. All velocities below the speed of light
- C. Groups with a Lorentz transformation
  - C.1. No other velocities
  - C.2. The group is the restricted Lorentz group
- D. The classification

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Theorem 1,
  p. 152. The proof given here is different. <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]
* J.-Ph. Anker and F. Ziegler, Relativity without light: a new proof of Ignatowski's theorem,
  J. Geom. Phys. 158 (2020), 103871. The introduction describes Ignatowski's observation. Theorem 1
  there includes reflections and time reversal, which gives further groups.
  <https://arxiv.org/pdf/2007.09301#page=2> [ref: Anker:2020]

-/

@[expose] public section

open InnerProductSpace LinearFrameTransformation

namespace KinematicalGroup

variable {d : ℕ} (G : KinematicalGroup d) {K : ℝ} {L g : LinearFrameTransformation d}

/-- A set of real numbers is unbounded above if it contains a positive number, and with every
positive number another one at least twice as large. -/
private lemma exists_lt_of_two_mul_le {S : Set ℝ} {a : ℝ} (ha : a ∈ S) (ha0 : 0 < a)
    (h : ∀ x ∈ S, 0 < x → ∃ y ∈ S, 2 * x ≤ y) (b : ℝ) : ∃ y ∈ S, b < y := by
  by_contra! hb
  have hS : BddAbove S := ⟨b, hb⟩
  have h1 := le_csSup hS ha
  obtain ⟨x, hx, h2⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (show sSup S / 2 < sSup S by linarith)
  obtain ⟨y, hy, h3⟩ := h x hx (by linarith)
  linarith [le_csSup hS hy]

/-!

## A. Groups with a Galilean transformation

-/

/-- If the group contains a Galilean transformation to a frame of speed `s`, then it contains
Galilean transformations to all velocities up to the speed `2 s`. -/
lemma exists_galilean_of_norm_le (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup ⊓ galileanSubgroup d)
    {v : Space d} (hv : ‖v‖ ≤ 2 * ‖(L unitTime).2‖) :
    ∃ M ∈ G.toSubgroup ⊓ galileanSubgroup d, M unitTime = (1, v) := by
  have hrot : ∀ {R : Space d ≃ₗᵢ[ℝ] Space d}, LinearMap.det R.toLinearMap = 1 →
      ofIsometry R ∈ G.toSubgroup ⊓ galileanSubgroup d := fun {R} hR =>
    ⟨G.ofIsometry_mem hR, mem_galileanSubgroup_iff.2
      ⟨IsGalilean.ofIsometry R, (det_ofIsometry_eq_one_iff R).2 hR⟩⟩
  have hE : 2 ≤ Module.finrank ℝ (Space d) := by rw [Space.finrank_eq_dim]; omega
  have hgal := (mem_galileanSubgroup_iff.1 hL.2).1
  have hLe := hgal.apply_unitTime
  set u := (L unitTime).2
  obtain ⟨y, hy, hyu⟩ := exists_norm_eq_inner_eq hE u (s := ‖v‖ ^ 2 / 2 - ‖u‖ ^ 2) (by
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg v, norm_nonneg u])
  have hz := hgal.inv.norm_eq y
  obtain ⟨R, hR, hRu⟩ := exists_rotation_apply_eq hE (hy.symm.trans hz.symm)
  have h1 : (L * (ofIsometry R * L)) unitTime = (1, u + y) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hLe, ofIsometry_apply]
    simp only [hRu]
    rw [show ((1 : Time), (L⁻¹ (0, y)).2) = unitTime + (0, (L⁻¹ (0, y)).2) by ext <;> simp,
      ← hgal.inv.apply_simultaneous, map_add, apply_inv_apply, hLe]
    ext <;> simp
  have h2 : ‖u + y‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_comm, hyu, hy]
    ring
  obtain ⟨R', hR', hRv⟩ := exists_rotation_apply_eq hE h2
  exact ⟨ofIsometry R' * (L * (ofIsometry R * L)),
    mul_mem (hrot hR') (mul_mem hL (mul_mem (hrot hR) hL)),
    by rw [mul_apply_eq_comp, h1, ofIsometry_apply, hRv]⟩

/-- If the group contains a Galilean transformation to a moving frame, then it contains Galilean
transformations to all velocities. -/
lemma exists_galilean_apply_unitTime (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup ⊓ galileanSubgroup d)
    (hv : (g unitTime).2 ≠ 0) (v : Space d) :
    ∃ M ∈ G.toSubgroup ⊓ galileanSubgroup d, M unitTime = (1, v) := by
  obtain ⟨-, ⟨M, hM, rfl⟩, h1⟩ := exists_lt_of_two_mul_le
    (S := {s | ∃ M ∈ G.toSubgroup ⊓ galileanSubgroup d, ‖(M unitTime).2‖ = s})
    ⟨g, hg, rfl⟩ (norm_pos_iff.2 hv) (by
      rintro _ ⟨M, hM, rfl⟩ -
      obtain ⟨M', hM', h2⟩ := G.exists_galilean_of_norm_le hd hM
        (v := (2 : ℝ) • (M unitTime).2) (by rw [norm_smul, Real.norm_ofNat])
      exact ⟨_, ⟨M', hM', rfl⟩, by rw [h2, norm_smul, Real.norm_ofNat]⟩) ‖v‖
  exact G.exists_galilean_of_norm_le hd hM (by linarith [norm_nonneg v])

/-- A kinematical group which contains a Galilean transformation to a moving frame is the
Galilean one. -/
lemma eq_galilean_of_mem (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup ⊓ galileanSubgroup d)
    (hv : (g unitTime).2 ≠ 0) : G = KinematicalGroup.galilean d := by
  refine KinematicalGroup.ext (le_antisymm (fun L hL => ?_) fun L hL => ?_)
  · have ht := G.unitTime_fst_ne_zero hd hL
    obtain ⟨M, hM, hMe⟩ := G.exists_galilean_apply_unitTime hd hg hv
      ((L unitTime).1.val⁻¹ • (L unitTime).2)
    obtain ⟨-, R, hR, rfl⟩ := G.exists_eq_mul_ofIsometry hL hM.1 (s := (L unitTime).1.val) (by
      rw [hMe]; ext <;> simp [ht])
    exact mul_mem hM.2
      (mem_galileanSubgroup_iff.2 ⟨IsGalilean.ofIsometry R, (det_ofIsometry_eq_one_iff R).2 hR⟩)
  · obtain ⟨M, hM, hMe⟩ := G.exists_galilean_apply_unitTime hd hg hv (L unitTime).2
    have h1 : (M⁻¹ * L) unitTime = unitTime := by
      rw [mul_apply_eq_comp, (mem_galileanSubgroup_iff.1 hL).1.apply_unitTime, ← hMe,
        inv_apply_apply]
    have h2 := (KinematicalGroup.galilean d).mem_rotationSubgroup_of_rest (M⁻¹ * L)
      (mul_mem (inv_mem hM.2) hL) (by rw [h1, unitTime_snd])
    rw [← mul_inv_cancel_left M L]
    exact mul_mem hM.1 (G.rotationSubgroup_le h2)

/-!

## B. Velocities allowed by an interval

-/

/-!

### B.1. Time dilations of products

-/

/-- Suppose that the interval is preserved for some `K ≠ 0`. If a transformation with time dilation
factor `h` is applied twice with a rotation in between, then a suitable rotation gives any time
dilation factor between `1` and `2 h² - 1`. -/
lemma exists_unitTime_fst_eq (hd : 3 ≤ d) (hK : K ≠ 0) (hL : L ∈ G.intervalSubgroup K) {k : ℝ}
    (hk : |(L unitTime).1.val ^ 2 - k| ≤ |(L unitTime).1.val ^ 2 - 1|) :
    ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val = k := by
  have hE : 2 ≤ Module.finrank ℝ (Space d) := by rw [Space.finrank_eq_dim]; omega
  have h1 := hL.2.1.sq_sub_eq_one
  have h2 := hL.2.1.inv.sq_sub_eq_one
  rw [hL.2.1.inv_unitTime_fst] at h2
  have h3 : ‖(L unitTime).2‖ = ‖(L⁻¹ unitTime).2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact mul_left_cancel₀ hK (by linarith)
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

/-- For `K < 0`, a time dilation factor `h` with `h² < 1` leads to the factor `2 h² - 1`,
which is still positive. -/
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

/-- If a transformation of the group to a moving frame preserves the interval `t² - K |x|²`, then
`K` is not negative. -/
lemma nonneg_of_mem_intervalSubgroup (hd : 3 ≤ d) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) : 0 ≤ K := by
  by_contra! hK
  have h1 := hg.2.1.sq_sub_eq_one
  have h2 : (g unitTime).1.val ^ 2 < 1 := by
    nlinarith [mul_pos (neg_pos.2 hK) (pow_pos (norm_pos_iff.2 hv) 2)]
  obtain ⟨M, hM, h3, h4⟩ := G.exists_unitTime_fst_eq_of_neg hd hK hg h2
  obtain ⟨-, ⟨M', -, h5, rfl⟩, h6⟩ := exists_lt_of_two_mul_le
    (S := {s | ∃ M ∈ G.intervalSubgroup K, 0 < (M unitTime).1.val ∧ 1 - (M unitTime).1.val = s})
    ⟨M, hM, h3, rfl⟩ (by linarith) (by
      rintro _ ⟨N, hN, h5, rfl⟩ h6
      obtain ⟨N', hN', h7, h8⟩ := G.exists_unitTime_fst_eq_of_neg hd hK hN (by nlinarith)
      exact ⟨_, ⟨N', hN', h7, rfl⟩, by nlinarith⟩) 1
  linarith

/-!

### B.3. All velocities below the speed of light

-/

/-- For `K > 0`, a time dilation factor `h` with `h² > 1` leads to all factors between `1` and
`2 h² - 1`. -/
lemma exists_unitTime_fst_eq_of_pos (hd : 3 ≤ d) (hK : 0 < K) (hL : L ∈ G.intervalSubgroup K)
    (h1 : 1 < (L unitTime).1.val ^ 2) {k : ℝ} (h2 : 1 ≤ k)
    (h3 : k ≤ 2 * (L unitTime).1.val ^ 2 - 1) :
    ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val = k := by
  refine G.exists_unitTime_fst_eq hd hK.ne' hL ?_
  rw [abs_of_pos (by linarith : 0 < (L unitTime).1.val ^ 2 - 1), abs_le]
  constructor <;> linarith

/-- For `K > 0`, the time dilation factors are unbounded if the group has a transformation to a
moving frame which preserves the interval. -/
lemma exists_lt_unitTime_fst (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (k : ℝ) : ∃ M ∈ G.intervalSubgroup K, k < (M unitTime).1.val := by
  have h1 := hg.2.1.sq_sub_eq_one
  have h2 : 1 < (g unitTime).1.val ^ 2 := by
    nlinarith [mul_pos hK (pow_pos (norm_pos_iff.2 hv) 2)]
  obtain ⟨M, hM, h3⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hg h2 (by linarith) le_rfl
  obtain ⟨-, ⟨M', hM', rfl⟩, h4⟩ := exists_lt_of_two_mul_le
    (S := {s | ∃ M ∈ G.intervalSubgroup K, (M unitTime).1.val - 1 = s})
    ⟨M, hM, rfl⟩ (by linarith) (by
      rintro _ ⟨N, hN, rfl⟩ h5
      obtain ⟨N', hN', h6⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hN (by nlinarith)
        (by nlinarith) le_rfl
      exact ⟨_, ⟨N', hN', rfl⟩, by nlinarith⟩) (k - 1)
  exact ⟨M', hM', by linarith⟩

/-- Suppose that `K > 0` and that the group has a transformation to a moving frame which preserves
the interval. Then the unit of time is transformed to every event in the future whose interval is
one. -/
lemma exists_apply_unitTime_eq (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) {p : TimeAndSpace d} (hp : interval K p = 1)
    (hp0 : 0 < p.1.val) : ∃ M ∈ G.intervalSubgroup K, M unitTime = p := by
  rw [interval_eq] at hp
  have hp1 : 1 ≤ p.1.val := by nlinarith [mul_nonneg hK.le (sq_nonneg ‖p.2‖)]
  obtain ⟨M, hM, h1⟩ := G.exists_lt_unitTime_fst hd hK hg hv p.1.val
  obtain ⟨M', hM', h2⟩ := G.exists_unitTime_fst_eq_of_pos hd hK hM (by nlinarith) hp1
    (by nlinarith)
  have h3 := hM'.2.1.sq_sub_eq_one
  rw [h2] at h3
  have h4 : ‖(M' unitTime).2‖ = ‖p.2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact mul_left_cancel₀ hK.ne' (by linarith)
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq (by rw [Space.finrank_eq_dim]; omega) h4
  refine ⟨ofIsometry R * M', mul_mem (G.ofIsometry_mem_intervalSubgroup hR) hM', ?_⟩
  rw [mul_apply_eq_comp, ofIsometry_apply, hRy]
  exact Prod.ext (Time.ext h2) rfl

/-!

## C. Groups with a Lorentz transformation

### C.1. No other velocities

-/

/-- No transformation of the group leads to a frame faster than light. -/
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

/-- No transformation of the group leads to a frame moving with the speed of light. -/
lemma interval_unitTime_ne_zero (hd : 3 ≤ d) (hK : 0 < K) (hg : g ∈ G.intervalSubgroup K)
    (hv : (g unitTime).2 ≠ 0) (hL : L ∈ G.toSubgroup) :
    interval K (L unitTime) ≠ 0 := by
  intro hq
  have hE : 2 ≤ Module.finrank ℝ (Space d) := by rw [Space.finrank_eq_dim]; omega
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
  have h2 := hM.2.1.inv (L unitTime)
  rw [hq, interval_eq, h1] at h2
  rw [interval_eq] at hq
  have h3 : ‖(M⁻¹ (L unitTime)).2‖ = ‖(2 : ℝ) • (L unitTime).2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul, mul_pow]
    apply mul_left_cancel₀ hK.ne'
    rw [Real.norm_eq_abs, sq_abs]
    linear_combination -h2 + 4 * hq
  obtain ⟨R, hR, hRy⟩ := exists_rotation_apply_eq hE h3
  -- two frames with the same velocity would have clocks running at different rates
  have h4 := (G.exists_eq_mul_ofIsometry (L := ofIsometry R * (M⁻¹ * L)) (M := L) (s := 2)
    (mul_mem (G.ofIsometry_mem hR) (mul_mem (inv_mem hM.1) hL)) hL (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ofIsometry_apply, hRy]
      exact Prod.ext (Time.ext h1) rfl)).1
  norm_num at h4

/-- For `K > 0`, every transformation of the group preserves the interval `t² - K |x|²` and the
direction of time, and has determinant one. -/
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
    simp only [interval_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Time.smul_real_val,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hs2]
    rw [show q⁻¹ * (L unitTime).1.val ^ 2 - K * (q⁻¹ * ‖(L unitTime).2‖ ^ 2) = q⁻¹ * q by
      rw [hq', interval_eq]; ring]
    exact inv_mul_cancel₀ hq.ne') hsp
  obtain ⟨h1, R, hdet, hR⟩ := G.exists_eq_mul_ofIsometry hL hM.1 (s := s) (by
    rw [hMe, smul_inv_smul₀ hs0])
  rw [h1, inv_one, one_mul] at hsp
  exact ⟨by rw [hR]; exact mul_mem hM (G.ofIsometry_mem_intervalSubgroup hdet), hsp⟩

/-!

### C.2. The group is the restricted Lorentz group

-/

/-- A kinematical group which contains a Lorentz transformation to a moving frame, with speed of
light `c`, is the Lorentz one. The transformation may reverse the direction of time. -/
lemma eq_lorentz_of_mem (hd : 3 ≤ d) {c : SpeedOfLight}
    (hg : g ∈ G.intervalSubgroup (1 / c.val ^ 2)) (hv : (g unitTime).2 ≠ 0) :
    G = KinematicalGroup.lorentz d c := by
  have hK : 0 < 1 / c.val ^ 2 := one_div_pos.2 (pow_pos c.pos 2)
  refine KinematicalGroup.ext (le_antisymm (fun L hL => ?_) fun L hL => ?_)
  · obtain ⟨h1, h2⟩ := G.mem_intervalSubgroup_of_mem hd hK hg hv hL
    exact mem_lorentzSubgroup_iff.2 ⟨h1.2.1, h2, h1.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := mem_lorentzSubgroup_iff.1 hL
    obtain ⟨M, hM, hMe⟩ := G.exists_apply_unitTime_eq hd hK hg hv
      (by rw [h1, interval_unitTime]) h2
    obtain ⟨R, hR⟩ := (hM.2.1.inv.mul h1).exists_eq_ofIsometry hK.ne'
      (by rw [mul_apply_eq_comp, ← hMe, inv_apply_apply])
    have h4 : LinearEquiv.det (ofIsometry R) = 1 := by
      rw [← hR, map_mul, map_inv, hM.2.2, h3, inv_one, one_mul]
    rw [← mul_inv_cancel_left M L, hR]
    exact mul_mem hM.1 (G.ofIsometry_mem ((det_ofIsometry_eq_one_iff R).1 h4))

/-!

## D. The classification

-/

/-- Suppose that a transformation to a moving frame is its own inverse and has determinant one, and
that its time dilation factor is `1` or `-1`. Then the group contains a Galilean transformation to
a moving frame. -/
lemma exists_mem_galilean_of_involutive (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup)
    (hgg : Function.Involutive g) (hdet : LinearEquiv.det g = 1) (hv : (g unitTime).2 ≠ 0)
    (h1 : (g unitTime).1.val ^ 2 = 1) :
    ∃ M ∈ G.toSubgroup ⊓ galileanSubgroup d, (M unitTime).2 ≠ 0 := by
  obtain ⟨h2, h3⟩ := G.apply_of_involutive_of_sq_eq_one hd hg hgg h1
  rcases sq_eq_one_iff.1 h1 with h | h
  · exact ⟨g, ⟨hg, mem_galileanSubgroup_iff.2
      ⟨⟨fun p => Time.ext (by rw [h2, h, mul_one]), h3⟩, hdet⟩⟩, hv⟩
  · obtain ⟨R, hR, hRv, -⟩ := exists_rotation_apply_eq_neg
      (by rw [Space.finrank_eq_dim]; omega) (g unitTime).2
    have h4 : IsGalilean (g * (ofIsometry R * g)) := by
      refine ⟨fun p => Time.ext ?_, fun x => ?_⟩
      · rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, ofIsometry_apply, h2 p, h]
        ring
      · have h5 : g (0, x) = (0, (g (0, x)).2) :=
          Prod.ext (Time.ext (by rw [h2, Time.zero_val, zero_mul])) rfl
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h5, ofIsometry_apply, h3, R.norm_map, h3]
    refine ⟨g * (ofIsometry R * g), ⟨mul_mem hg (mul_mem (G.ofIsometry_mem hR) hg),
      mem_galileanSubgroup_iff.2 ⟨h4, by
        rw [map_mul, map_mul, hdet, (det_ofIsometry_eq_one_iff R).2 hR, one_mul, one_mul]⟩⟩, ?_⟩
    have h6 : ofIsometry R (g unitTime) = -(2 : ℝ) • unitTime - g unitTime := by
      rw [ofIsometry_apply, hRv]
      refine Prod.ext (Time.ext ?_) ?_
      · simp only [Prod.fst_sub, Prod.smul_fst, unitTime_fst, Time.sub_val, Time.smul_real_val,
          Time.one_val, h]
        norm_num
      · simp
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h6, map_sub, map_smul, hgg unitTime]
    simpa using hv

/-- **Ignatowski's theorem**, in the form given by Gorini. In three or more space dimensions, a
kinematical group consists of the rotations of space, of the products of rotations and Galilean
boosts, or of the restricted Lorentz transformations for some speed of light `c`. No postulate
about light is used, and the invariant speed `c` in the last case is a conclusion. -/
theorem ignatowski_theorem (hd : 3 ≤ d) (G : KinematicalGroup d) :
    G = KinematicalGroup.rotations d ∨ G = KinematicalGroup.galilean d ∨
      ∃ c : SpeedOfLight, G = KinematicalGroup.lorentz d c := by
  by_cases hrest : ∀ L ∈ G.toSubgroup, (L unitTime).2 = 0
  · exact Or.inl (KinematicalGroup.ext (Subgroup.ext fun L =>
      ⟨fun hL => G.mem_rotationSubgroup_of_rest L hL (hrest L hL),
        fun hL => G.rotationSubgroup_le hL⟩))
  push Not at hrest
  obtain ⟨L, hL, hLv⟩ := hrest
  obtain ⟨g, hg, hv, hgg, hdet⟩ := G.exists_involutive hd hL hLv
  have h1 := G.preservesInterval_of_involutive hd hg hgg hv
  set K := ((g unitTime).1.val ^ 2 - 1) / ‖(g unitTime).2‖ ^ 2 with hKdef
  rcases (G.nonneg_of_mem_intervalSubgroup hd ⟨hg, h1, hdet⟩ hv).eq_or_lt with hK | hK
  · have h2 := (div_eq_zero_iff.1 (hKdef.symm.trans hK.symm)).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
    obtain ⟨M, hM, hMv⟩ := G.exists_mem_galilean_of_involutive hd hg hgg hdet hv (by linarith)
    exact Or.inr (Or.inl (G.eq_galilean_of_mem hd hM hMv))
  · have hc : 1 / (1 / √K) ^ 2 = K := by
      rw [div_pow, Real.sq_sqrt hK.le]
      field_simp
    exact Or.inr (Or.inr ⟨⟨1 / √K, by positivity⟩,
      G.eq_lorentz_of_mem hd (by rw [hc]; exact ⟨hg, h1, hdet⟩) hv⟩)

end KinematicalGroup
