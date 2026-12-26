/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation

/-!

# The invariant interval of a kinematical group

A kinematical group with moving frames contains a transformation to a moving frame which is its own
inverse, and this transformation preserves an interval `t² - K |x|²`.

## i. Overview

This module is about a kinematical group in three or more space dimensions. Suppose that it
contains a transformation `L` to a moving frame. Go back to the original frame with `L⁻¹`, rotate
by a half-turn `R` which reverses the velocity of the new frame, and return with `L`. The result
`g = L R L⁻¹` is a transformation between two frames in relative motion, and `g` is its own
inverse. The two frames therefore see each other in the same way.

A transformation of the group maps displacements orthogonal to the motion to simultaneous
displacements orthogonal to the motion, and multiplies their lengths by a common factor. This
follows from the rotations about the direction of motion. For `g` the factor is one, because `g`
is its own inverse. Hence `g` preserves the interval `t² - K |x|²` for one constant `K`, which is
determined by the time dilation and the velocity of `g`.

## ii. Key results

- `KinematicalGroup.intervalSubgroup` : The transformations of the group which preserve the interval
  with constant `K`.
- `KinematicalGroup.unitTime_fst_ne_zero` : The time between two ticks of a clock at rest is not
  zero in any other frame.
- `KinematicalGroup.orthogonal_of_orthogonal` : Displacements orthogonal to the motion stay
  simultaneous and orthogonal to the motion.
- `KinematicalGroup.exists_involutive` : A group with moving frames contains a transformation to a
  moving frame which is its own inverse.
- `KinematicalGroup.preservesInterval_of_involutive` : Such a transformation preserves an interval.

## iii. Table of contents

- A. The transformations of the group preserving an interval
- B. Displacements orthogonal to the motion
- C. Transformations which are their own inverse
  - C.1. Existence
  - C.2. Their action on time and space
  - C.3. The invariant interval

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Section 4.
  The proof given here is different.
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

open InnerProductSpace LinearFrameTransformation

namespace KinematicalGroup

variable {d : ℕ} (G : KinematicalGroup d) {K : ℝ} {L : LinearFrameTransformation d}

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

## B. Displacements orthogonal to the motion

-/

/-- The time between two ticks of a clock at rest is not zero in any other frame. -/
lemma unitTime_fst_ne_zero (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) : (L unitTime).1.val ≠ 0 := by
  intro h
  obtain ⟨R, hR, hRu, -⟩ := exists_rotation_apply_eq_neg
    (by rw [Space.finrank_eq_dim]; omega) (L unitTime).2
  have h1 : (L⁻¹ * ofIsometry R * L) unitTime = -unitTime := by
    have h2 : ofIsometry R (L unitTime) = -(L unitTime) := by
      ext
      · simp [h]
      · simp [hRu]
    simp only [mul_apply_eq_comp, h2, map_neg, inv_apply_apply]
  have h2 := G.apply_unitTime_eq_self (mul_mem (mul_mem (inv_mem hL) (G.ofIsometry_mem hR)) hL)
    (by simp [h1])
  rw [h1] at h2
  have h3 := congrArg (fun p => p.1.val) h2
  norm_num at h3

/-- A rotation about the direction of motion, seen from the other frame, is an isometry which
fixes the velocity. -/
lemma exists_conj_rotation (hL : L ∈ G.toSubgroup) {D : Space d ≃ₗᵢ[ℝ] Space d}
    (hD : LinearMap.det D.toLinearMap = 1) (hw : D (L⁻¹ unitTime).2 = (L⁻¹ unitTime).2) :
    ∃ D' : Space d ≃ₗᵢ[ℝ] Space d, D' (L unitTime).2 = (L unitTime).2 ∧
      ∀ x : Space d, L (0, D x) = ((L (0, x)).1, D' (L (0, x)).2) := by
  have h1 : (L * ofIsometry D * L⁻¹) unitTime = unitTime := by
    have h2 : ofIsometry D (L⁻¹ unitTime) = L⁻¹ unitTime := Prod.ext rfl hw
    simp only [mul_apply_eq_comp, h2, apply_inv_apply]
  obtain ⟨D', -, hD'⟩ := G.exists_eq_ofIsometry
    (mul_mem (mul_mem hL (G.ofIsometry_mem hD)) (inv_mem hL)) (by simp [h1])
  have h2 : ∀ p, L (ofIsometry D p) = ofIsometry D' (L p) := fun p => by
    rw [← hD']
    simp only [mul_apply_eq_comp, inv_apply_apply]
  refine ⟨D', ?_, fun x => by simpa using h2 (0, x)⟩
  have h3 := h2 unitTime
  rw [ofIsometry_unitTime] at h3
  exact (congrArg Prod.snd h3).symm

/-- Displacements orthogonal to the motion stay simultaneous and orthogonal to the motion. -/
lemma orthogonal_of_orthogonal (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) {x : Space d}
    (hx : ⟪(L⁻¹ unitTime).2, x⟫_ℝ = 0) :
    (L (0, x)).1 = 0 ∧ ⟪(L unitTime).2, (L (0, x)).2⟫_ℝ = 0 := by
  obtain ⟨D, hD, hDw, hDx⟩ := exists_rotation_apply_eq_of_orthogonal
    (by simpa using hd) hx (y := -x) (by rw [inner_neg_right, hx, neg_zero]) (norm_neg x).symm
  obtain ⟨D', hD'u, h⟩ := G.exists_conj_rotation hL hD hDw
  have h1 := h x
  rw [hDx, show ((0 : Time), -x) = -(0, x) by simp, map_neg] at h1
  have h2 := congrArg (fun p => p.1.val) h1
  have h3 := congrArg Prod.snd h1
  simp only [Prod.fst_neg, Prod.snd_neg, Time.neg_val] at h2 h3
  refine ⟨by ext; simp only [Time.zero_val]; linarith, ?_⟩
  have h4 := D'.inner_map_map (L unitTime).2 (L (0, x)).2
  rw [hD'u, ← h3, inner_neg_right] at h4
  linarith

/-- Two displacements orthogonal to the motion which have the same length in one frame have the
same length in the other. -/
lemma norm_eq_norm_of_orthogonal (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) {x y : Space d}
    (hx : ⟪(L⁻¹ unitTime).2, x⟫_ℝ = 0) (hy : ⟪(L⁻¹ unitTime).2, y⟫_ℝ = 0) (hxy : ‖x‖ = ‖y‖) :
    ‖(L (0, x)).2‖ = ‖(L (0, y)).2‖ := by
  obtain ⟨D, hD, hDw, hDx⟩ := exists_rotation_apply_eq_of_orthogonal (by simpa using hd) hx hy hxy
  obtain ⟨D', -, h⟩ := G.exists_conj_rotation hL hD hDw
  rw [← hDx, h x, D'.norm_map]

/-!

## C. Transformations which are their own inverse

### C.1. Existence

-/

/-- A kinematical group with moving frames contains a transformation to a moving frame which is
its own inverse. -/
lemma exists_involutive (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) (hv : (L unitTime).2 ≠ 0) :
    ∃ g ∈ G.toSubgroup, (g unitTime).2 ≠ 0 ∧ Function.Involutive g ∧ LinearEquiv.det g = 1 := by
  have hw : (L⁻¹ unitTime).2 ≠ 0 := by
    intro h
    apply hv
    rw [← G.apply_unitTime_eq_self (inv_mem hL) h, apply_inv_apply, unitTime_snd]
  obtain ⟨R, hR, hRw, hRR⟩ := exists_rotation_apply_eq_neg
    (by rw [Space.finrank_eq_dim]; omega) (L⁻¹ unitTime).2
  have hg : L * ofIsometry R * L⁻¹ ∈ G.toSubgroup :=
    mul_mem (mul_mem hL (G.ofIsometry_mem hR)) (inv_mem hL)
  refine ⟨L * ofIsometry R * L⁻¹, hg, fun h => ?_, fun p => ?_, ?_⟩
  · have h1 : ofIsometry R (L⁻¹ unitTime) = L⁻¹ unitTime := by
      simpa only [mul_apply_eq_comp, inv_apply_apply] using
        congrArg (L⁻¹ ·) (G.apply_unitTime_eq_self hg h)
    have h2 : R (L⁻¹ unitTime).2 = (L⁻¹ unitTime).2 := congrArg Prod.snd h1
    have h3 : (2 : ℝ) • (L⁻¹ unitTime).2 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2, hRw]
      exact neg_add_cancel _
    exact hw ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
  · have h : ∀ q, ofIsometry R (ofIsometry R q) = q := fun q => by simp [hRR]
    simp only [mul_apply_eq_comp, inv_apply_apply, h, apply_inv_apply]
  · rw [map_mul, map_mul, (det_ofIsometry_eq_one_iff R).2 hR, mul_one, map_inv, mul_inv_cancel]

/-!

### C.2. Their action on time and space

-/

/-- A transformation which is its own inverse preserves the lengths orthogonal to the motion. -/
lemma norm_apply_of_involutive (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) (hLL : Function.Involutive L)
    {y : Space d} (hy : ⟪(L unitTime).2, y⟫_ℝ = 0) : ‖(L (0, y)).2‖ = ‖y‖ := by
  have hinv : L⁻¹ = L := inv_eq_of_mul_eq_one_right (LinearEquiv.ext hLL)
  by_cases hy0 : y = 0
  · subst hy0
    rw [Prod.mk_zero_zero, map_zero, Prod.snd_zero]
  obtain ⟨h1, h2⟩ := G.orthogonal_of_orthogonal hd hL (by rwa [hinv])
  set z := (L (0, y)).2 with hz
  have hLz : L (0, z) = (0, y) := by rw [← hLL (0, y)]; exact congrArg L (Prod.ext h1.symm rfl)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Prod.mk_zero_zero, map_zero] at hLz
    exact hy0 (congrArg Prod.snd hLz).symm
  have hyn := norm_pos_iff.2 hy0
  have hzn := norm_pos_iff.2 hz0
  have h3 := G.norm_eq_norm_of_orthogonal hd hL (x := y) (y := (‖y‖ / ‖z‖) • z) (by rwa [hinv])
    (by rw [hinv, inner_smul_right, h2, mul_zero])
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp)
  rw [show ((0 : Time), (‖y‖ / ‖z‖) • z) = (‖y‖ / ‖z‖) • ((0 : Time), z) by simp, map_smul, hLz,
    ← hz, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
  field_simp at h3
  exact (sq_eq_sq₀ hzn.le hyn.le).1 (by linarith)

/-- The action of a transformation which is its own inverse on an event, which is split into its
time, its displacement along the motion and its displacement orthogonal to the motion. -/
lemma apply_of_involutive (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup) (hLL : Function.Involutive L)
    (t : Time) (a : ℝ) {y : Space d} (hy : ⟪(L unitTime).2, y⟫_ℝ = 0) :
    ∃ y' : Space d, ⟪(L unitTime).2, y'⟫_ℝ = 0 ∧ ‖y'‖ = ‖y‖ ∧
      L (t, a • (L unitTime).2 + y) =
        (⟨t.val * (L unitTime).1.val + a * (1 - (L unitTime).1.val ^ 2)⟩,
          (t.val - a * (L unitTime).1.val) • (L unitTime).2 + y') := by
  have hinv : L⁻¹ = L := inv_eq_of_mul_eq_one_right (LinearEquiv.ext hLL)
  obtain ⟨h1, h2⟩ := G.orthogonal_of_orthogonal hd hL (by rwa [hinv])
  refine ⟨(L (0, y)).2, h2, G.norm_apply_of_involutive hd hL hLL hy, ?_⟩
  have h3 : (t, a • (L unitTime).2 + y) =
      t.val • unitTime + a • (L unitTime - (L unitTime).1.val • unitTime) + (0, y) := by
    ext <;> simp
  rw [h3, map_add, map_add, map_smul, map_smul, map_sub, map_smul, hLL]
  refine Prod.ext (Time.ext ?_) ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, unitTime_fst, h1, Time.add_val,
      Time.sub_val, Time.smul_real_val, Time.one_val, Time.zero_val]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, unitTime_snd]
    module

/-!

### C.3. The invariant interval

-/

/-- Every displacement is the sum of a displacement along `u` and a displacement orthogonal
to `u`. -/
private lemma exists_eq_smul_add (u x : Space d) :
    ∃ (a : ℝ) (y : Space d), ⟪u, y⟫_ℝ = 0 ∧ x = a • u + y := by
  obtain ⟨p, hp, y, hy, h⟩ := (ℝ ∙ u).exists_add_mem_mem_orthogonal x
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hp
  exact ⟨a, y, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy, h⟩

private lemma norm_smul_add_sq {u y : Space d} (h : ⟪u, y⟫_ℝ = 0) (a : ℝ) :
    ‖a • u + y‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp

/-- A transformation to a moving frame which is its own inverse preserves the interval
`t² - K |x|²`, where `K` is determined by its time dilation and velocity. -/
lemma preservesInterval_of_involutive (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup)
    (hLL : Function.Involutive L) (hv : (L unitTime).2 ≠ 0) :
    PreservesInterval (((L unitTime).1.val ^ 2 - 1) / ‖(L unitTime).2‖ ^ 2) L := by
  intro ⟨t, x⟩
  have hn : ‖(L unitTime).2‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨a, y, hy, rfl⟩ := exists_eq_smul_add (L unitTime).2 x
  obtain ⟨y', hy', hyn, h⟩ := G.apply_of_involutive hd hL hLL t a hy
  rw [h, interval_eq, interval_eq]
  simp only [norm_smul_add_sq hy, norm_smul_add_sq hy', hyn]
  field_simp
  ring

/-- Suppose that a transformation is its own inverse and that its time dilation factor is `1` or
`-1`. Then it multiplies the time of every event by this factor, and it preserves the lengths of
simultaneous displacements. -/
lemma apply_of_involutive_of_sq_eq_one (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup)
    (hLL : Function.Involutive L) (h1 : (L unitTime).1.val ^ 2 = 1) :
    (∀ p, (L p).1.val = p.1.val * (L unitTime).1.val) ∧
      ∀ x : Space d, ‖(L (0, x)).2‖ = ‖x‖ := by
  constructor
  · intro ⟨t, x⟩
    obtain ⟨a, y, hy, rfl⟩ := exists_eq_smul_add (L unitTime).2 x
    obtain ⟨y', -, -, h⟩ := G.apply_of_involutive hd hL hLL t a hy
    simp [h, h1]
  · intro x
    obtain ⟨a, y, hy, rfl⟩ := exists_eq_smul_add (L unitTime).2 x
    obtain ⟨y', hy', hyn, h⟩ := G.apply_of_involutive hd hL hLL 0 a hy
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h]
    simp only [norm_smul_add_sq hy, norm_smul_add_sq hy', hyn,
      Time.zero_val]
    linear_combination (a ^ 2 * ‖(L unitTime).2‖ ^ 2) * h1

end KinematicalGroup
