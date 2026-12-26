/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.IntervalSubgroup
public import PhyslibAlpha.Relativity.KinematicalGroup.InvariantInterval
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation
import PhyslibAlpha.Mathematics.ForMathlib.Data.Real.Unbounded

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
contains. By the results of `PhyslibAlpha.Relativity.KinematicalGroup.IntervalSubgroup` the
constant `K` is not negative, and for `K > 0` these are the velocities below the speed of light.

- For `K = 0` the group consists of the products of rotations and Galilean boosts.
- For `K > 0` the group is the restricted Lorentz group with the speed of light `1 / √K`.

## ii. Key results

- `KinematicalGroup.eq_galilean_of_mem` : A group with one Galilean transformation of
  determinant one to a moving frame is the Galilean one.
- `KinematicalGroup.eq_lorentz_of_mem` : A group with one Lorentz transformation of determinant
  one to a moving frame is the Lorentz one.
- `KinematicalGroup.ignatowski_theorem` : The classification.

## iii. Table of contents

- A. Groups with a Galilean transformation
- B. Groups with a Lorentz transformation
- C. The classification

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Theorem 1,
  p. 152. The proof given here is different. <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]
* J.-Ph. Anker and F. Ziegler, Relativity without light: a new proof of Ignatowski's theorem,
  J. Geom. Phys. 158 (2020), 103871. The introduction describes Ignatowski's observation. Theorem 1
  there includes reflections and time reversal, and its condition on frames at rest relative to each
  other is weaker. This gives further groups.
  <https://arxiv.org/pdf/2007.09301#page=2> [ref: Anker:2020]

-/

@[expose] public section

open InnerProductSpace LinearFrameTransformation

namespace KinematicalGroup

variable {d : ℕ} (G : KinematicalGroup d) {K : ℝ} {L g : LinearFrameTransformation d}

/-!

## A. Groups with a Galilean transformation

-/

/-- If the group contains a Galilean transformation of determinant one to a frame of speed `s`, then
it contains Galilean transformations of determinant one to all velocities up to the speed `2 s`. -/
lemma exists_galilean_of_norm_le (hd : 3 ≤ d) (hL : L ∈ G.toSubgroup ⊓ properGalileanSubgroup d)
    {v : Space d} (hv : ‖v‖ ≤ 2 * ‖(L unitTime).2‖) :
    ∃ M ∈ G.toSubgroup ⊓ properGalileanSubgroup d, M unitTime = (1, v) := by
  have hrot : ∀ {R : Space d ≃ₗᵢ[ℝ] Space d}, LinearMap.det R.toLinearMap = 1 →
      ofIsometry R ∈ G.toSubgroup ⊓ properGalileanSubgroup d := fun {R} hR =>
    ⟨G.ofIsometry_mem hR, ofIsometry_mem_properGalileanSubgroup hR⟩
  have hE := two_le_finrank_space hd
  have hgal := (mem_properGalileanSubgroup_iff.1 hL.2).1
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

/-- If the group contains a Galilean transformation of determinant one to a moving frame, then it
contains Galilean transformations of determinant one to all velocities. -/
lemma exists_galilean_apply_unitTime (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup ⊓ properGalileanSubgroup d)
    (hv : (g unitTime).2 ≠ 0) (v : Space d) :
    ∃ M ∈ G.toSubgroup ⊓ properGalileanSubgroup d, M unitTime = (1, v) := by
  obtain ⟨-, ⟨M, hM, rfl⟩, h1⟩ := not_bddAbove_iff.1 (Real.not_bddAbove_of_two_mul_le
    (S := {s | ∃ M ∈ G.toSubgroup ⊓ properGalileanSubgroup d, ‖(M unitTime).2‖ = s})
    ⟨g, hg, rfl⟩ (norm_pos_iff.2 hv) (by
      rintro _ ⟨M, hM, rfl⟩ -
      obtain ⟨M', hM', h2⟩ := G.exists_galilean_of_norm_le hd hM
        (v := (2 : ℝ) • (M unitTime).2) (by rw [norm_smul, Real.norm_ofNat])
      exact ⟨_, ⟨M', hM', rfl⟩, by rw [h2, norm_smul, Real.norm_ofNat]⟩)) ‖v‖
  exact G.exists_galilean_of_norm_le hd hM (by linarith [norm_nonneg v])

/-- A kinematical group which contains a Galilean transformation of determinant one to a moving
frame is the Galilean one. -/
lemma eq_galilean_of_mem (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup ⊓ properGalileanSubgroup d)
    (hv : (g unitTime).2 ≠ 0) : G = KinematicalGroup.galilean d := by
  refine KinematicalGroup.ext (le_antisymm (fun L hL => ?_) fun L hL => ?_)
  · have ht := G.unitTime_fst_ne_zero hd hL
    obtain ⟨M, hM, hMe⟩ := G.exists_galilean_apply_unitTime hd hg hv
      ((L unitTime).1.val⁻¹ • (L unitTime).2)
    obtain ⟨-, R, hR, rfl⟩ := G.exists_eq_mul_ofIsometry hL hM.1 (s := (L unitTime).1.val) (by
      rw [hMe]; ext <;> simp [ht])
    exact mul_mem hM.2 (ofIsometry_mem_properGalileanSubgroup hR)
  · obtain ⟨M, hM, hMe⟩ := G.exists_galilean_apply_unitTime hd hg hv (L unitTime).2
    have h1 : (M⁻¹ * L) unitTime = unitTime := by
      rw [mul_apply_eq_comp, (mem_properGalileanSubgroup_iff.1 hL).1.apply_unitTime, ← hMe,
        inv_apply_apply]
    have h2 := (KinematicalGroup.galilean d).mem_rotationSubgroup_of_rest (M⁻¹ * L)
      (mul_mem (inv_mem hM.2) hL) (by rw [h1, unitTime_snd])
    rw [← mul_inv_cancel_left M L]
    exact mul_mem hM.1 (G.rotationSubgroup_le h2)

/-!

## B. Groups with a Lorentz transformation

-/

/-- A kinematical group which contains a Lorentz transformation of determinant one to a moving
frame, with speed of light `c`, is the Lorentz one. The transformation may reverse the direction of
time. -/
lemma eq_lorentz_of_mem (hd : 3 ≤ d) {c : SpeedOfLight}
    (hg : g ∈ G.intervalSubgroup (1 / c.val ^ 2)) (hv : (g unitTime).2 ≠ 0) :
    G = KinematicalGroup.lorentz d c := by
  have hK : 0 < 1 / c.val ^ 2 := one_div_pos.2 (pow_pos c.pos 2)
  refine KinematicalGroup.ext (le_antisymm (fun L hL => ?_) fun L hL => ?_)
  · obtain ⟨h1, h2⟩ := G.mem_intervalSubgroup_of_mem hd hK hg hv hL
    exact mem_restrictedLorentzSubgroup_iff.2 ⟨h1.2.1, h2, h1.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := mem_restrictedLorentzSubgroup_iff.1 hL
    obtain ⟨M, hM, hMe⟩ := G.exists_apply_unitTime_eq hd hK hg hv
      (by rw [h1, interval_unitTime]) h2
    obtain ⟨R, hR⟩ := (hM.2.1.inv.mul h1).exists_eq_ofIsometry hK.ne'
      (by rw [mul_apply_eq_comp, ← hMe, inv_apply_apply])
    have h4 : LinearEquiv.det (ofIsometry R) = 1 := by
      rw [← hR, map_mul, map_inv, hM.2.2, h3, inv_one, one_mul]
    rw [← mul_inv_cancel_left M L, hR]
    exact mul_mem hM.1 (G.ofIsometry_mem ((det_ofIsometry_eq_one_iff R).1 h4))

/-!

## C. The classification

-/

/-- Suppose that a transformation to a moving frame is its own inverse and has determinant one, and
that its time dilation factor is `1` or `-1`. Then the group contains a Galilean transformation of
determinant one to a moving frame. -/
lemma exists_mem_galilean_of_involutive (hd : 3 ≤ d) (hg : g ∈ G.toSubgroup)
    (hgg : Function.Involutive g) (hdet : LinearEquiv.det g = 1) (hv : (g unitTime).2 ≠ 0)
    (h1 : (g unitTime).1.val ^ 2 = 1) :
    ∃ M ∈ G.toSubgroup ⊓ properGalileanSubgroup d, (M unitTime).2 ≠ 0 := by
  obtain ⟨h2, h3⟩ := G.apply_of_involutive_of_sq_eq_one hd hg hgg h1
  rcases sq_eq_one_iff.1 h1 with h | h
  · exact ⟨g, ⟨hg, mem_properGalileanSubgroup_iff.2
      ⟨⟨fun p => Time.ext (by rw [h2, h, mul_one]), h3⟩, hdet⟩⟩, hv⟩
  · obtain ⟨R, hR, hRv, -⟩ := exists_rotation_apply_eq_neg
      (two_le_finrank_space hd) (g unitTime).2
    have h4 : IsGalilean (g * (ofIsometry R * g)) := by
      refine ⟨fun p => Time.ext ?_, fun x => ?_⟩
      · rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, ofIsometry_apply, h2 p, h]
        ring
      · have h5 : g (0, x) = (0, (g (0, x)).2) :=
          Prod.ext (Time.ext (by rw [h2, Time.zero_val, zero_mul])) rfl
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h5, ofIsometry_apply, h3, R.norm_map, h3]
    refine ⟨g * (ofIsometry R * g), ⟨mul_mem hg (mul_mem (G.ofIsometry_mem hR) hg),
      mem_properGalileanSubgroup_iff.2 ⟨h4, by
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
