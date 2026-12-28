/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basic
public import Physlib.Relativity.LorentzGroup.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Cayley coordinates on the Lorentz group

Local coordinates at the identity with the usual normalization of boosts and rotations.

## i. Overview

A Lorentz matrix preserves the Minkowski product, so its entries cannot vary independently.
The Cayley chart assigns each transformation near the identity a unique generator `X`.
Its boost and rotation components serve as independent coordinates.
The curve of Lorentz transformations with coordinates `t • X` has derivative `X` at `t = 0`.

## ii. Key results

* `LorentzGroup.cayleyOpenPartialHomeomorph` gives a local parametrization and its inverse.
* `LorentzGroup.analyticAt_cayleyCoordinates` gives an analytic extension to ambient matrices.
* `LorentzGroup.hasFDerivAt_cayleyOpenPartialHomeomorph_zero` gives the differential at zero.

## iii. Table of contents

- A. Cayley coordinates
  - A.1. The Cayley chart
  - A.2. Domains and matrix formulas
  - A.3. Extension to ambient matrices
- B. The differential at the identity

## iv. References

* None.
-/

public section

open Matrix minkowskiMatrix ContinuousLinearMap
open scoped Matrix.Norms.Operator

noncomputable section

namespace LorentzGroup

/-!
## A. Cayley coordinates

### A.1. The Cayley chart

For a generator `X`, set `Y = (1/2) • X`. Since `dual Y = -Y`, the matrices `1 + Y` and `1 - Y`
are Minkowski duals. They commute, so `Λ = (1 + Y) * (1 - Y)⁻¹` preserves the metric when
`1 - Y` is invertible.
The inverse `X = 2 • ((Λ - 1) * (Λ + 1)⁻¹)` requires that `Λ` have no eigenvalue `-1`.

For the boost generator `K` along axis `i`, take `K₀ᵢ = Kᵢ₀ = 1` and all other entries zero.
With `X = -s • K` the chart gives `Λ₀₀ = (1 + s²/4) / (1 - s²/4)` for `s ≠ ±2`.
For `|s| < 2`, the boost rapidity is `2 artanh(s/2)` and agrees with `s` to first order at zero.
For `|s| > 2` the transformation reverses time orientation.
-/

/-- The Cayley chart from generators `X` with invertible `1 - (1/2) • X` to Lorentz
transformations with no eigenvalue `-1`. -/
def cayleyOpenPartialHomeomorph (d : ℕ) :
    OpenPartialHomeomorph (lorentzAlgebra d) (LorentzGroup d) where
  source := {X | IsUnit (1 - (1 / 2 : ℝ) • X.val)}
  target := {L | IsUnit (L.val + 1)}
  toFun X := by
    classical
    let Y := (1 / 2 : ℝ) • X.val
    refine if h : IsUnit (1 - Y) then ⟨(1 + Y) * (1 - Y)⁻¹, ?_⟩ else 1
    have hx : dual Y = -Y := (lorentzAlgebra.mem_iff_dual_eq_neg _).mp ((1 / 2 : ℝ) • X).property
    have hp : IsUnit (1 + Y) := by
      rw [← sub_neg_eq_add, ← hx, ← dual_id, ← dual_sub, isUnit_iff_isUnit_det, det_dual]
      exact (isUnit_iff_isUnit_det _).mp h
    have hd := congrArg dual (clear_denominator (1 + Y) _ h)
    rw [dual_mul, dual_sub, dual_add, dual_id, hx, sub_neg_eq_add, ← sub_eq_add_neg 1 Y] at hd
    have hc : (1 - Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
    rw [mem_iff_dual_mul_self, ← hp.mul_right_inj, ← mul_assoc, hd, mul_one, ← mul_assoc, hc,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)]
  invFun L := by
    classical
    refine if h : IsUnit (L.val + 1) then
      (2 : ℝ) • (⟨(L.val - 1) * (L.val + 1)⁻¹, ?_⟩ : lorentzAlgebra d) else 0
    have hd := congrArg (fun A => L.val * dual A) (clear_denominator (L.val - 1) _ h)
    rw [dual_mul, dual_add, dual_sub, dual_id] at hd
    have hu : L.val * dual L.val = 1 := L.property
    simp only [← mul_assoc L.val (dual L.val + 1), mul_add, mul_sub, hu, mul_one] at hd
    rw [lorentzAlgebra.mem_iff_dual_eq_neg, ← h.mul_right_inj, mul_neg, ← mul_assoc,
      show (L.val + 1) * (L.val - 1) = (L.val - 1) * (L.val + 1) by noncomm_ring,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)]
    simpa only [add_comm (1 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) L.val, neg_sub] using hd
  map_source' X h := by
    classical
    rw [dite_eq_left (show IsUnit (1 - (1 / 2 : ℝ) • X.val) from h)]
    exact image_unit _ h
  map_target' L h := by
    classical
    rw [dite_eq_left (show IsUnit (L.val + 1) from h)]
    simp only [Set.mem_ofPred_eq, SetLike.val_smul, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact inverse_unit L h
  left_inv' X h := by
    classical
    rw [dite_eq_left (show IsUnit (1 - (1 / 2 : ℝ) • X.val) from h),
      dite_eq_left (image_unit _ h)]
    apply Subtype.ext
    simp only [SetLike.val_smul, recover_generator _ h, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  right_inv' L h := by
    classical
    rw [dite_eq_left (show IsUnit (L.val + 1) from h)]
    simp only [SetLike.val_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [dite_eq_left (inverse_unit L h)]
    exact Subtype.ext (recover_transformation L h)
  open_source := by
    have hc : Continuous (fun X : lorentzAlgebra d => 1 - (1 / 2 : ℝ) • X.val) :=
      continuous_const.sub (continuous_subtypeVal.const_smul (1 / 2 : ℝ))
    exact Units.isOpen.preimage hc
  open_target := Units.isOpen.preimage (continuous_subtypeVal.add continuous_const)
  continuousOn_toFun := by
    classical
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    refine ContinuousOn.congr (fun X h =>
      (analytic_forward X h).continuousAt.continuousWithinAt) ?_
    intro X h
    simp only [Function.comp_apply, dite_eq_left (show IsUnit (1 - (1 / 2 : ℝ) • X.val) from h)]
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    classical
    refine ContinuousOn.congr (fun L h =>
      (((analyticAt_const (v := (2 : ℝ))).smul (analytic_inverse L.val h)).continuousAt.comp
        continuous_subtypeVal.continuousAt).continuousWithinAt) ?_
    intro L h
    simp only [Function.comp_apply, dite_eq_left (show IsUnit (L.val + 1) from h)]
    rfl
where
  analytic_forward (X : lorentzAlgebra d) (h : IsUnit (1 - (1 / 2 : ℝ) • X.val)) :
      AnalyticAt ℝ (fun Y : lorentzAlgebra d =>
        (1 + (1 / 2 : ℝ) • Y.val) * (1 - (1 / 2 : ℝ) • Y.val)⁻¹) X := by
    have ha : AnalyticAt ℝ (fun Y : lorentzAlgebra d => (1 / 2 : ℝ) • Y.val) X :=
      ((1 / 2 : ℝ) • (lorentzAlgebra d).subtypeL).analyticAt X
    simp only [nonsing_inv_eq_ringInverse]
    have hi := (analyticOnNhd_inverse _ h).comp (x := X) (analyticAt_const.sub ha)
    exact (analyticAt_const.add ha).mul hi

  analytic_inverse (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (h : IsUnit (A + 1)) :
      AnalyticAt ℝ (fun Y => (Y - 1) * (Y + 1)⁻¹) A := by
    simp only [nonsing_inv_eq_ringInverse]
    have hi : AnalyticAt ℝ (fun Y => Ring.inverse (Y + 1)) A :=
      (analyticOnNhd_inverse _ h).comp (x := A) (analyticAt_id.add analyticAt_const)
    exact (analyticAt_id.sub analyticAt_const).mul hi

  unit_two : IsUnit (1 + 1 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) := by
    have h : IsUnit (1 + 1 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_add, map_one] using
      h.map (algebraMap ℝ (Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ))

  clear_denominator (A B : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (h : IsUnit B) :
      A * B⁻¹ * B = A :=
    nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)

  image_unit (Y : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (h : IsUnit (1 - Y)) :
      IsUnit ((1 + Y) * (1 - Y)⁻¹ + 1) := by
    apply isUnit_of_mul_isUnit_left (y := 1 - Y)
    rw [add_mul, clear_denominator (1 + Y) _ h, one_mul, add_add_sub_cancel]
    exact unit_two

  inverse_unit (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      IsUnit (1 - (L.val - 1) * (L.val + 1)⁻¹) := by
    apply isUnit_of_mul_isUnit_left (y := L.val + 1)
    rw [sub_mul, clear_denominator (L.val - 1) _ h, one_mul, add_sub_sub_cancel]
    exact unit_two

  recover_generator (Y : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (h : IsUnit (1 - Y)) :
      let L := (1 + Y) * (1 - Y)⁻¹
      (L - 1) * (L + 1)⁻¹ = Y := by
    dsimp only
    have hu := image_unit Y h
    rw [← hu.mul_left_inj, clear_denominator _ _ hu, ← h.mul_left_inj, sub_mul,
      mul_assoc Y, add_mul _ 1, clear_denominator (1 + Y) _ h, one_mul]
    noncomm_ring

  recover_transformation (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      (1 + (L.val - 1) * (L.val + 1)⁻¹) * (1 - (L.val - 1) * (L.val + 1)⁻¹)⁻¹ = L.val := by
    have hu := inverse_unit L h
    rw [← hu.mul_left_inj, clear_denominator _ _ hu, ← h.mul_left_inj, add_mul,
      mul_assoc L.val, sub_mul 1, clear_denominator (L.val - 1) _ h, one_mul]
    noncomm_ring

variable {d : ℕ}

/-!
### A.2. Domains and matrix formulas
-/

/-- A generator lies in the chart domain exactly when the Cayley denominator is invertible. -/
lemma mem_cayleyOpenPartialHomeomorph_source_iff (X : lorentzAlgebra d) :
    X ∈ (cayleyOpenPartialHomeomorph d).source ↔ IsUnit (1 - (1 / 2 : ℝ) • X.val) := by
  rfl

/-- A Lorentz transformation is in the chart target exactly when it has no eigenvalue `-1`. -/
lemma mem_cayleyOpenPartialHomeomorph_target_iff (L : LorentzGroup d) :
    L ∈ (cayleyOpenPartialHomeomorph d).target ↔ IsUnit (L.val + 1) := by
  rfl

/-- The Lorentz matrix with Cayley coordinate `X` in the chart domain. -/
lemma coe_cayleyOpenPartialHomeomorph_apply {X : lorentzAlgebra d}
    (h : X ∈ (cayleyOpenPartialHomeomorph d).source) :
    ((cayleyOpenPartialHomeomorph d) X).val =
      (1 + (1 / 2 : ℝ) • X.val) * (1 - (1 / 2 : ℝ) • X.val)⁻¹ := by
  classical
  rw [← OpenPartialHomeomorph.toFun_eq_coe]
  dsimp only [cayleyOpenPartialHomeomorph]
  rw [dite_eq_left ((mem_cayleyOpenPartialHomeomorph_source_iff _).mp h)]

/-- The Cayley matrix of a generator preserves the Minkowski product on the chart domain. -/
lemma one_add_mul_one_sub_inv_mem_lorentzGroup (X : lorentzAlgebra d)
    (h : IsUnit (1 - (1 / 2 : ℝ) • X.val)) :
    (1 + (1 / 2 : ℝ) • X.val) * (1 - (1 / 2 : ℝ) • X.val)⁻¹ ∈ LorentzGroup d := by
  have hs := (mem_cayleyOpenPartialHomeomorph_source_iff X).mpr h
  rw [← coe_cayleyOpenPartialHomeomorph_apply hs]
  exact (cayleyOpenPartialHomeomorph d X).property

/-- The generator coordinate of a Lorentz transformation on the chart target. -/
lemma coe_cayleyOpenPartialHomeomorph_symm_apply {L : LorentzGroup d}
    (h : L ∈ (cayleyOpenPartialHomeomorph d).target) :
    ((cayleyOpenPartialHomeomorph d).symm L).val = (2 : ℝ) • ((L.val - 1) * (L.val + 1)⁻¹) := by
  classical
  rw [← OpenPartialHomeomorph.invFun_eq_coe]
  dsimp only [cayleyOpenPartialHomeomorph]
  rw [dite_eq_left ((mem_cayleyOpenPartialHomeomorph_target_iff _).mp h)]
  rfl

/-- For a Lorentz transformation `L` without eigenvalue `-1`, the matrix `(L - 1) * (L + 1)⁻¹`
lies in the Lorentz algebra and gives half the Cayley coordinate. -/
lemma sub_one_mul_add_one_inv_mem_lorentzAlgebra (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
    (L.val - 1) * (L.val + 1)⁻¹ ∈ lorentzAlgebra d := by
  have hm := ((1 / 2 : ℝ) • (cayleyOpenPartialHomeomorph d).symm L).property
  rw [SetLike.val_smul, coe_cayleyOpenPartialHomeomorph_symm_apply
    ((mem_cayleyOpenPartialHomeomorph_target_iff _).mpr h), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hm
  exact hm

/-- Zero belongs to the domain of the Cayley chart. -/
lemma zero_mem_cayleyOpenPartialHomeomorph_source (d : ℕ) :
    (0 : lorentzAlgebra d) ∈ (cayleyOpenPartialHomeomorph d).source := by
  rw [mem_cayleyOpenPartialHomeomorph_source_iff, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  exact isUnit_one

/-- The identity belongs to the domain of the inverse Cayley chart. -/
lemma one_mem_cayleyOpenPartialHomeomorph_target (d : ℕ) :
    (1 : LorentzGroup d) ∈ (cayleyOpenPartialHomeomorph d).target :=
  (mem_cayleyOpenPartialHomeomorph_target_iff _).mpr (cayleyOpenPartialHomeomorph.unit_two d)

/-- The Cayley chart sends zero to the identity. -/
@[simp]
lemma cayleyOpenPartialHomeomorph_zero (d : ℕ) : cayleyOpenPartialHomeomorph d 0 = 1 := by
  apply Subtype.ext
  rw [coe_cayleyOpenPartialHomeomorph_apply (zero_mem_cayleyOpenPartialHomeomorph_source d)]
  simp only [ZeroMemClass.coe_zero, smul_zero, sub_zero, add_zero, one_mul,
    Matrix.inv_eq_right_inv (one_mul (1 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ))]
  rfl

/-- The Lorentz matrix depends analytically on the generator within the chart domain. -/
lemma analyticAt_cayleyOpenPartialHomeomorph {X : lorentzAlgebra d}
    (h : X ∈ (cayleyOpenPartialHomeomorph d).source) :
    AnalyticAt ℝ (fun Y => (cayleyOpenPartialHomeomorph d Y).val) X := by
  have hs := (mem_cayleyOpenPartialHomeomorph_source_iff X).mp h
  apply (cayleyOpenPartialHomeomorph.analytic_forward d X hs).congr
  filter_upwards [(cayleyOpenPartialHomeomorph d).open_source.mem_nhds h] with Y hY
  exact (coe_cayleyOpenPartialHomeomorph_apply hY).symm

/-!
### A.3. Extension to ambient matrices

Varying matrix entries independently can take us off the Lorentz group. To differentiate
the inverse in these directions, we extend it by projecting onto the Lorentz algebra.
On the chart target the inverse is already a generator.
-/

/-- Inverse Cayley coordinates extended to real matrices `A` with `A + 1` invertible.
Off the Lorentz group the projection can depend on the chosen complement. -/
def cayleyCoordinates (d : ℕ) (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) : lorentzAlgebra d :=
  let h := Submodule.exists_isCompl (lorentzAlgebra d)
  (2 : ℝ) • (lorentzAlgebra d).projectionOnto h.choose h.choose_spec ((A - 1) * (A + 1)⁻¹)

/-- Real analyticity of the ambient coordinates wherever `A + 1` is invertible. -/
lemma analyticAt_cayleyCoordinates {A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (h : IsUnit (A + 1)) : AnalyticAt ℝ (cayleyCoordinates d) A := by
  let hS := Submodule.exists_isCompl (lorentzAlgebra d : Submodule ℝ
    (Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ))
  let p := ((lorentzAlgebra d).projectionOnto hS.choose hS.choose_spec).toContinuousLinearMap
  have hb := cayleyOpenPartialHomeomorph.analytic_inverse d A h
  exact (analyticAt_const (v := (2 : ℝ))).smul ((p.analyticAt _).comp (x := A) hb)

/-- On a Lorentz matrix with no eigenvalue `-1`, the projection leaves the inverse unchanged. -/
lemma cayleyCoordinates_val (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
    (cayleyCoordinates d L.val).val = (2 : ℝ) • ((L.val - 1) * (L.val + 1)⁻¹) := by
  simp only [cayleyCoordinates, Submodule.projectionOnto_apply_of_mem_left _
    (sub_one_mul_add_one_inv_mem_lorentzAlgebra L h)]
  rfl

/-- On Lorentz matrices the extension agrees with the inverse Cayley chart.
If `-1` is an eigenvalue, the coordinates are undefined and both maps return zero by convention. -/
lemma cayleyOpenPartialHomeomorph_symm_eq_cayleyCoordinates (L : LorentzGroup d) :
    (cayleyOpenPartialHomeomorph d).symm L = cayleyCoordinates d L.val := by
  apply Subtype.ext
  by_cases h : IsUnit (L.val + 1)
  · rw [coe_cayleyOpenPartialHomeomorph_symm_apply
      ((mem_cayleyOpenPartialHomeomorph_target_iff _).mpr h), cayleyCoordinates_val L h]
  · classical
    rw [← OpenPartialHomeomorph.invFun_eq_coe]
    dsimp only [cayleyOpenPartialHomeomorph]
    simp only [dite_eq_right h, cayleyCoordinates, nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ h, mul_zero, map_zero, smul_zero]

/-!
## B. The differential at the identity

At zero the two factors of the Cayley transform each contribute half the generator.
The curve with coordinates `-s • K` therefore has the same tangent at zero as the boost
of rapidity `s`.
-/

/-- At zero the differential of the Cayley parametrization sends each generator to its matrix. -/
lemma hasFDerivAt_cayleyOpenPartialHomeomorph_zero (d : ℕ) :
    HasFDerivAt (fun X => (cayleyOpenPartialHomeomorph d X).val)
      (lorentzAlgebra d).subtypeL 0 := by
  have h0 := zero_mem_cayleyOpenPartialHomeomorph_source d
  have hC := (analyticAt_cayleyOpenPartialHomeomorph h0).differentiableAt.hasFDerivAt
  let L := (1 / 2 : ℝ) • (lorentzAlgebra d).subtypeL
  have hX := L.hasFDerivAt (x := 0)
  have he := (hC.mul' (hX.const_sub 1)).unique
    ((hX.const_add 1).congr_of_eventuallyEq (by
      filter_upwards [(cayleyOpenPartialHomeomorph d).open_source.mem_nhds h0] with X hX'
      simp only [Pi.mul_apply, coe_cayleyOpenPartialHomeomorph_apply hX']
      exact cayleyOpenPartialHomeomorph.clear_denominator d _ _
        ((mem_cayleyOpenPartialHomeomorph_source_iff _).mp hX')))
  simp only [map_zero, sub_zero, cayleyOpenPartialHomeomorph_zero, lorentzGroupIsGroup_one_coe,
    MulOpposite.op_one, one_smul] at he
  apply hC.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  have h : 1 * -L X + _ = L X := DFunLike.congr_fun he X
  rw [one_mul, neg_add_eq_iff_eq_add, ← two_smul ℝ] at h
  exact h.trans (show (2 : ℝ) • ((1 / 2 : ℝ) • X.val) = X.val by
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul])

end LorentzGroup
