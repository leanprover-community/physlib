/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import PhyslibAlpha.SpaceAndTime.SpaceTime.SpatialSlice
public import Physlib.SpaceAndTime.SpaceTime.Derivatives

/-!

# The spatial Laplacian on spacetime

The Laplacian `∇²Φ = ∂₁²Φ + ∂₂²Φ + ∂₃²Φ` of a scalar field on spacetime, and its agreement with
Physlib's Laplacian on space.

## i. Overview

For a field on spacetime the sum of the second spatial chart derivatives, `∂₁² + ∂₂² + ∂₃²`, is the
flat-space Laplacian applied on each constant-time slice. This is the operator that appears in the
Newtonian limit of the linearized field equations and in the spatial part of the wave operator. The
module proves `spatialLaplacian_eq_space_laplacian`: on the slice at the time of `x`, the chart sum
of second spatial derivatives is Physlib's `Space.laplacian`, so the operator on spacetime and the
operator on space agree.

## ii. Key results

- `spatialLaplacian` : the spatial Laplacian `∂₁²Φ + ∂₂²Φ + ∂₃²Φ` of a scalar field on spacetime.
- `spatialLaplacian_const`, `spatialLaplacian_add`, `spatialLaplacian_const_mul`,
  `spatialLaplacian_neg` : vanishing on constants and linearity.
- `spatialLaplacian_eq_space_laplacian` : agreement with `Space.laplacian` on a constant-time slice.

## iii. Table of contents

- A. The spatial Laplacian and its agreement with `Space.laplacian`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open scoped SpaceTime

namespace SpaceTime

/-!

## A. The spatial Laplacian and its agreement with `Space.laplacian`

The chart expression `∂₁²Φ + ∂₂²Φ + ∂₃²Φ` and the Laplacian of the restriction of `Φ` to a
constant-time slice compute the same number, so results about one apply to the other.

-/

/-- The spatial Laplacian `∇²Φ = ∂₁²Φ + ∂₂²Φ + ∂₃²Φ` of a scalar field on spacetime. -/
noncomputable def spatialLaplacian (Φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ k : Fin 3, ∂_ (Sum.inr k) (∂_ (Sum.inr k) Φ) x

/-- The spatial Laplacian of a constant field vanishes. -/
lemma spatialLaplacian_const (c : ℝ) (x : SpaceTime 3) :
    spatialLaplacian (fun _ : SpaceTime 3 => c) x = 0 := by
  simp only [spatialLaplacian]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : ∂_ (Sum.inr k) (fun _ : SpaceTime 3 => c) = fun _ => 0 :=
    funext fun y => SpaceTime.deriv_const_apply (Sum.inr k) c y
  rw [h1]
  exact SpaceTime.deriv_const_apply (Sum.inr k) 0 x

/-- Additivity of the spatial Laplacian on `C²` scalar fields. -/
lemma spatialLaplacian_add {Φ Ψ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    spatialLaplacian (fun y => Φ y + Ψ y) x = spatialLaplacian Φ x + spatialLaplacian Ψ x := by
  simp only [spatialLaplacian, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    SpaceTime.deriv_deriv_add_apply (Sum.inr k) (Sum.inr k) hΦ hΨ

/-- Scaling linearity of the spatial Laplacian: `∇²(cΦ) = c∇²Φ`. -/
lemma spatialLaplacian_const_mul (c : ℝ) {Φ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    spatialLaplacian (fun y => c * Φ y) x = c * spatialLaplacian Φ x := by
  simp only [spatialLaplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hderiv : ∀ᶠ y in nhds x,
      ∂_ (Sum.inr k) (fun z => c * Φ z) y = c * ∂_ (Sum.inr k) Φ y := by
    filter_upwards [hΦ.eventually (by simp)] with y hy
    exact SpaceTime.deriv_const_mul_apply (Sum.inr k) c (hy.differentiableAt (by norm_num))
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr k) hderiv,
    SpaceTime.deriv_const_mul_apply (Sum.inr k) c (SpaceTime.differentiableAt_deriv _ hΦ)]

/-- Sign linearity of the spatial Laplacian: `∇²(-Φ) = -∇²Φ`. -/
lemma spatialLaplacian_neg (Φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    spatialLaplacian (fun y => -Φ y) x = -spatialLaplacian Φ x := by
  simp only [spatialLaplacian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hderiv : ∂_ (Sum.inr k) (fun z => -Φ z) = fun y => -∂_ (Sum.inr k) Φ y :=
    funext fun y => SpaceTime.deriv_neg_apply (Sum.inr k) Φ y
  rw [hderiv, SpaceTime.deriv_neg_apply]

/-- On the constant-time slice through `x`, the spatial Laplacian of a `C²` field on spacetime is
Physlib's Laplacian of its restriction to the slice. -/
lemma spatialLaplacian_eq_space_laplacian (c : SpeedOfLight) (Φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hΦ : ContDiffAt ℝ 2 Φ x) :
    spatialLaplacian Φ x =
      Space.laplacian
        (fun s : Space 3 => Φ (spatialSliceEmbedding c (SpaceTime.time c x) s))
        (SpaceTime.space x) := by
  have hx : spatialSliceEmbedding c (SpaceTime.time c x) (SpaceTime.space x) = x :=
    spatialSliceEmbedding_time_space c x
  have hcont : Continuous (spatialSliceEmbedding c (SpaceTime.time c x)) := by
    have heq : spatialSliceEmbedding c (SpaceTime.time c x) = fun s : Space 3 =>
        (SpaceTime.toTimeAndSpace c).symm (SpaceTime.time c x, 0) + spatialSliceLinearMap c s :=
      funext fun s => spatialSliceEmbedding_eq_add c (SpaceTime.time c x) s
    rw [heq]
    exact continuous_const.add (spatialSliceLinearMap c).continuous
  have hΦx : ContDiffAt ℝ 2 Φ
      (spatialSliceEmbedding c (SpaceTime.time c x) (SpaceTime.space x)) := hx.symm ▸ hΦ
  have hnear : ∀ᶠ s in nhds (SpaceTime.space x),
      ContDiffAt ℝ 2 Φ (spatialSliceEmbedding c (SpaceTime.time c x) s) :=
    hcont.continuousAt.tendsto.eventually (hΦx.eventually (by simp))
  have hsecond : ∀ k : Fin 3,
      Space.deriv k (Space.deriv k
          (fun u => Φ (spatialSliceEmbedding c (SpaceTime.time c x) u))) (SpaceTime.space x) =
        ∂_ (Sum.inr k) (∂_ (Sum.inr k) Φ) x := by
    intro k
    have hcongr : Space.deriv k (fun u => Φ (spatialSliceEmbedding c (SpaceTime.time c x) u))
        =ᶠ[nhds (SpaceTime.space x)]
          fun u => ∂_ (Sum.inr k) Φ (spatialSliceEmbedding c (SpaceTime.time c x) u) := by
      filter_upwards [hnear] with u hu
      exact spaceDeriv_comp_spatialSliceEmbedding c Φ _ u k (hu.differentiableAt (by norm_num))
    rw [Space.deriv_eq_fderiv_basis, hcongr.fderiv_eq, ← Space.deriv_eq_fderiv_basis,
      spaceDeriv_comp_spatialSliceEmbedding c (∂_ (Sum.inr k) Φ) _ _ k
        (SpaceTime.differentiableAt_deriv _ hΦx), hx]
  rw [congrFun (Space.laplacian_eq_sum_snd_deriv
      (fun s => Φ (spatialSliceEmbedding c (SpaceTime.time c x) s))) (SpaceTime.space x),
    Fin.sum_univ_three, hsecond 0, hsecond 1, hsecond 2]
  simp only [spatialLaplacian, Fin.sum_univ_three]

end SpaceTime
