/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.Hohmann.Optimality.Bielliptic

/-!
# Cost regimes for bielliptic transfers

Compare the three burns of a bielliptic transfer with a direct Hohmann transfer.

## i. Overview

The common apocentre radius `B` ranges from the target radius `R` to infinity. Using its
reciprocal as the variable puts both the Hohmann and bi-parabolic limits at finite endpoints.

## ii. Key results

- `Bielliptic.costOf_self` recovers the Hohmann cost when the final burn vanishes.
- `Bielliptic.tendsto_costOf_atTop` gives the bi-parabolic limit of the three-burn cost.

## iii. Table of contents

- A. Burn directions and the Hohmann endpoint
- B. Reciprocal radius and the bi-parabolic limit

## iv. References

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.HohmannOptimality.Bielliptic

open Real Filter Topology

/-!
## A. Burn directions and the Hohmann endpoint
-/

/-- Total impulse for radii `1`, `R` and `B`, also defined at the boundary `B = R`. -/
def costOf (R B : ℝ) : ℝ :=
  let u := √(2 * B / (1 + B))
  let v := √(2 * B / (R * (R + B)))
  |u - 1| + |R * v / B - u / B| + |v - 1 / √R|

lemma cost_eq_costOf (p : Parameters) : cost p = costOf p.R p.B := rfl

lemma one_lt_hohmannPeri {R : ℝ} (h : 1 < R) : 1 < hohmannPeri R := by
  rw [hohmannPeri, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by linarith : 0 < 1 + R)]
  linarith

lemma hohmannPeri_div_lt {R : ℝ} (h : 1 < R) : hohmannPeri R / R < 1 / √R := by
  have hR := zero_lt_one.trans h
  unfold hohmannPeri
  rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hR.le]
  field_simp
  linarith

lemma one_lt_departureSpeed (p : Parameters) : 1 < departureSpeed p :=
  one_lt_hohmannPeri (p.one_lt_R.trans p.R_lt_B)

lemma firstApoSpeed_lt_secondApoSpeed (p : Parameters) :
    firstApoSpeed p < secondApoSpeed p := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  unfold firstApoSpeed secondApoSpeed departureSpeed arrivalSpeed
  rw [div_lt_div_iff_of_pos_right hB, ← sq_lt_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr p.one_lt_R) hB]

lemma circularSpeed_lt_arrivalSpeed (p : Parameters) : 1 / √p.R < arrivalSpeed p := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  unfold arrivalSpeed
  rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt hR.le,
    Real.sq_sqrt (by positivity)]
  field_simp
  linarith [p.R_lt_B]

/-- The first two burns are prograde and the final circularisation is retrograde. -/
lemma cost_eq_burns (p : Parameters) : cost p = departureSpeed p - 1 +
    (secondApoSpeed p - firstApoSpeed p) + (arrivalSpeed p - 1 / √p.R) := by
  rw [cost, abs_of_pos (sub_pos.mpr (one_lt_departureSpeed p)),
    abs_of_pos (sub_pos.mpr (firstApoSpeed_lt_secondApoSpeed p)),
    abs_of_pos (sub_pos.mpr (circularSpeed_lt_arrivalSpeed p))]

lemma hohmannCost_eq_burns {R : ℝ} (h : 1 < R) :
    hohmannCost R = hohmannPeri R - 1 + (1 / √R - hohmannPeri R / R) := by
  rw [hohmannCost, abs_of_pos (sub_pos.mpr (one_lt_hohmannPeri h)),
    abs_of_pos (sub_pos.mpr (hohmannPeri_div_lt h))]

/-- At the target radius the second ellipse is circular and the third burn vanishes. -/
lemma costOf_self {R : ℝ} (h : 1 < R) : costOf R R = hohmannCost R := by
  have hR := zero_lt_one.trans h
  have hv : √(2 * R / (R * (R + R))) = 1 / √R := by
    rw [show 2 * R / (R * (R + R)) = 1 / R by field_simp; ring,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  simp only [costOf, hv, mul_div_cancel_left₀ _ hR.ne', sub_self, abs_zero, add_zero,
    hohmannCost, hohmannPeri]

/-!
## B. Reciprocal radius and the bi-parabolic limit
-/

/-- Limiting impulse when the common apocentre recedes to infinity. -/
def biparabolicCost (R : ℝ) : ℝ := (√2 - 1) * (1 + 1 / √R)

/-- The radius-dependent part of the cost, with reciprocal target and apocentre radii. -/
private def reducedCost (r x : ℝ) : ℝ := (1 - x) / √(1 + x) + √(r + x)

private lemma peri_eq {B : ℝ} (hB : 0 < B) :
    hohmannPeri B = √2 / √(1 + 1 / B) := by
  rw [hohmannPeri, ← Real.sqrt_div (by norm_num)]
  congr 1
  field_simp
  ring

private lemma arrival_eq (p : Parameters) :
    (1 + p.R / p.B) * arrivalSpeed p = √2 * √(1 / p.R + 1 / p.B) := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  unfold arrivalSpeed
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

private lemma cost_eq_reduced (p : Parameters) :
    cost p = √2 * reducedCost (1 / p.R) (1 / p.B) - 1 - 1 / √p.R := by
  have hB := (zero_lt_one.trans p.one_lt_R).trans p.R_lt_B
  have hu : departureSpeed p = √2 / √(1 + 1 / p.B) := peri_eq hB
  rw [cost_eq_burns, secondApoSpeed, firstApoSpeed, hu, reducedCost, mul_add, ← arrival_eq]
  ring

private lemma hohmannCost_eq_reduced {R : ℝ} (h : 1 < R) :
    hohmannCost R = √2 * reducedCost (1 / R) (1 / R) - 1 - 1 / √R := by
  have hR := zero_lt_one.trans h
  have hv : √2 * √(1 / R + 1 / R) = 2 / √R := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / R + 1 / R) = 2 ^ 2 / R by ring,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hohmannCost_eq_burns h, peri_eq hR, reducedCost, mul_add, hv]
  ring

/-- Moving the common apocentre out to infinity gives the bi-parabolic transfer cost. -/
lemma tendsto_costOf_atTop {R : ℝ} (h : 1 < R) :
    Tendsto (fun B => costOf R B) atTop (𝓝 (biparabolicCost R)) := by
  have hc : ContinuousAt (fun x => √2 * reducedCost (1 / R) x - 1 - 1 / √R) 0 := by
    unfold reducedCost
    fun_prop (disch := norm_num)
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hlim : biparabolicCost R = √2 * reducedCost (1 / R) 0 - 1 - 1 / √R := by
    simp only [biparabolicCost, reducedCost, sub_zero, add_zero, Real.sqrt_one, div_one,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
    ring
  rw [hlim]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop R] with B hB
  simpa only [Function.comp_apply, cost_eq_costOf, one_div] using
    (cost_eq_reduced ⟨R, B, h, hB⟩).symm

end ClassicalMechanics.HohmannOptimality.Bielliptic
