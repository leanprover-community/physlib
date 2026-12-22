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

For a fixed target radius `R`, we compare the same three-burn cost `costOf R B` across all
common apocentre radii `B > R`. At `B = R` it reduces to the Hohmann cost, and as `B` tends
to infinity its limit is `biparabolicCost R`. Using `1 / B` puts both endpoints at finite values.
Strict monotonicity of the sign factor gives exact criteria at both endpoints, including
equality with the bi-parabolic limit. Between the thresholds, the choice of apocentre
determines which transfer uses less impulse.

## ii. Key results

- `Bielliptic.costOf_self` recovers the Hohmann cost when the final burn vanishes.
- `Bielliptic.tendsto_costOf_atTop` gives the bi-parabolic limit of the three-burn cost.
- `Bielliptic.forall_cost_lt_hohmannCost_iff` characterises when all apocentres save impulse.
- `Bielliptic.cost_lt_hohmannCost_of_cubic` includes equality at the cubic threshold.
- `Bielliptic.cost_lt_hohmannCost_of_sixteen_le` proves a saving for every `B > R ≥ 16`.
- `Bielliptic.forall_hohmannCost_lt_cost_iff` characterises when Hohmann always saves impulse.
- `Bielliptic.hohmannCost_le_biparabolicCost_iff` gives the lower threshold as a cubic.
- `Bielliptic.hohmannCost_lt_cost_of_le_eleven` proves the reverse inequality for `1 < R ≤ 11`.
- `Bielliptic.exists_cheaper_and_dearer` gives both outcomes between the thresholds.

## iii. Table of contents

- A. Burn directions and the Hohmann endpoint
- B. Reciprocal radius and the bi-parabolic limit
- C. The cubic threshold for bielliptic savings
  - C.1. Necessity of the cubic condition
- D. Cost comparison at small radius ratios
  - D.1. The exact lower threshold
  - D.2. A sufficient integer bound
- E. The intermediate regime

## iv. References

- [ref: hohmann_curtis_2014] Howard D. Curtis, *Orbital Mechanics for Engineering Students*,
  3rd ed. (2014), Section 6.4. The radius-ratio thresholds are approximately 11.94 and 15.58.
  Sections C and D below give exact cubic tests for the two thresholds.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.HohmannOptimality.Bielliptic

open Real Filter Topology

/-!
## A. Burn directions and the Hohmann endpoint
-/

/-- Total impulse from the unit circular orbit to the circular orbit of radius `R` via a
common apocentre of radius `B`. At `B = R` the last burn vanishes. -/
def costOf (R B : ℝ) : ℝ :=
  let u := √(2 * B / (1 + B))
  let v := √(2 * B / (R * (R + B)))
  |u - 1| + |R * v / B - u / B| + |v - 1 / √R|

/-- The radius formula agrees with the three burns of an admissible transfer. -/
lemma cost_eq_costOf (p : Parameters) : cost p = costOf p.R p.B := rfl

/-- The Hohmann departure burn increases the initial circular speed. -/
lemma one_lt_hohmannPeri {R : ℝ} (h : 1 < R) : 1 < hohmannPeri R := by
  rw [hohmannPeri, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by linarith : 0 < 1 + R)]
  linarith

/-- The Hohmann transfer reaches the target below the local circular speed. -/
lemma hohmannPeri_div_lt {R : ℝ} (h : 1 < R) :
    hohmannPeri R / R < 1 / √R := by
  have hR := zero_lt_one.trans h
  simp only [hohmannPeri]
  rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hR.le]
  field_simp
  linarith

/-- The first bielliptic burn accelerates the spacecraft out of its initial orbit. -/
lemma one_lt_departureSpeed (p : Parameters) : 1 < departureSpeed p :=
  one_lt_hohmannPeri (p.one_lt_R.trans p.R_lt_B)

/-- At the common apocentre, the second burn increases the speed to raise periapsis. -/
lemma firstApoSpeed_lt_secondApoSpeed (p : Parameters) :
    firstApoSpeed p < secondApoSpeed p := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  simp only [firstApoSpeed, secondApoSpeed, departureSpeed, arrivalSpeed]
  rw [div_lt_div_iff_of_pos_right hB, ← sq_lt_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr p.one_lt_R) hB]

/-- The second ellipse reaches the target above the local circular speed. -/
lemma circularSpeed_lt_arrivalSpeed (p : Parameters) : 1 / √p.R < arrivalSpeed p := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  simp only [arrivalSpeed]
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

/-- Both burns of the outward Hohmann transfer are prograde. -/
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

/-- Limiting impulse from the unit circular orbit to radius `R` as the common apocentre
recedes to infinity. -/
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
  simp only [arrivalSpeed]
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

private lemma biparabolicCost_eq_reduced (R : ℝ) :
    biparabolicCost R = √2 * reducedCost (1 / R) 0 - 1 - 1 / √R := by
  simp only [biparabolicCost, reducedCost, sub_zero, add_zero, Real.sqrt_one, div_one,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
  ring

/-- Moving the common apocentre out to infinity gives the bi-parabolic transfer cost. -/
lemma tendsto_costOf_atTop {R : ℝ} (h : 1 < R) :
    Tendsto (fun B => costOf R B) atTop (𝓝 (biparabolicCost R)) := by
  have hc : ContinuousAt (fun x => √2 * reducedCost (1 / R) x - 1 - 1 / √R) 0 := by
    simp only [reducedCost]
    fun_prop (disch := norm_num)
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [biparabolicCost_eq_reduced]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop R] with B hB
  simpa only [Function.comp_apply, cost_eq_costOf, one_div] using
    (cost_eq_reduced ⟨R, B, h, hB⟩).symm

/-!
## C. The cubic threshold for bielliptic savings

Write `r = 1 / R` and `x = 1 / B`. The cost difference vanishes at `x = r`.
Factoring out a positive multiple of `√(1 + r) - √(1 + x)` leaves a monotone expression,
so an upper bound at `x = r` suffices for every finite transfer.
-/

/-- The factor controlling the sign of the cost difference for `0 < x < r < 1`. -/
private def gap (r x : ℝ) : ℝ :=
  let a := √(1 + r)
  let b := √(1 + x)
  √(r + x) - b + √(r + r) - a + 2 * (a + b) / (a * b + 2)

private lemma reducedCost_eq {r x : ℝ} (hx : 0 ≤ x) :
    reducedCost r x = 2 / √(1 + x) - √(1 + x) + √(r + x) := by
  simp only [reducedCost]
  congr 1
  field_simp
  linarith [Real.sq_sqrt (show 0 ≤ 1 + x by positivity)]

private lemma reducedCost_sub {r x : ℝ} (hx : 0 ≤ x) (hxr : x < r) :
    reducedCost r x - reducedCost r r =
      (√(1 + r) - √(1 + x)) * (1 + 2 / (√(1 + r) * √(1 + x))) /
      (√(r + x) + √(r + r)) * gap r x := by
  have hr := hx.trans_lt hxr
  rw [reducedCost_eq hx, reducedCost_eq hr.le]
  simp only [gap]
  set a := √(1 + r)
  set b := √(1 + x)
  set d := √(r + x)
  set e := √(r + r)
  have ha₀ : 0 < a := by positivity
  have hb₀ : 0 < b := by positivity
  have hd₀ : 0 < d := by positivity
  have he₀ : 0 < e := by positivity
  have he : e - d = (a - b) * (a + b) / (d + e) := by
    rw [eq_div_iff (by positivity)]
    have ha : a ^ 2 = 1 + r := Real.sq_sqrt (by positivity)
    have hb : b ^ 2 = 1 + x := Real.sq_sqrt (by positivity)
    have hd : d ^ 2 = r + x := Real.sq_sqrt (by positivity)
    have he : e ^ 2 = r + r := Real.sq_sqrt (by positivity)
    linarith
  calc
    _ = (a - b) * (1 + 2 / (a * b)) - (e - d) := by field_simp; ring
    _ = _ := by
      rw [he]
      field_simp
      ring

/-- The difference of the two moving square roots increases with reciprocal radius. -/
private lemma root_sub_le {r x y : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    √(r + x) - √(1 + x) ≤ √(r + y) - √(1 + y) := by
  have hy := hx.trans hxy
  have rat (z : ℝ) (hz : 0 ≤ z) :
      √(r + z) - √(1 + z) = -((1 - r) / (√(r + z) + √(1 + z))) := by
    rw [← neg_div, eq_div_iff (by positivity), mul_comm, ← sq_sub_sq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [rat x hx, rat y hy, neg_le_neg_iff]
  have := sub_nonneg.mpr hr₁
  gcongr

private lemma gap_mono_strict {r x y : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hx : 0 ≤ x) (hxy : x < y) :
    gap r x < gap r y := by
  have hy := hx.trans hxy.le
  simp only [gap]
  refine add_lt_add_of_le_of_lt
    (sub_le_sub (add_le_add (root_sub_le hr hr₁.le hx hxy.le) le_rfl) le_rfl) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha : 0 < 2 - √(1 + r) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
  have hb : √(1 + x) < √(1 + y) := by gcongr
  linarith only [mul_pos ha (sub_pos.mpr hb)]

/-- The factor omitted from `gap` is positive for every admissible transfer. -/
private lemma cost_gap (p : Parameters) :
    ∃ k : ℝ, 0 < k ∧ cost p - hohmannCost p.R = k * gap (1 / p.R) (1 / p.B) := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  have hx : 1 / p.B < 1 / p.R := one_div_lt_one_div_of_lt hR p.R_lt_B
  have hab : √(1 + 1 / p.B) < √(1 + 1 / p.R) := by gcongr
  rw [cost_eq_reduced, hohmannCost_eq_reduced p.one_lt_R, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right, ← mul_sub, reducedCost_sub (by positivity) hx, ← mul_assoc]
  exact ⟨_, by positivity, rfl⟩

private lemma gap_self_factor {r : ℝ} (hr : 0 < r) :
    ∃ k : ℝ, 0 < k ∧ gap r r * k = r ^ 3 + 9 * r ^ 2 + 15 * r - 1 := by
  let a := √(1 + r)
  let b := √(r + r)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ha₂ : a ^ 2 = 1 + r := Real.sq_sqrt (by positivity)
  have hb₂ : b ^ 2 = r + r := Real.sq_sqrt (by positivity)
  have he : gap r r * ((a * a + 2) / 2) = b * (a ^ 2 + 2) - a ^ 3 := by
    simp only [gap, show √(1 + r) = a from rfl, show √(r + r) = b from rfl]
    field_simp
    ring
  refine ⟨(a * a + 2) / 2 * (b * (a ^ 2 + 2) + a ^ 3), by positivity, ?_⟩
  rw [← mul_assoc, he, mul_comm (_ - _) (_ + _), ← sq_sub_sq, mul_pow, hb₂,
    ← pow_mul, mul_comm 3 2, pow_mul, ha₂]
  ring

private lemma gap_self_neg_iff {r : ℝ} (hr : 0 < r) :
    gap r r < 0 ↔ r ^ 3 + 9 * r ^ 2 + 15 * r < 1 := by
  obtain ⟨k, hk, he⟩ := gap_self_factor hr
  rw [← mul_lt_mul_iff_left₀ hk, zero_mul, he, sub_neg]

private lemma gap_self_neg {r : ℝ} (hr : 0 < r) (h : r ≤ 1 / 16) : gap r r < 0 := by
  have hc : r ^ 3 + 9 * r ^ 2 + 15 * r < 1 := by
    calc
      _ ≤ (1 / 16 : ℝ) ^ 3 + 9 * (1 / 16 : ℝ) ^ 2 + 15 * (1 / 16 : ℝ) := by gcongr
      _ < 1 := by norm_num
  exact (gap_self_neg_iff hr).mpr hc

private lemma gap_self_nonpos_iff {R : ℝ} (hR : 0 < R) :
    gap (1 / R) (1 / R) ≤ 0 ↔ 15 * R ^ 2 + 9 * R + 1 ≤ R ^ 3 := by
  obtain ⟨k, hk, he⟩ := gap_self_factor (by positivity : 0 < 1 / R)
  rw [← mul_le_mul_iff_left₀ hk, zero_mul, he, sub_nonpos]
  field_simp
  constructor <;> intro h <;> linarith

/-- At or above the cubic threshold, every finite outward bielliptic transfer saves impulse. -/
theorem cost_lt_hohmannCost_of_cubic (p : Parameters)
    (h : 15 * p.R ^ 2 + 9 * p.R + 1 ≤ p.R ^ 3) : cost p < hohmannCost p.R := by
  have hR := zero_lt_one.trans p.one_lt_R
  have hB := hR.trans p.R_lt_B
  have hr : 1 / p.R < 1 := by rw [div_lt_iff₀ hR]; simpa using p.one_lt_R
  have hx := one_div_lt_one_div_of_lt hR p.R_lt_B
  have hg := gap_mono_strict (by positivity) hr (by positivity) hx
  obtain ⟨k, hk, he⟩ := cost_gap p
  rw [← sub_neg, he]
  exact mul_neg_of_pos_of_neg hk (hg.trans_le ((gap_self_nonpos_iff hR).mpr h))

private lemma cubic_of_sixteen_le {R : ℝ} (h : 16 ≤ R) :
    15 * R ^ 2 + 9 * R + 1 ≤ R ^ 3 := by
  have hR : 0 < R := by linarith
  exact (gap_self_nonpos_iff hR).mp
    (gap_self_neg (by positivity) (one_div_le_one_div_of_le (by norm_num) h)).le

/-- At radius ratios of at least sixteen, every outward bielliptic transfer uses less
total impulse than the direct Hohmann transfer. -/
theorem cost_lt_hohmannCost_of_sixteen_le (p : Parameters) (h : 16 ≤ p.R) :
    cost p < hohmannCost p.R :=
  cost_lt_hohmannCost_of_cubic p (cubic_of_sixteen_le h)

/-!
### C.1. Necessity of the cubic condition

Below the threshold, continuity preserves the positive sign for apocentres just beyond
the target circle.
-/

private lemma exists_dearer {R : ℝ} (h : 1 < R)
    (hg : 0 < gap (1 / R) (1 / R)) :
    ∃ p : Parameters, p.R = R ∧ hohmannCost R < cost p := by
  have hR := zero_lt_one.trans h
  have hc : ContinuousAt (fun B => gap (1 / R) (1 / B)) R := by
    simp only [gap]
    fun_prop (disch := positivity)
  have hp : ∀ᶠ B in 𝓝[>] R, 0 < gap (1 / R) (1 / B) :=
    (hc.eventually (lt_mem_nhds hg)).filter_mono nhdsWithin_le_nhds
  obtain ⟨B, hb, hB⟩ := (hp.and self_mem_nhdsWithin).exists
  let p : Parameters := ⟨R, B, h, hB⟩
  obtain ⟨k, hk, he⟩ := cost_gap p
  have hpos : 0 < cost p - hohmannCost p.R := he.symm ▸ mul_pos hk hb
  exact ⟨p, rfl, sub_pos.mp hpos⟩

/-- Every outward bielliptic transfer to a fixed target beats Hohmann exactly when the
radius ratio satisfies the cubic inequality. -/
theorem forall_cost_lt_hohmannCost_iff {R : ℝ} (h : 1 < R) :
    (∀ p : Parameters, p.R = R → cost p < hohmannCost p.R) ↔
      15 * R ^ 2 + 9 * R + 1 ≤ R ^ 3 := by
  have hR := zero_lt_one.trans h
  constructor
  · intro hall
    rw [← gap_self_nonpos_iff hR]
    by_contra! hg
    obtain ⟨p, hp, hd⟩ := exists_dearer h hg
    exact (hall p hp).not_ge (by rw [hp]; exact hd.le)
  · intro hc p hp
    exact cost_lt_hohmannCost_of_cubic p (hp.symm ▸ hc)

/-!
## D. Cost comparison at small radius ratios

The cost need not be monotone in the apocentre radius. The sign factor is smallest at
`x = 0`, where elementary bounds on the square roots suffice for the comparison.
-/

private lemma gap_zero_nonneg_iff {R : ℝ} (h : 1 < R) :
    0 ≤ gap (1 / R) 0 ↔ hohmannCost R ≤ biparabolicCost R := by
  have hR := zero_lt_one.trans h
  have hr : 0 < 1 / R := by positivity
  have ha : √(1 + 0) < √(1 + 1 / R) := by gcongr
  rw [biparabolicCost_eq_reduced, hohmannCost_eq_reduced h,
    sub_le_sub_iff_right, sub_le_sub_iff_right,
    mul_le_mul_iff_right₀ (by positivity), ← sub_nonneg (a := reducedCost (1 / R) 0),
    reducedCost_sub le_rfl hr,
    mul_nonneg_iff_of_pos_left (by positivity)]

/-- Hohmann beats every finite outward bielliptic transfer exactly when it costs
at most as much as the bi-parabolic limit. -/
theorem forall_hohmannCost_lt_cost_iff {R : ℝ} (h : 1 < R) :
    (∀ p : Parameters, p.R = R → hohmannCost p.R < cost p) ↔
      hohmannCost R ≤ biparabolicCost R := by
  constructor
  · intro hall
    apply ge_of_tendsto (tendsto_costOf_atTop h)
    filter_upwards [eventually_gt_atTop R] with B hB
    exact (hall ⟨R, B, h, hB⟩ rfl).le
  · intro hc p hp
    subst R
    have hR := zero_lt_one.trans h
    have hB := hR.trans p.R_lt_B
    have hr : 1 / p.R < 1 := by rw [div_lt_iff₀ hR]; simpa using h
    have hg := gap_mono_strict (by positivity) hr le_rfl (by positivity : 0 < 1 / p.B)
    obtain ⟨k, hk, he⟩ := cost_gap p
    rw [← sub_pos, he]
    exact mul_pos hk (((gap_zero_nonneg_iff h).mpr hc).trans_lt hg)

/-!
### D.1. The exact lower threshold
-/

private lemma cost_comparison_radicals {R : ℝ} (h : 1 < R) :
    hohmannCost R ≤ biparabolicCost R ↔
      R - 1 ≤ √(1 + R) * (√R + 1 - √2) := by
  have hR := zero_lt_one.trans h
  have ht := Real.sq_sqrt hR.le
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (biparabolicCost R - hohmannCost R) * (√R * √(1 + R)) =
      √2 * (√(1 + R) * (√R + 1 - √2) - (R - 1)) := by
    rw [biparabolicCost, hohmannCost_eq_burns h, hohmannPeri, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num)]
    field_simp
    ring_nf
    rw [ht, hs]
    ring
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (by positivity : 0 < √R * √(1 + R)),
    he, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

private lemma first_squaring {R : ℝ} (h : 1 < R) :
    R - 1 ≤ √(1 + R) * (√R + 1 - √2) ↔
      (R + 1) * √R ≤ (1 + 2 * √2) * R - 1 := by
  have hR := zero_lt_one.trans h
  have ht := Real.sq_sqrt hR.le
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht₁ : 1 < √R := by rw [Real.lt_sqrt (by norm_num)]; simpa
  have hs₁ : 1 < √(2 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb : 0 < √R + 1 - √2 := by nlinarith
  rw [← sq_le_sq₀ (sub_nonneg.mpr h.le) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), ← sub_nonneg, ← sub_nonneg (a := (1 + 2 * √2) * R - 1)]
  have he : (1 + R) * (√R + 1 - √2) ^ 2 - (R - 1) ^ 2 =
      2 * (√2 - 1) * ((1 + 2 * √2) * R - 1 - (R + 1) * √R) := by
    ring_nf
    rw [hs, ht]
    ring
  rw [he, mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) (sub_pos.mpr hs₁))]

/-- The lower threshold for an outward transfer is determined by a cubic over ℚ(√2). -/
lemma hohmannCost_le_biparabolicCost_iff {R : ℝ} (h : 1 < R) :
    hohmannCost R ≤ biparabolicCost R ↔
      R ^ 3 - (7 + 4 * √2) * R ^ 2 + (3 + 4 * √2) * R - 1 ≤ 0 := by
  have hR := zero_lt_one.trans h
  have hb : 0 ≤ (1 + 2 * √2) * R - 1 := by
    linarith [mul_nonneg (Real.sqrt_nonneg 2) hR.le]
  rw [cost_comparison_radicals h, first_squaring h, ← sq_le_sq₀ (by positivity) hb,
    mul_pow, Real.sq_sqrt hR.le]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> intro he <;> linarith only [he, congrArg (fun z => z * R ^ 2) hs]

/-!
### D.2. A sufficient integer bound
-/

private lemma root_sum_bound {r : ℝ} (hr : 1 / 11 ≤ r) (hr₁ : r ≤ 1) :
    2 / 3 + r / 2 < √r + √(r + r) := by
  have hr₀ : 0 ≤ r := by linarith
  have hlo : 3 / 10 ≤ √r := by
    rw [Real.le_sqrt (by norm_num) hr₀]
    linarith
  have hhi : √r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr₁
  have h₂ : 7 / 5 ≤ √(2 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [← two_mul, Real.sqrt_mul (by norm_num)]
  have hs := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  linarith only [hs, Real.sq_sqrt hr₀, hlo, mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg r)]

/-- At the bi-parabolic endpoint the sign factor stays positive up to radius ratio eleven. -/
private lemma gap_zero_pos {r : ℝ} (hr : 1 / 11 ≤ r) (hr₁ : r ≤ 1) : 0 < gap r 0 := by
  have hr₀ : 0 ≤ r := by linarith
  have ha : 1 ≤ √(1 + r) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hu : √(1 + r) ≤ 1 + r / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg r]
  have hf : 4 / 3 ≤ 2 * (√(1 + r) + 1) / (√(1 + r) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  simp only [gap, add_zero, Real.sqrt_one, mul_one]
  linarith [root_sum_bound hr hr₁]

/-- At radius ratios of at most eleven, the direct Hohmann transfer uses less total impulse
than every outward bielliptic transfer. -/
theorem hohmannCost_lt_cost_of_le_eleven (p : Parameters) (h : p.R ≤ 11) :
    hohmannCost p.R < cost p := by
  have hr := one_div_le_one_div_of_le (zero_lt_one.trans p.one_lt_R) h
  have hr₁ : 1 / p.R ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_one.trans p.one_lt_R)]
    simpa using p.one_lt_R.le
  exact (forall_hohmannCost_lt_cost_iff p.one_lt_R).mpr
    ((gap_zero_nonneg_iff p.one_lt_R).mp (gap_zero_pos hr hr₁).le) p rfl

/-!
## E. The intermediate regime
-/

/-- Between the thresholds, some finite apocentres save impulse over Hohmann and
others require more impulse for the same target radius. -/
theorem exists_cheaper_and_dearer {R : ℝ} (h : 1 < R)
    (hl : biparabolicCost R < hohmannCost R) (hu : R ^ 3 < 15 * R ^ 2 + 9 * R + 1) :
    ∃ p q : Parameters, p.R = R ∧ q.R = R ∧ cost p < hohmannCost R ∧ hohmannCost R < cost q := by
  have hg := lt_of_not_ge (fun he => hu.not_ge ((gap_self_nonpos_iff
    (zero_lt_one.trans h)).mp he))
  obtain ⟨q, hq, hd⟩ := exists_dearer h hg
  have hc := (tendsto_costOf_atTop h).eventually (gt_mem_nhds hl)
  obtain ⟨B, hb, hB⟩ := (hc.and (eventually_gt_atTop R)).exists
  exact ⟨⟨R, B, h, hB⟩, q, rfl, hq, hb, hd⟩

end ClassicalMechanics.HohmannOptimality.Bielliptic
