/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RicciCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the static spherical metric

The Einstein tensor `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`
and the vacuum equations it satisfies.

## i. Overview

The Einstein tensor is the trace reversal of the Ricci tensor, so for the static spherical metric it
is built from the four diagonal Ricci components of `Metrics/Spherical/RicciCurv.lean` and the Ricci
scalar. Its four diagonal components separate into two kinds: `G_{tt}` and `G_{rr}` depend on `f`
and `f'` alone, while `G_{θθ}` and `G_{φφ}` carry the second derivative of `f`.

The two kinds are the two vacuum equations. `G_{tt} = 0` is `1 - f - r f' = 0`, whose solutions are
`f = 1 - 2M/r`; `G_{θθ} = 0` is `r f'' + 2 f' = 0`, which is the derivative of the first equation
along the same solution. The radial component carries neither, since it vanishes whenever `G_{tt}`
does, and the azimuthal component repeats `G_{θθ}` up to `sin²θ`. These are the equations solved by
the Schwarzschild, Kottler and Reissner–Nordström metrics, so the components below are the ones
those spacetimes are checked against.

The twelve off-diagonal components vanish, since the metric has no cross term and the Ricci tensor
has none either, so the field equations are four equations in all. The two above are the only
independent ones: `einstein_eq_zero_of_vacuum` records that they make every diagonal component
vanish at once.

## ii. Key results

- `Metrics.Spherical.einstein_tt` : `G_{tt} = f (1 - f - r f') / r²`.
- `Metrics.Spherical.einstein_rr` : `G_{rr} = (r f' + f - 1) / (r² f)`.
- `Metrics.Spherical.einstein_thetatheta` : `G_{θθ} = r (r f'' + 2 f') / 2`.
- `Metrics.Spherical.einstein_phiphi` : `G_{φφ} = r (r f'' + 2 f') sin²θ / 2`.
- `Metrics.Spherical.einstein_tt_eq_zero_iff` : `G_{tt} = 0 ↔ r f' + f = 1`.
- `Metrics.Spherical.einstein_thetatheta_eq_zero_iff` : `G_{θθ} = 0 ↔ r f'' + 2 f' = 0`.
- `Metrics.Spherical.einstein_tr_eq_zero` : `G_{σν} = 0` for `σ ≠ ν`, with one lemma per ordered
  pair.
- `Metrics.Spherical.einstein_eq_zero_of_vacuum` : the two vacuum equations make `G_{σσ} = 0`.
- `Metrics.Spherical.ricciScalar_eq_zero_of_vacuum` : the two vacuum equations force `R = 0`.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal components
- C. The vacuum equations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 (Sec. 23.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4
  (https://arxiv.org/pdf/gr-qc/9712019#page=110). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. The diagonal components

Each component is `Ric_{σσ} - (1/2) R g_{σσ}`, so the proofs substitute the Ricci component of
`Metrics/Spherical/RicciCurv.lean`, the Ricci scalar and the metric component, and reduce the result
to an identity in `f`, `f'`, `f''`, `r` and `sin θ`.

-/

/-- The time-time component, `G_{tt} = f (1 - f - r f') / r²`. Setting it to zero is the first-order
vacuum equation `r f' + f = 1`. -/
lemma einstein_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      S.metricFn (radius x) *
          (1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x)) /
        (radius x) ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp,
    ricciScalar_eq S x hx hcont hd hf hf0 hf', ricci_tt S x hx hcont hd hf hf0 hf']
  simp only [gComp_tt]
  field_simp [hx.1, hf0]
  ring

/-- The radial component, `G_{rr} = (r f' + f - 1) / (r² f)`. It vanishes whenever the time-time
component does, so it adds no equation of its own. -/
lemma einstein_rr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      (radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) - 1) /
        ((radius x) ^ 2 * S.metricFn (radius x)) := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp,
    ricciScalar_eq S x hx hcont hd hf hf0 hf', ricci_rr S x hx hcont hd hf hf0 hf']
  simp only [gComp_rr]
  field_simp [hx.1, hf0]
  ring

/-- The polar component, `G_{θθ} = r (r f'' + 2 f') / 2`. Setting it to zero is the second vacuum
equation `r f'' + 2 f' = 0`, the derivative of the first. -/
lemma einstein_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      radius x * (radius x * deriv (deriv S.metricFn) (radius x) +
          2 * deriv S.metricFn (radius x)) /
        2 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp,
    ricciScalar_eq S x hx hcont hd hf hf0 hf', ricci_thetatheta S x hx hcont hd hf hf0]
  simp only [gComp_thetatheta]
  field_simp [hx.1, hf0]
  ring

/-- The azimuthal component, `G_{φφ} = r (r f'' + 2 f') sin²θ / 2`: the polar component scaled by
the azimuthal scale `sin²θ` of the chart. -/
lemma einstein_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      radius x * (radius x * deriv (deriv S.metricFn) (radius x) +
          2 * deriv S.metricFn (radius x)) *
          Real.sin (polar x) ^ 2 /
        2 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp,
    ricciScalar_eq S x hx hcont hd hf hf0 hf', ricci_phiphi S x hx hcont hd hf hf0]
  simp only [gComp_phiphi]
  field_simp [hx.1, hx.2.2, hf0]
  ring

/-!

## B. The off-diagonal components

For `σ ≠ ν` the metric has no cross term, so `G_{σν} = Ric_{σν}` aside from a vanishing term, and
  the Ricci component of the chart vanishes
already.

-/

/-- The t-r component, `G_{tr} = 0`: the Ricci component `ricci_tr_eq_zero` vanishes and the metric
has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_tr_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_tr_eq_zero S x hx hcont
    hd hf hf0
    hf']
  simp [gComp_off]

/-- The t-θ component, `G_{tθ} = 0`: the Ricci component `ricci_ttheta_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_ttheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_ttheta_eq_zero S x hx
    hcont hd hf
    hf0]
  simp [gComp_off]

/-- The t-φ component, `G_{tφ} = 0`: the Ricci component `ricci_tphi_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_tphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_tphi_eq_zero S x hx hcont
    hd hf
    hf0]
  simp [gComp_off]

/-- The r-t component, `G_{rt} = 0`: the Ricci component `ricci_rt_eq_zero` vanishes and the metric
has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_rt_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_rt_eq_zero S x hx hcont
    hd hf hf0
    hf']
  simp [gComp_off]

/-- The r-θ component, `G_{rθ} = 0`: the Ricci component `ricci_rtheta_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_rtheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_rtheta_eq_zero S x hx
    hcont hd hf
    hf0 hf']
  simp [gComp_off]

/-- The r-φ component, `G_{rφ} = 0`: the Ricci component `ricci_rphi_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_rphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_rphi_eq_zero S x hx hcont
    hd hf hf0
    hf']
  simp [gComp_off]

/-- The θ-t component, `G_{θt} = 0`: the Ricci component `ricci_thetat_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_thetat_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_thetat_eq_zero S x hx
    hcont hd hf
    hf0]
  simp [gComp_off]

/-- The θ-r component, `G_{θr} = 0`: the Ricci component `ricci_thetar_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_thetar_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_thetar_eq_zero S x hx
    hcont hd hf
    hf0]
  simp [gComp_off]

/-- The θ-φ component, `G_{θφ} = 0`: the Ricci component `ricci_thetaphi_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_thetaphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_thetaphi_eq_zero S x hx
    hcont hd hf
    hf0]
  simp [gComp_off]

/-- The φ-t component, `G_{φt} = 0`: the Ricci component `ricci_phit_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_phit_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_phit_eq_zero S x hx hcont
    hd hf
    hf0]
  simp [gComp_off]

/-- The φ-r component, `G_{φr} = 0`: the Ricci component `ricci_phir_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_phir_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_phir_eq_zero S x hx hcont
    hd hf
    hf0]
  simp [gComp_off]

/-- The φ-θ component, `G_{φθ} = 0`: the Ricci component `ricci_phitheta_eq_zero` vanishes and the
metric has
no cross term, so the trace reversal adds nothing. -/
lemma einstein_phitheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.einsteinComp_def, toCoordinateMetric_gComp, ricci_phitheta_eq_zero S x hx
    hcont hd hf
    hf0]
  simp [gComp_off]

/-!

## C. The vacuum equations

The two kinds of component give the two vacuum equations of the ansatz. The time component is the
first-order equation `r f' + f = 1`; the polar component is its derivative, `r f'' + 2 f' = 0`.

-/

/-- The time component vanishes exactly when `r f' + f = 1`, the first-order vacuum equation of the
static spherically symmetric ansatz. -/
lemma einstein_tt_eq_zero_iff (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inl 0) = 0 ↔
      radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) = 1 := by
  rw [einstein_tt S x hx hcont hd hf hf0 hf']
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hf0
      · linarith
    · exact absurd h1 (pow_ne_zero 2 hx.1)
  · intro h
    rw [show 1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x) = 0 by linarith]
    simp

/-- The polar component vanishes exactly when `r f'' + 2 f' = 0`. -/
lemma einstein_thetatheta_eq_zero_iff (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inr 1) = 0 ↔
      radius x * deriv (deriv S.metricFn) (radius x) + 2 * deriv S.metricFn (radius x) = 0 := by
  rw [einstein_thetatheta S x hx hcont hd hf hf0 hf']
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hx.1
      · linarith
    · exact absurd h1 (by norm_num)
  · intro h
    rw [h]
    simp

/-- In vacuum the Ricci scalar vanishes: the two vacuum equations make
`R = (-r² f'' - 4 r f' - 2 f + 2) / r² = -2 (r f' + f - 1) / r² - (r f'' + 2 f') / r`, whose two
terms are zero. -/
lemma ricciScalar_eq_zero_of_vacuum (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (h1 : radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) = 1)
    (h2 : radius x * deriv (deriv S.metricFn) (radius x) + 2 * deriv S.metricFn (radius x) = 0) :
    (toCoordinateMetric S).ricciScalar x = 0 := by
  rw [ricciScalar_eq S x hx hcont hd hf hf0 hf']
  have hn : -((radius x) ^ 2) * deriv (deriv S.metricFn) (radius x) -
        4 * radius x * deriv S.metricFn (radius x) - 2 * S.metricFn (radius x) + 2 =
      -(radius x) * (radius x * deriv (deriv S.metricFn) (radius x) +
          2 * deriv S.metricFn (radius x)) -
        2 * (radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) - 1) := by
    ring
  rw [hn, h2, h1]
  simp

/-- The two vacuum equations make every diagonal component of the Einstein tensor vanish, so the
chart is a vacuum solution: the time and radial components vanish by `r f' + f = 1`, and the polar
and azimuthal ones by `r f'' + 2 f' = 0`. -/
lemma einstein_eq_zero_of_vacuum (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (h1 : radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) = 1)
    (h2 : radius x * deriv (deriv S.metricFn) (radius x) + 2 * deriv S.metricFn (radius x) = 0) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inl 0) = 0 ∧
      (toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inr 0) = 0 ∧
      (toCoordinateMetric S).einsteinComp x (Sum.inr 1) (Sum.inr 1) = 0 ∧
      (toCoordinateMetric S).einsteinComp x (Sum.inr 2) (Sum.inr 2) = 0 := by
  refine ⟨(einstein_tt_eq_zero_iff S x hx hcont hd hf hf0 hf').mpr h1, ?_, ?_, ?_⟩
  · rw [einstein_rr S x hx hcont hd hf hf0 hf',
      show radius x * deriv S.metricFn (radius x) + S.metricFn (radius x) - 1 = 0 by linarith]
    simp
  · exact (einstein_thetatheta_eq_zero_iff S x hx hcont hd hf hf0 hf').mpr h2
  · rw [einstein_phiphi S x hx hcont hd hf hf0 hf', h2]
    ring

end Metrics.Spherical

end GeneralRelativity
