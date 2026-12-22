/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.Metrics.BoyerLindquist.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kerr–Newman spacetime in Boyer–Lindquist coordinates

The Kerr–Newman metric in Boyer–Lindquist coordinates `(t, r, θ, φ)`, with its rational inverse
and the rational Christoffel symbols, recorded to show why the Kerr–Schild form is used for the
rotating black hole. The radial functions are defined in `Metrics/BoyerLindquist/Basic.lean`.

## i. Overview

The Kerr–Newman spacetime of mass `M`, charge `Q` and spin `a` has the Boyer–Lindquist form

`ds² = (1 - μ/Σ) dt² + 2 a μ sin²θ/Σ dt dφ - Σ/Δ dr² - Σ dθ² - A sin²θ/Σ dφ²`,

where `Σ = r² + a² cos²θ`, `Δ = r² - 2 M r + a² + Q²`, `μ = 2 M r - Q²` and
`A = (r² + a²)² - a² Δ sin²θ`. The time and azimuthal components are both nonzero, so the
inverse metric requires inverting the `(t, φ)` block. Its entries are rational functions with
denominators `Σ Δ`, and the Christoffel symbols then carry higher powers of these denominators.

This is the calculation that the Kerr–Schild chart of `Metrics/KerrSchild/KerrNewman.lean` avoids:
there the metric is the flat Minkowski metric plus the rank-one term `H k k`, and the inverse is
the exact rank-one formula without inverting a coordinate block. Because that inverse is a
finite algebraic expression, packaging the Kerr–Schild chart as a `CoordinateMetric` does not
need a rational matrix inverse or `field_simp`. Doran and Painlevé–Gullstrand coordinates are
also horizon-penetrating alternatives to Boyer–Lindquist coordinates, but they do not give the
rank-one flat-background inverse. Mass, charge and spin are in geometric units with the speed of
light set to one.

## ii. Key results

- `kerrNewmanSigma`, `kerrNewmanMu`, `kerrNewmanDelta`, `kerrNewmanAxialFactor` : the
  Boyer–Lindquist auxiliary functions `Σ`, `μ`, `Δ` and `A`.
- `tphi_det_id` : the `(t, φ)` block determinant identity
  `(Σ - μ) A + μ² a² sin²θ = Σ² Δ`.
- `gComp`, `ginvComp` : the Boyer–Lindquist metric and its rational inverse components.
- `gComp_eq`, `ginvComp_eq` : the defining formulas for the metric and inverse components.
- `kerrNewmanMetric` : the Boyer–Lindquist Kerr–Newman metric as a `CoordinateMetric 3`.
- `christoffelTtr`, `christoffelTtr_eq` : the closed-form symbol `Γ^t_{tr}` with
  denominator `Σ² Δ` and the proof that the coordinate Christoffel symbol equals it.
- `christoffelRtt`, `christoffelRtt_eq` : the closed-form symbol `Γ^r_{tt}` with denominator
  `Σ³` and the proof that the coordinate Christoffel symbol equals it.

## iii. Table of contents

- A. The Boyer–Lindquist metric
- B. The inverse metric and the Christoffel symbol

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 3,
  Kerr–Schild coordinates (https://arxiv.org/pdf/1410.6626#page=16).
  [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime
open scoped SpaceTime

namespace Metrics.BoyerLindquist

/-!

## A. The Boyer–Lindquist metric

The radial and polar coordinate functions `Σ`, `μ`, `Δ` and `A` collect the mass, charge and spin
dependence of the Boyer–Lindquist Kerr–Newman metric. The coordinates are arranged as
`x = (t, r, θ, φ)`, so the time slot is `Sum.inl 0` and the spatial slots `Sum.inr 0`, `Sum.inr 1`
and `Sum.inr 2` are `r`, `θ` and `φ`. These functions are defined in
`Metrics/BoyerLindquist/Basic.lean`.

-/

/-- The covariant components of the Boyer–Lindquist Kerr–Newman metric in the coordinates
`(t, r, θ, φ)`. -/
noncomputable def gComp (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then
    1 - kerrNewmanMu M Q x / kerrNewmanSigma a x
  else if (μ = Sum.inl 0 ∧ ν = Sum.inr 2) ∨ (μ = Sum.inr 2 ∧ ν = Sum.inl 0) then
    kerrNewmanMu M Q x * a * Real.sin (x (Sum.inr 1)) ^ 2 / kerrNewmanSigma a x
  else if μ = Sum.inr 0 ∧ ν = Sum.inr 0 then
    -kerrNewmanSigma a x / kerrNewmanDelta M Q a x
  else if μ = Sum.inr 1 ∧ ν = Sum.inr 1 then
    -kerrNewmanSigma a x
  else if μ = Sum.inr 2 ∧ ν = Sum.inr 2 then
    -kerrNewmanAxialFactor M Q a x * Real.sin (x (Sum.inr 1)) ^ 2 / kerrNewmanSigma a x
  else
    0

/-- The defining formula for the covariant Boyer–Lindquist Kerr–Newman components. -/
lemma gComp_eq (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp M Q a x μ ν =
      if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then
        1 - kerrNewmanMu M Q x / kerrNewmanSigma a x
      else if (μ = Sum.inl 0 ∧ ν = Sum.inr 2) ∨ (μ = Sum.inr 2 ∧ ν = Sum.inl 0) then
        kerrNewmanMu M Q x * a * Real.sin (x (Sum.inr 1)) ^ 2 / kerrNewmanSigma a x
      else if μ = Sum.inr 0 ∧ ν = Sum.inr 0 then
        -kerrNewmanSigma a x / kerrNewmanDelta M Q a x
      else if μ = Sum.inr 1 ∧ ν = Sum.inr 1 then
        -kerrNewmanSigma a x
      else if μ = Sum.inr 2 ∧ ν = Sum.inr 2 then
        -kerrNewmanAxialFactor M Q a x * Real.sin (x (Sum.inr 1)) ^ 2 / kerrNewmanSigma a x
      else
        0 := rfl

/-- The Boyer–Lindquist Kerr–Newman metric components are symmetric. -/
lemma gComp_symm (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp M Q a x μ ν = gComp M Q a x ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [gComp_eq]

/-!

## B. The inverse metric and the Christoffel symbol

The inverse of the Boyer–Lindquist metric has rational entries with denominators `Σ Δ` and
`Σ Δ sin²θ`. The time-azimuthal block uses the determinant identity `tphi_det_id`, which is why
the inverse is already a rational-function calculation before any Christoffel symbol is formed.

-/

/-- The contravariant components of the inverse Boyer–Lindquist Kerr–Newman metric. -/
noncomputable def ginvComp (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then
    kerrNewmanAxialFactor M Q a x /
      (kerrNewmanSigma a x * kerrNewmanDelta M Q a x)
  else if (μ = Sum.inl 0 ∧ ν = Sum.inr 2) ∨ (μ = Sum.inr 2 ∧ ν = Sum.inl 0) then
    kerrNewmanMu M Q x * a / (kerrNewmanSigma a x * kerrNewmanDelta M Q a x)
  else if μ = Sum.inr 0 ∧ ν = Sum.inr 0 then
    -kerrNewmanDelta M Q a x / kerrNewmanSigma a x
  else if μ = Sum.inr 1 ∧ ν = Sum.inr 1 then
    -1 / kerrNewmanSigma a x
  else if μ = Sum.inr 2 ∧ ν = Sum.inr 2 then
    -(kerrNewmanSigma a x - kerrNewmanMu M Q x) /
      (kerrNewmanSigma a x * kerrNewmanDelta M Q a x * Real.sin (x (Sum.inr 1)) ^ 2)
  else
    0

/-- The defining formula for the contravariant Boyer–Lindquist Kerr–Newman components. -/
lemma ginvComp_eq (M Q a : ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    ginvComp M Q a x μ ν =
      if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then
        kerrNewmanAxialFactor M Q a x /
          (kerrNewmanSigma a x * kerrNewmanDelta M Q a x)
      else if (μ = Sum.inl 0 ∧ ν = Sum.inr 2) ∨ (μ = Sum.inr 2 ∧ ν = Sum.inl 0) then
        kerrNewmanMu M Q x * a / (kerrNewmanSigma a x * kerrNewmanDelta M Q a x)
      else if μ = Sum.inr 0 ∧ ν = Sum.inr 0 then
        -kerrNewmanDelta M Q a x / kerrNewmanSigma a x
      else if μ = Sum.inr 1 ∧ ν = Sum.inr 1 then
        -1 / kerrNewmanSigma a x
      else if μ = Sum.inr 2 ∧ ν = Sum.inr 2 then
        -(kerrNewmanSigma a x - kerrNewmanMu M Q x) /
          (kerrNewmanSigma a x * kerrNewmanDelta M Q a x * Real.sin (x (Sum.inr 1)) ^ 2)
      else
        0 := rfl

/-- Away from `Σ = 0`, `Δ = 0` and the polar axis, the Boyer–Lindquist metric and its proposed
inverse contract to the Kronecker delta. -/
lemma sum_gComp_mul_ginvComp (M Q a : ℝ) (x : SpaceTime 3)
    (hSig : kerrNewmanSigma a x ≠ 0) (hDel : kerrNewmanDelta M Q a x ≠ 0)
    (hs : Real.sin (x (Sum.inr 1)) ≠ 0)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp M Q a x μ ρ * ginvComp M Q a x ρ ν) =
      if μ = ν then 1 else 0 := by
  have hid := tphi_det_id M Q a x
  fin_cases μ <;> fin_cases ν <;>
    simp [Fintype.sum_sum_type, gComp_eq, ginvComp_eq]
  all_goals field_simp [hSig, hDel, hs]
  all_goals ring_nf at hid ⊢
  all_goals exact hid

/-- The Boyer–Lindquist Kerr–Newman metric on the chart `Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`. -/
noncomputable def kerrNewmanMetric (M Q a : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (gComp M Q a) (ginvComp M Q a)
    {x | kerrNewmanSigma a x ≠ 0 ∧ kerrNewmanDelta M Q a x ≠ 0 ∧
      Real.sin (x (Sum.inr 1)) ≠ 0}
    (gComp_symm M Q a)
    (fun x hx μ ν => sum_gComp_mul_ginvComp M Q a x hx.1 hx.2.1 hx.2.2 μ ν)

/-- The domain of the Boyer–Lindquist Kerr–Newman chart. -/
@[simp] lemma kerrNewmanMetric_domain (M Q a : ℝ) :
    (kerrNewmanMetric M Q a).domain =
      {x | kerrNewmanSigma a x ≠ 0 ∧ kerrNewmanDelta M Q a x ≠ 0 ∧
        Real.sin (x (Sum.inr 1)) ≠ 0} := rfl

/-- The covariant components of the Boyer–Lindquist chart are `gComp`. -/
@[simp] lemma kerrNewmanMetric_gComp (M Q a : ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (kerrNewmanMetric M Q a).gComp x μ ν = gComp M Q a x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The contravariant components of the Boyer–Lindquist chart are `ginvComp`. -/
@[simp] lemma kerrNewmanMetric_ginvComp (M Q a : ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (kerrNewmanMetric M Q a).ginvComp x μ ν = ginvComp M Q a x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

/-- The radial-polar function `Σ` is differentiable everywhere. -/
private lemma differentiableAt_sigma (a : ℝ) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => kerrNewmanSigma a y) x := by
  simp only [kerrNewmanSigma_eq]
  have h0 : DifferentiableAt ℝ (fun y : SpaceTime 3 => y (Sum.inr 0)) x :=
    differentiableAt_coord (Sum.inr 0) x
  have h1 : DifferentiableAt ℝ (fun y : SpaceTime 3 => y (Sum.inr 1)) x :=
    differentiableAt_coord (Sum.inr 1) x
  have hcos : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.cos (y (Sum.inr 1))) x :=
    Real.differentiable_cos.differentiableAt.comp x h1
  exact (h0.pow 2).add ((hcos.pow 2).const_mul (a ^ 2))

/-- The mass-charge function `μ` is differentiable everywhere. -/
private lemma differentiableAt_mu (M Q : ℝ) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => kerrNewmanMu M Q y) x := by
  simp only [kerrNewmanMu_eq]
  exact ((differentiableAt_coord (Sum.inr 0) x).const_mul (2 * M)).sub_const (Q ^ 2)

/-- The squared sine of the polar coordinate is differentiable everywhere. -/
private lemma differentiableAt_sinSq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (y (Sum.inr 1)) ^ 2) x := by
  have h1 : DifferentiableAt ℝ (fun y : SpaceTime 3 => y (Sum.inr 1)) x :=
    differentiableAt_coord (Sum.inr 1) x
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (y (Sum.inr 1))) x :=
    Real.differentiable_sin.differentiableAt.comp x h1
  exact hsin.pow 2

/-- The radial derivative of the fixed-polar-coordinate function
`s ↦ s² + a² cos²θ`. -/
private lemma hasDerivAt_sigma_r (a θ r : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2 * Real.cos θ ^ 2) (2 * r) r :=
  ((hasDerivAt_pow 2 r).add_const (a ^ 2 * Real.cos θ ^ 2)).congr_deriv (by ring)

/-- The radial derivative of the mass-charge function `s ↦ 2 M s - Q²`. -/
private lemma hasDerivAt_mu_r (M Q r : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * M * s - Q ^ 2) (2 * M) r := by
  have h := ((hasDerivAt_const (x := r) (2 * M)).fun_mul (hasDerivAt_id r)).sub_const (Q ^ 2)
  exact h.congr_deriv (by ring)

/-- The radial derivative of the Boyer–Lindquist component `g_tt`. -/
lemma deriv_gComp_tt_r (M Q a : ℝ) (x : SpaceTime 3) (hSig : kerrNewmanSigma a x ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inl 0)) x =
      -2 * (M * kerrNewmanSigma a x - kerrNewmanMu M Q x * x (Sum.inr 0)) /
        kerrNewmanSigma a x ^ 2 := by
  let F : ℝ → ℝ → ℝ := fun s th =>
    1 - (2 * M * s - Q ^ 2) / (s ^ 2 + a ^ 2 * Real.cos th ^ 2)
  have hfun : (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inl 0)) =
      fun y => F (y (Sum.inr 0)) (y (Sum.inr 1)) := by
    funext y
    simp [F, gComp_eq, kerrNewmanMu_eq, kerrNewmanSigma_eq]
  have hFdiff : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => F (y (Sum.inr 0)) (y (Sum.inr 1))) x := by
    have hEq : (fun y : SpaceTime 3 => F (y (Sum.inr 0)) (y (Sum.inr 1))) =
        fun y => 1 - kerrNewmanMu M Q y * (kerrNewmanSigma a y)⁻¹ := by
      funext y
      simp [F, kerrNewmanMu_eq, kerrNewmanSigma_eq, div_eq_mul_inv]
    rw [hEq]
    exact (differentiableAt_const (1 : ℝ)).sub
      ((differentiableAt_mu M Q x).mul ((differentiableAt_sigma a x).inv hSig))
  have hderiv : HasDerivAt (fun s : ℝ => F s (x (Sum.inr 1)))
      (-2 * (M * (x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2) -
        (2 * M * x (Sum.inr 0) - Q ^ 2) * x (Sum.inr 0)) /
          (x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2) ^ 2)
      (x (Sum.inr 0)) := by
    have hnum := hasDerivAt_mu_r M Q (x (Sum.inr 0))
    have hden := hasDerivAt_sigma_r a (x (Sum.inr 1)) (x (Sum.inr 0))
    have hquot := hnum.div hden (by simpa [kerrNewmanSigma_eq] using hSig)
    exact ((hasDerivAt_const (x := x (Sum.inr 0)) (1 : ℝ)).sub hquot).congr_deriv (by ring)
  rw [hfun, SpaceTime.deriv_comp_coord_pair F (Sum.inr 0) (Sum.inr 1) x (by decide) hFdiff
    (Sum.inr 0)]
  simp only [↓reduceIte]
  rw [hderiv.deriv]
  simp [kerrNewmanSigma_eq, kerrNewmanMu_eq]

/-- The radial derivative of the Boyer–Lindquist component `g_tφ`. -/
lemma deriv_gComp_tphi_r (M Q a : ℝ) (x : SpaceTime 3) (hSig : kerrNewmanSigma a x ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inr 2)) x =
      2 * a * Real.sin (x (Sum.inr 1)) ^ 2 *
          (M * kerrNewmanSigma a x - kerrNewmanMu M Q x * x (Sum.inr 0)) /
        kerrNewmanSigma a x ^ 2 := by
  let F : ℝ → ℝ → ℝ := fun s th =>
    (2 * M * s - Q ^ 2) * a * Real.sin th ^ 2 / (s ^ 2 + a ^ 2 * Real.cos th ^ 2)
  have hfun : (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inr 2)) =
      fun y => F (y (Sum.inr 0)) (y (Sum.inr 1)) := by
    funext y
    simp [F, gComp_eq, kerrNewmanMu_eq, kerrNewmanSigma_eq]
  have hFdiff : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => F (y (Sum.inr 0)) (y (Sum.inr 1))) x := by
    have hEq : (fun y : SpaceTime 3 => F (y (Sum.inr 0)) (y (Sum.inr 1))) =
        fun y => (kerrNewmanMu M Q y * a * Real.sin (y (Sum.inr 1)) ^ 2) *
          (kerrNewmanSigma a y)⁻¹ := by
      funext y
      simp [F, kerrNewmanMu_eq, kerrNewmanSigma_eq, div_eq_mul_inv]
    rw [hEq]
    exact (((differentiableAt_mu M Q x).mul_const a).mul
      (differentiableAt_sinSq x)).mul ((differentiableAt_sigma a x).inv hSig)
  let D : ℝ := 2 * a * Real.sin (x (Sum.inr 1)) ^ 2 *
      (M * (x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2) -
        (2 * M * x (Sum.inr 0) - Q ^ 2) * x (Sum.inr 0)) /
      (x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2) ^ 2
  have hderiv : HasDerivAt (fun s : ℝ => F s (x (Sum.inr 1))) D (x (Sum.inr 0)) := by
    have hnum := (hasDerivAt_mu_r M Q (x (Sum.inr 0))).mul_const
      (a * Real.sin (x (Sum.inr 1)) ^ 2)
    have hden := hasDerivAt_sigma_r a (x (Sum.inr 1)) (x (Sum.inr 0))
    have hS : x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2 ≠ 0 := by
      simpa [kerrNewmanSigma_eq] using hSig
    have hquot := hnum.div hden hS
    have h : HasDerivAt
        (((fun y : ℝ => (2 * M * y - Q ^ 2) * (a * Real.sin (x (Sum.inr 1)) ^ 2)) /
          fun s : ℝ => s ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2)) D (x (Sum.inr 0)) :=
      hquot.congr_deriv (by simp [D]; ring)
    convert h using 1
    ext s
    simp [F, Pi.div_apply, mul_assoc]
  rw [hfun, SpaceTime.deriv_comp_coord_pair F (Sum.inr 0) (Sum.inr 1) x (by decide) hFdiff
    (Sum.inr 0)]
  simp only [↓reduceIte]
  rw [hderiv.deriv]
  simp [D, kerrNewmanSigma_eq, kerrNewmanMu_eq]

/-- Any component of the form `g_{rt}` vanishes identically, so its derivative vanishes. -/
private lemma deriv_gComp_rt (M Q a : ℝ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => gComp M Q a y (Sum.inr 0) (Sum.inl 0)) x = 0 := by
  have hfg : (fun y : SpaceTime 3 => gComp M Q a y (Sum.inr 0) (Sum.inl 0)) =ᶠ[nhds x]
      fun _ => 0 := Filter.Eventually.of_forall fun y => by simp [gComp_eq]
  rw [SpaceTime.deriv_congr_nhds μ hfg]
  exact SpaceTime.deriv_const_at μ 0 x

/-- Any component of the form `g_{tr}` vanishes identically, so its derivative vanishes. -/
private lemma deriv_gComp_tr (M Q a : ℝ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inr 0)) x = 0 := by
  have hfg : (fun y : SpaceTime 3 => gComp M Q a y (Sum.inl 0) (Sum.inr 0)) =ᶠ[nhds x]
      fun _ => 0 := Filter.Eventually.of_forall fun y => by simp [gComp_eq]
  rw [SpaceTime.deriv_congr_nhds μ hfg]
  exact SpaceTime.deriv_const_at μ 0 x

/-- Any component of the form `g_{rφ}` vanishes identically, so its derivative vanishes. -/
private lemma deriv_gComp_rphi (M Q a : ℝ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => gComp M Q a y (Sum.inr 0) (Sum.inr 2)) x = 0 := by
  have hfg : (fun y : SpaceTime 3 => gComp M Q a y (Sum.inr 0) (Sum.inr 2)) =ᶠ[nhds x]
      fun _ => 0 := Filter.Eventually.of_forall fun y => by simp [gComp_eq]
  rw [SpaceTime.deriv_congr_nhds μ hfg]
  exact SpaceTime.deriv_const_at μ 0 x

/-- The closed-form Boyer–Lindquist Christoffel symbol `Γ^t_{tr}`. -/
noncomputable def christoffelTtr (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  (M * x (Sum.inr 0) ^ 2 - M * a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2 -
      Q ^ 2 * x (Sum.inr 0)) * (x (Sum.inr 0) ^ 2 + a ^ 2) /
    (kerrNewmanSigma a x ^ 2 * kerrNewmanDelta M Q a x)

/-- At a regular point, the coordinate Christoffel symbol `Γ^t_{tr}` of the Boyer–Lindquist
Kerr–Newman chart equals `christoffelTtr`, a rational function with denominator `Σ² Δ`. -/
lemma christoffelTtr_eq (M Q a : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (kerrNewmanMetric M Q a).domain) :
    (kerrNewmanMetric M Q a).christoffel x (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      christoffelTtr M Q a x := by
  have hSig : kerrNewmanSigma a x ≠ 0 := hx.1
  have hDel : kerrNewmanDelta M Q a x ≠ 0 := hx.2.1
  have hs : Real.sin (x (Sum.inr 1)) ≠ 0 := hx.2.2
  rw [CoordinateMetric.christoffel_formula]
  simp only [kerrNewmanMetric_gComp, kerrNewmanMetric_ginvComp]
  simp [Fintype.sum_sum_type, ginvComp_eq,
    deriv_gComp_rt M Q a x (Sum.inl 0), deriv_gComp_tr M Q a x (Sum.inl 0),
    deriv_gComp_tr M Q a x (Sum.inr 2), deriv_gComp_rphi M Q a x (Sum.inl 0),
    deriv_gComp_tt_r M Q a x hSig, deriv_gComp_tphi_r M Q a x hSig,
    christoffelTtr]
  field_simp [hSig, hDel, hs]
  rw [kerrNewmanAxialFactor_eq_sigma]
  simp only [kerrNewmanSigma_eq, kerrNewmanMu_eq]
  ring

/-- The closed-form Boyer–Lindquist Christoffel symbol `Γ^r_{tt}`. -/
noncomputable def christoffelRtt (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  -kerrNewmanDelta M Q a x *
      (M * kerrNewmanSigma a x - kerrNewmanMu M Q x * x (Sum.inr 0)) /
    kerrNewmanSigma a x ^ 3

/-- At a regular point, the coordinate Christoffel symbol `Γ^r_{tt}` of the Boyer–Lindquist
Kerr–Newman chart equals `christoffelRtt`, a rational function with denominator `Σ³`. -/
lemma christoffelRtt_eq (M Q a : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (kerrNewmanMetric M Q a).domain) :
    (kerrNewmanMetric M Q a).christoffel x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) =
      christoffelRtt M Q a x := by
  have hSig : kerrNewmanSigma a x ≠ 0 := hx.1
  rw [CoordinateMetric.christoffel_formula]
  simp only [kerrNewmanMetric_gComp, kerrNewmanMetric_ginvComp]
  simp [ginvComp_eq,
    deriv_gComp_tr M Q a x (Sum.inl 0),
    deriv_gComp_tt_r M Q a x hSig, christoffelRtt]
  field_simp [hSig]

end Metrics.BoyerLindquist

end GeneralRelativity
