/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Physlib.Units.WithDim.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The MOG theory, enhancement factor, potential and acceleration

The MOG parameters, Yukawa enhancement factor, gravitational potential, running coupling and
radial acceleration.

## i. Overview

MOG parameterized by coupling `α` and inverse range `μ` modifies Newtonian gravity by the
Yukawa enhancement `1 + α (1 - e^{-μr})`. This file records the basic quantities, their
Newtonian limits, bounds, large-radius asymptotics, derivatives and differentiability.

## ii. Key results

- `MOGTheory`, `MOGTheory.yukawaEnhancementFactor`, `MOGTheory.potential` : the theory, its
  enhancement factor and potential.
- `MOGTheory.acceleration`, `MOGTheory.differentiableAt_acceleration` : inward radial acceleration
  and its differentiability away from the origin.
- `MOGAccelerationLaw`, `MOGEnhancementLaw` : dimension-tagged MOG acceleration and Yukawa
  enhancement laws.
- `MOGAccelerationLaw_isDimensionallyCorrect`, `MOGEnhancementLaw_isDimensionallyCorrect` :
  invariance of both laws under changes of units.

## iii. Table of contents

- A. The MOG enhancement factor, running coupling, and potential
- B. Bounds, Newtonian limits, and asymptotic behaviour
- C. Dimensional correctness

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open Dimension SpaceTime Metrics.Spherical
open scoped SpaceTime


/-!

## A. The MOG enhancement factor, running coupling, and potential

In `MOGTheory`, a repulsive massive vector field shifts the effective Newtonian attraction by the
exponential Yukawa factor `1 + α (1 - e^{-μ r})`. This module formalises only the
one-parameter Yukawa form (coupling `α`, inverse range `μ`); it does not derive
`α` or `μ` from the STVG action, and MOG remains a phenomenological alternative to dark matter
whose standing is assessed empirically (e.g. galaxy rotation curves and cluster lensing), not by
these algebraic identities alone.

-/

/-- Moffat's Modified Gravity (MOG / STVG) theory parameterized by coupling strength `α` and
inverse Yukawa range `μ`. -/
structure MOGTheory where
  /-- Dimensionless gravitational enhancement parameter `α`. -/
  α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ
  /-- Inverse Yukawa range parameter `μ`, of dimension `L⁻¹`. -/
  μ : WithDim L𝓭⁻¹ ℝ

/-- The MOG enhancement factor `1 + α (1 - e^{-μ r})` of a `MOGTheory`, as a function of the
distance `r`. -/
noncomputable def MOGTheory.yukawaEnhancementFactor (T : MOGTheory) (r : ℝ) : ℝ :=
  1 + T.α.val * (1 - Real.exp (-(T.μ.val * r)))

/-- The MOG gravitational potential `-(G M / r)` times the enhancement factor, for a `MOGTheory`,
a Newtonian constant `G : GravitationalConstant`, a source mass `M` and a distance `r`. -/
noncomputable def MOGTheory.potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  -((G.val * M) / r) * T.yukawaEnhancementFactor r

/-- The running effective gravitational coupling `G_eff(r) = G (1 + α (1 - e^{-μr}))` of a
`MOGTheory`, interpolating between `G` at short distances and `G (1 + α)` at large distances. -/
noncomputable def MOGTheory.effectiveGravitationalConstant (T : MOGTheory)
    (G : GravitationalConstant) (r : ℝ) : ℝ :=
  G.val * T.yukawaEnhancementFactor r

/-- The inward radial acceleration `GM/r² (1 + α - α (1 + μr) e^{-μr})` produced by the MOG
potential at distance `r`, obtained by differentiating the potential. -/
noncomputable def MOGTheory.acceleration (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  (G.val * M / r ^ 2) *
    (1 + T.α.val - T.α.val * (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)))

/-- The potential written in terms of the running effective coupling. -/
lemma MOGTheory.potential_eq_effectiveGravitationalConstant (T : MOGTheory)
    (G : GravitationalConstant) (M r : ℝ) :
    T.potential G M r = -((T.effectiveGravitationalConstant G r * M) / r) := by
  simp only [MOGTheory.potential, MOGTheory.effectiveGravitationalConstant]
  ring

/-- The potential splits as the `(1 + α)`-rescaled Newtonian potential plus the Yukawa
correction `α G M e^{-μr}/r`. -/
lemma MOGTheory.potential_decomposition (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) :
    T.potential G M r =
      -((1 + T.α.val) * (G.val * M) / r)
        + T.α.val * (G.val * M) * (Real.exp (-(T.μ.val * r)) / r) := by
  simp only [MOGTheory.potential, MOGTheory.yukawaEnhancementFactor]
  ring

/-!

## B. Bounds, Newtonian limits, and asymptotic behaviour

At short distances or vanishing vector couplings the enhancement factor collapses to `1`, while at
large radii it saturates asymptotically at `1 + α`.

-/

/-- At `r = 0`, the MOG enhancement factor is exactly `1`. -/
lemma MOGTheory.yukawaEnhancementFactor_zero (T : MOGTheory) :
    T.yukawaEnhancementFactor 0 = 1 := by
  simp [MOGTheory.yukawaEnhancementFactor]

/-- At zero coupling `α`, MOG reduces to Newtonian gravity: the enhancement factor is `1`. -/
lemma MOGTheory.yukawaEnhancementFactor_alpha_zero (μ : WithDim L𝓭⁻¹ ℝ) (r : ℝ) :
    (⟨⟨0⟩, μ⟩ : MOGTheory).yukawaEnhancementFactor r = 1 := by
  simp [MOGTheory.yukawaEnhancementFactor]

/-- At zero inverse range `μ`, MOG reduces to Newtonian gravity: the enhancement factor is `1`. -/
lemma MOGTheory.yukawaEnhancementFactor_mu_zero
    (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) (r : ℝ) :
    (⟨α, ⟨0⟩⟩ : MOGTheory).yukawaEnhancementFactor r = 1 := by
  simp [MOGTheory.yukawaEnhancementFactor]

/-- For positive coupling `α` and nonnegative `μ r`, the MOG enhancement factor lies in
`[1, 1 + α)`: a single Yukawa vector cannot absorb a mass discrepancy larger than `1 + α`. -/
lemma MOGTheory.yukawaEnhancementFactor_bounds (T : MOGTheory) (r : ℝ) (hα : 0 < T.α.val)
    (hμr : 0 ≤ T.μ.val * r) :
    1 ≤ T.yukawaEnhancementFactor r ∧ T.yukawaEnhancementFactor r < 1 + T.α.val := by
  have hpos : 0 < Real.exp (-(T.μ.val * r)) := Real.exp_pos _
  have hle : Real.exp (-(T.μ.val * r)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · simp only [MOGTheory.yukawaEnhancementFactor]
    nlinarith
  · simp only [MOGTheory.yukawaEnhancementFactor]
    nlinarith

/-- At zero coupling MOG potential is Newtonian. -/
lemma MOGTheory.potential_alpha_zero (G : GravitationalConstant) (μ : WithDim L𝓭⁻¹ ℝ)
    (M r : ℝ) :
    (⟨⟨0⟩, μ⟩ : MOGTheory).potential G M r = -((G.val * M) / r) := by
  simp [MOGTheory.potential, MOGTheory.yukawaEnhancementFactor]

/-- At zero inverse range MOG potential is Newtonian. -/
lemma MOGTheory.potential_mu_zero (G : GravitationalConstant)
    (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) (M r : ℝ) :
    (⟨α, ⟨0⟩⟩ : MOGTheory).potential G M r = -((G.val * M) / r) := by
  simp [MOGTheory.potential, MOGTheory.yukawaEnhancementFactor]

/-- At zero coupling `α`, the effective coupling equals Newton's constant. -/
lemma MOGTheory.effectiveGravitationalConstant_alpha_zero
    (G : GravitationalConstant) (μ : WithDim L𝓭⁻¹ ℝ) (r : ℝ) :
    (⟨⟨0⟩, μ⟩ : MOGTheory).effectiveGravitationalConstant G r = G.val := by
  simp [MOGTheory.effectiveGravitationalConstant, MOGTheory.yukawaEnhancementFactor]

/-- At zero inverse range `μ`, the effective coupling equals Newton's constant. -/
lemma MOGTheory.effectiveGravitationalConstant_mu_zero
    (G : GravitationalConstant) (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) (r : ℝ) :
    (⟨α, ⟨0⟩⟩ : MOGTheory).effectiveGravitationalConstant G r = G.val := by
  simp [MOGTheory.effectiveGravitationalConstant, MOGTheory.yukawaEnhancementFactor]

/-- For positive coupling `α` and nonnegative `μ r`, the running effective coupling lies in
`[G, G (1 + α))`. -/
lemma MOGTheory.effectiveGravitationalConstant_bounds (T : MOGTheory)
    (G : GravitationalConstant) (r : ℝ) (hα : 0 < T.α.val) (hμr : 0 ≤ T.μ.val * r) :
    G.val ≤ T.effectiveGravitationalConstant G r ∧
      T.effectiveGravitationalConstant G r < G.val * (1 + T.α.val) := by
  have hb := T.yukawaEnhancementFactor_bounds r hα hμr
  have hG := G.pos
  constructor
  · rw [MOGTheory.effectiveGravitationalConstant]
    nlinarith
  · rw [MOGTheory.effectiveGravitationalConstant]
    nlinarith

/-- At zero coupling `α`, the MOG acceleration is Newtonian. -/
lemma MOGTheory.acceleration_alpha_zero (G : GravitationalConstant) (μ : WithDim L𝓭⁻¹ ℝ)
    (M r : ℝ) :
    (⟨⟨0⟩, μ⟩ : MOGTheory).acceleration G M r = G.val * M / r ^ 2 := by
  simp [MOGTheory.acceleration]

/-- At zero inverse range `μ`, the MOG acceleration is Newtonian. -/
lemma MOGTheory.acceleration_mu_zero (G : GravitationalConstant)
    (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) (M r : ℝ) :
    (⟨α, ⟨0⟩⟩ : MOGTheory).acceleration G M r = G.val * M / r ^ 2 := by
  simp [MOGTheory.acceleration]

/-- For positive coupling `α` and nonnegative `μ r`, the radial acceleration factor
`1 + α - α (1 + μr) e^{-μr}` lies in `[1, 1 + α)`. -/
lemma MOGTheory.acceleration_factor_bounds (T : MOGTheory) (r : ℝ) (hα : 0 < T.α.val)
    (hμr : 0 ≤ T.μ.val * r) :
    1 ≤ 1 + T.α.val - T.α.val * (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)) ∧
      1 + T.α.val - T.α.val * (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)) < 1 + T.α.val := by
  have hexp_pos : 0 < Real.exp (-(T.μ.val * r)) := Real.exp_pos _
  have hle : 1 + T.μ.val * r ≤ Real.exp (T.μ.val * r) := by
    have h := Real.add_one_le_exp (T.μ.val * r)
    linarith
  have hmul : (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)) ≤ 1 := by
    calc (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r))
        ≤ Real.exp (T.μ.val * r) * Real.exp (-(T.μ.val * r)) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
      _ = Real.exp (T.μ.val * r + -(T.μ.val * r)) := by rw [Real.exp_add]
      _ = 1 := by simp
  have hprod_pos : 0 < (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)) :=
    mul_pos (by linarith) hexp_pos
  have hprod_lt : 0 < T.α.val * ((1 + T.μ.val * r) * Real.exp (-(T.μ.val * r))) :=
    mul_pos hα hprod_pos
  have hprod_le : T.α.val * ((1 + T.μ.val * r) * Real.exp (-(T.μ.val * r))) ≤ T.α.val := by
    simpa using mul_le_mul_of_nonneg_left hmul (le_of_lt hα)
  constructor
  · nlinarith
  · nlinarith

/-- For positive coupling `α`, nonnegative `μ r`, `M > 0` and `r ≠ 0`, the MOG acceleration lies
between the Newtonian acceleration and its `(1 + α)` rescaling. -/
lemma MOGTheory.acceleration_bounds (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hα : 0 < T.α.val) (hμr : 0 ≤ T.μ.val * r) (hM : 0 < M) (hr : r ≠ 0) :
    G.val * M / r ^ 2 ≤ T.acceleration G M r ∧
      T.acceleration G M r < (1 + T.α.val) * (G.val * M / r ^ 2) := by
  have hfac := T.acceleration_factor_bounds r hα hμr
  have hpref : 0 < G.val * M / r ^ 2 :=
    div_pos (mul_pos G.pos hM) (by positivity)
  constructor
  · rw [MOGTheory.acceleration]
    nlinarith
  · rw [MOGTheory.acceleration]
    nlinarith

/-- For positive inverse range `μ`, the MOG enhancement factor tends asymptotically to `1 + α` at
large radius. -/
lemma MOGTheory.yukawaEnhancementFactor_tendsto_atTop (T : MOGTheory) (hμ : 0 < T.μ.val) :
    Filter.Tendsto (fun r : ℝ => T.yukawaEnhancementFactor r)
      Filter.atTop (nhds (1 + T.α.val)) := by
  have hmul : Filter.Tendsto (fun r : ℝ => T.μ.val * r) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id
  have hneg : Filter.Tendsto (fun r : ℝ => -(T.μ.val * r)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  have hexp : Filter.Tendsto (fun r : ℝ => Real.exp (-(T.μ.val * r))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have h1 : Filter.Tendsto (fun r : ℝ => 1 + T.α.val * (1 - Real.exp (-(T.μ.val * r))))
      Filter.atTop (nhds (1 + T.α.val * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp))
  simpa [MOGTheory.yukawaEnhancementFactor] using h1

/-- For positive inverse range `μ`, the running effective coupling tends to `G (1 + α)` at large
radius. -/
lemma MOGTheory.effectiveGravitationalConstant_tendsto_atTop (T : MOGTheory)
    (G : GravitationalConstant) (hμ : 0 < T.μ.val) :
    Filter.Tendsto (fun r : ℝ => T.effectiveGravitationalConstant G r)
      Filter.atTop (nhds (G.val * (1 + T.α.val))) := by
  have hconst : Filter.Tendsto (fun _ : ℝ => G.val) Filter.atTop (nhds G.val) :=
    tendsto_const_nhds
  have h := hconst.mul (T.yukawaEnhancementFactor_tendsto_atTop hμ)
  simpa [MOGTheory.effectiveGravitationalConstant] using h

/-- For nonnegative inverse range `μ`, the MOG potential vanishes at large radius. -/
lemma MOGTheory.potential_tendsto_atTop (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (hμ : 0 ≤ T.μ.val) :
    Filter.Tendsto (fun r : ℝ => T.potential G M r) Filter.atTop (nhds 0) := by
  rcases lt_or_eq_of_le hμ with hpos | hzero
  · have hdiv : Filter.Tendsto (fun r : ℝ => (G.val * M) / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hmul : Filter.Tendsto
        (fun r : ℝ => ((G.val * M) / r) * T.yukawaEnhancementFactor r)
        Filter.atTop (nhds (0 * (1 + T.α.val))) :=
      hdiv.mul (T.yukawaEnhancementFactor_tendsto_atTop hpos)
    have hneg : Filter.Tendsto
        (fun r : ℝ => -(((G.val * M) / r) * T.yukawaEnhancementFactor r))
        Filter.atTop (nhds 0) := by
      simpa using hmul.neg
    simpa [MOGTheory.potential] using hneg
  · have hfun : (fun r : ℝ => T.potential G M r) = fun r : ℝ => -((G.val * M) / r) := by
      funext r
      simp [hzero.symm, MOGTheory.potential, MOGTheory.yukawaEnhancementFactor]
    rw [hfun]
    have hdiv : Filter.Tendsto (fun r : ℝ => (G.val * M) / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using hdiv.neg

/-- The derivative of the enhancement factor is `α μ e^{-μr}`. -/
lemma MOGTheory.hasDerivAt_yukawaEnhancementFactor (T : MOGTheory) (r : ℝ) :
    HasDerivAt (fun s : ℝ => T.yukawaEnhancementFactor s)
      (T.α.val * T.μ.val * Real.exp (-(T.μ.val * r))) r := by
  have hlin : HasDerivAt (fun s : ℝ => -(T.μ.val * s)) (-T.μ.val) r := by
    simpa only [Pi.neg_def, id_eq, mul_one] using ((hasDerivAt_id r).const_mul T.μ.val).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(T.μ.val * s)))
      (Real.exp (-(T.μ.val * r)) * (-T.μ.val)) r :=
    hlin.exp
  have hone : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(T.μ.val * s)))
      (0 - Real.exp (-(T.μ.val * r)) * (-T.μ.val)) r :=
    (hasDerivAt_const r 1).sub hexp
  have hmul := hone.const_mul T.α.val
  have hsum := (hasDerivAt_const r (1 : ℝ)).add hmul
  convert hsum using 1
  · funext s
    simp only [MOGTheory.yukawaEnhancementFactor, Pi.add_apply]
  · ring

/-- The derivative of the enhancement factor, as a `deriv` identity. -/
lemma MOGTheory.deriv_yukawaEnhancementFactor (T : MOGTheory) (r : ℝ) :
    deriv (fun s : ℝ => T.yukawaEnhancementFactor s) r =
      T.α.val * T.μ.val * Real.exp (-(T.μ.val * r)) :=
  (T.hasDerivAt_yukawaEnhancementFactor r).deriv

/-- The derivative of the MOG potential is the closed-form acceleration expression. -/
lemma MOGTheory.hasDerivAt_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => T.potential G M s)
      ((G.val * M / r ^ 2) *
        (1 + T.α.val - T.α.val * (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r)))) r := by
  have hquot : HasDerivAt (fun s : ℝ => (G.val * M) / s) (-(G.val * M / r ^ 2)) r := by
    have h := (hasDerivAt_const r (G.val * M)).div (hasDerivAt_id r) hr
    convert h using 1
    · funext s
      simp only [Pi.div_def, id_eq]
    · simp only [id_eq]
      field_simp [hr]
      ring
  have hfirst : HasDerivAt (fun s : ℝ => -((G.val * M) / s)) (G.val * M / r ^ 2) r := by
    simpa only [Pi.neg_def, neg_neg] using hquot.neg
  have hE := T.hasDerivAt_yukawaEnhancementFactor r
  have hprod : HasDerivAt
      (fun s : ℝ => (-((G.val * M) / s)) * T.yukawaEnhancementFactor s)
      ((G.val * M / r ^ 2) * T.yukawaEnhancementFactor r +
        (-((G.val * M) / r)) * (T.α.val * T.μ.val * Real.exp (-(T.μ.val * r)))) r :=
    hfirst.mul hE
  convert hprod using 1
  · funext s
    simp [MOGTheory.potential]
  · simp only [MOGTheory.yukawaEnhancementFactor]
    field_simp [hr]
    ring

/-- The derivative of the MOG potential, as a `deriv` identity. -/
lemma MOGTheory.deriv_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => T.potential G M s) r =
      (G.val * M / r ^ 2) *
        (1 + T.α.val - T.α.val * (1 + T.μ.val * r) * Real.exp (-(T.μ.val * r))) :=
  (T.hasDerivAt_potential G M r hr).deriv

/-- The inward radial acceleration is the derivative of the MOG potential. -/
lemma MOGTheory.acceleration_eq_deriv_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    T.acceleration G M r = deriv (fun s : ℝ => T.potential G M s) r := by
  rw [T.deriv_potential G M r hr]
  rfl

/-- The MOG acceleration is differentiable away from the origin. -/
lemma MOGTheory.differentiableAt_acceleration (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ => T.acceleration G M s) r := by
  have hid : DifferentiableAt ℝ (fun s : ℝ => s) r := differentiableAt_id
  have hlin : DifferentiableAt ℝ (fun s : ℝ => 1 + T.μ.val * s) r :=
    (differentiableAt_const 1).add ((differentiableAt_const T.μ.val).mul hid)
  have harg : DifferentiableAt ℝ (fun s : ℝ => -(T.μ.val * s)) r :=
    ((differentiableAt_const T.μ.val).mul hid).neg
  have hexp : DifferentiableAt ℝ (fun s : ℝ => Real.exp (-(T.μ.val * s))) r :=
    Real.differentiableAt_exp.comp r harg
  have hfactor : DifferentiableAt ℝ
      (fun s : ℝ => 1 + T.α.val - T.α.val * (1 + T.μ.val * s) * Real.exp (-(T.μ.val * s))) r :=
    (differentiableAt_const (1 + T.α.val)).sub
      (((differentiableAt_const T.α.val).mul hlin).mul hexp)
  have hquot : DifferentiableAt ℝ (fun s : ℝ => (G.val * M) / s ^ 2) r :=
    (differentiableAt_const (G.val * M)).div (differentiableAt_pow 2) (pow_ne_zero 2 hr)
  simp only [MOGTheory.acceleration]
  exact hquot.mul hfactor

/-!

## C. Dimensional correctness

The MOG acceleration law and its Yukawa enhancement factor, stated on quantities carrying their
physical dimensions, are invariant under every change of units.

-/

open UnitDependent LTMCTUnitChoices

/-- The MOG radial acceleration law `a = (G M / r²) y` on dimension-tagged acceleration `a`,
gravitational constant `G`, source mass `M`, distance `r` and dimensionless enhancement `y`. -/
noncomputable def MOGAccelerationLaw
    (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (M : WithDim M𝓭 ℝ) (r : WithDim L𝓭 ℝ)
    (y : WithDim (1 : Dimension LTMCTDimensionBase) ℝ)
    (a : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  a = (WithDim.cast ((WithDim.cast (G * M / (r * r)) :
      WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) * y) :
    WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ)

/-- The MOG acceleration law is dimensionally correct: it holds in one system of units if and
only if it holds in every system of units. -/
lemma MOGAccelerationLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect MOGAccelerationLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, MOGAccelerationLaw,
    WithDim.div_scaleUnit, WithDim.cast_scaleUnit, DMul.hMul_scaleUnit]
  intro u1 u2 G M r y a
  exact propext (scaleUnit_injective u2 u1 a _)

/-- The MOG Yukawa enhancement law `y = 1 + α (1 - e^{-μ r})` on a dimensionless enhancement
`y`, coupling `α`, and dimension-tagged inverse range `μ` and distance `r`. -/
noncomputable def MOGEnhancementLaw
    (α : WithDim (1 : Dimension LTMCTDimensionBase) ℝ)
    (μ : WithDim L𝓭⁻¹ ℝ) (r : WithDim L𝓭 ℝ)
    (y : WithDim (1 : Dimension LTMCTDimensionBase) ℝ) : Prop :=
  y.val = 1 + α.val * (1 - Real.exp (-((WithDim.cast (μ * r) :
    WithDim (1 : Dimension LTMCTDimensionBase) ℝ).val)))

/-- The MOG Yukawa enhancement law is dimensionally correct: it holds in one system of units if
and only if it holds in every system of units. -/
lemma MOGEnhancementLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect MOGEnhancementLaw := by
  simp [funext_iff, MOGEnhancementLaw]

end MOG

end GeneralRelativity.Modified
