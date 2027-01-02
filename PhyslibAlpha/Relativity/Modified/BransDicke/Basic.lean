/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Physlib.Units.WithDim.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Conformal.NullVector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic

/-!

# Brans–Dicke scalar–tensor theory

Parameterized post-Newtonian (PPN) parameter `γ`, effective gravitational coupling,
Jordan-to-Einstein conformal frame transformation, solar-system bounds, and the general-relativity
limit `ω → ∞`.

## i. Overview

In Brans–Dicke gravity, a massless scalar field `φ` couples non-minimally to the Ricci scalar with
dimensionless Dicke coupling parameter `ω`. In the weak-field parameterized post-Newtonian (PPN)
expansion, space curvature produced by unit rest mass scales with `γ = (1 + ω) / (2 + ω)`, while
the effective gravitational constant scales by `effectiveCouplingRatio = (4 + 2ω) / (3 + 2ω)`.
Passing from the Jordan frame to the Einstein frame rescales the spacetime metric conformally to
`g̃_{μν} = φ g_{μν}`, preserving the light cone.

This module defines `BransDickeTheory` parameterized by `ω`, its PPN parameter `gamma`, its
`ω = 0` metric `f(R)` specialization `fR`, its effective gravitational coupling ratio
`effectiveCouplingRatio` together with the dimensionally correct
`EffectiveGravitationalConstantLaw`, and the Jordan-to-Einstein frame metric `einsteinFrameMetric`
via `Metrics.Conformal.conformal`.

## ii. Key results

- `BransDickeTheory`, `BransDickeTheory.fR` : Brans–Dicke scalar–tensor theory parameterized by
  `ω`, and its `ω = 0` metric `f(R)` specialization.
- `BransDickeTheory.gamma`, `BransDickeTheory.gamma_eq_one_sub`, `BransDickeTheory.gamma_bounds`,
  `BransDickeTheory.one_sub_gamma_lt_of_gt`, `BransDickeTheory.one_sub_gamma_lt_cassini`,
  `BransDickeTheory.tendsto_gamma_atTop`, `BransDickeTheory.fR_gamma` : PPN parameter `γ`,
  weak-field bounds, general and Cassini solar-system bounds, the GR limit `ω → ∞`, and the
  `f(R)` value `γ = 1/2`.
- `BransDickeTheory.effectiveCouplingRatio`, `BransDickeTheory.effectiveCouplingRatio_eq_one_add`,
  `BransDickeTheory.effectiveCouplingRatio_bounds`,
  `BransDickeTheory.effectiveGravitationalConstant`,
  `BransDickeTheory.EffectiveGravitationalConstantLaw`,
  `BransDickeTheory.effectiveGravitationalConstantLaw_isDimensionallyCorrect` : effective
  gravitational coupling ratio, scaled gravitational constant, and dimensional correctness.
- `BransDickeTheory.einsteinFrameMetric`, `BransDickeTheory.einsteinFrameMetric_gComp`,
  `BransDickeTheory.einsteinFrameMetric_ginvComp`, `BransDickeTheory.einsteinFrameMetric_isNull` :
  Jordan-to-Einstein conformal frame rescaling `g̃ = φ g` and invariance of null vectors.

## iii. Table of contents

- A. The Brans–Dicke theory and PPN parameter
- B. The effective gravitational coupling and dimensional correctness
- C. The Jordan-to-Einstein conformal frame transformation

## iv. References

* Carl Brans and Robert H. Dicke, *Mach's Principle and a Relativistic Theory of Gravitation*,
  *Physical Review* 124, pp. 925-935 (1961), Sec. II-III
  (https://doi.org/10.1103/PhysRev.124.925). [ref: BransDicke1961]
* Bruno Bertotti, Luciano Iess, and Paolo Tortora, *A Test of General Relativity Using Radio Links
  with the Cassini Spacecraft*, *Nature* 425, pp. 374-376 (2003), pp. 374-375
  (https://doi.org/10.1038/nature01997). [ref: BertottiIessTortora2003]
* Clifford M. Will, *The Confrontation between General Relativity and Experiment*, *Living Reviews
  in Relativity* 17, 4 (2014), Sec. 3.3 (https://arxiv.org/pdf/1403.7377#page=37) and Sec. 5.1
  (https://arxiv.org/pdf/1403.7377#page=51). [ref: Will2014]
* Clifford M. Will, *Theory and Experiment in Gravitational Physics* (2018), Ch. 5, Sec. 5.3.
  [ref: will_2018_tegp]
-/

@[expose] public section

namespace GeneralRelativity.Modified

open CoordinateMetric Metrics.Conformal Dimension UnitDependent LTMCTUnitChoices

/-!

## A. The Brans–Dicke theory and PPN parameter

The dimensionless Dicke coupling parameter `ω` determines the space-curvature PPN parameter
`γ = (1 + ω) / (2 + ω)`, which approaches the General Relativity value `1` as `ω → ∞`.

-/

/-- Brans–Dicke scalar–tensor gravity parameterized by its dimensionless Dicke coupling `ω`. -/
@[ext]
structure BransDickeTheory where
  /-- Dimensionless Brans–Dicke scalar coupling parameter `ω`. -/
  ω : ℝ

namespace BransDickeTheory

/-- Metric `f(R)` gravity as a `BransDickeTheory` with `ω = 0`. -/
def fR : BransDickeTheory := ⟨0⟩

/-- The Brans–Dicke PPN parameter `T.gamma = (1 + T.ω) / (2 + T.ω)`. -/
noncomputable def gamma (T : BransDickeTheory) : ℝ := (1 + T.ω) / (2 + T.ω)

/-- The deviation of `T.gamma` from the general-relativity value `1` is `1 / (2 + T.ω)`. -/
lemma gamma_eq_one_sub (T : BransDickeTheory) (h : 2 + T.ω ≠ 0) :
    T.gamma = 1 - 1 / (2 + T.ω) := by
  simp only [gamma]
  field_simp
  ring

/-- For every positive Dicke coupling `T.ω`, `T.gamma` lies strictly between `1 / 2` and `1`. -/
lemma gamma_bounds (T : BransDickeTheory) (hω : 0 < T.ω) : 1 / 2 < T.gamma ∧ T.gamma < 1 := by
  have h2 : (2 : ℝ) < 2 + T.ω := by linarith
  have hinv_lt : 1 / (2 + T.ω) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) h2
  have hinv_pos : (0 : ℝ) < 1 / (2 + T.ω) := by positivity
  rw [T.gamma_eq_one_sub (by linarith)]
  constructor <;> linarith

/-- Any Dicke coupling `T.ω` exceeding `1 / ε - 2` forces `1 - T.gamma < ε`. -/
lemma one_sub_gamma_lt_of_gt (T : BransDickeTheory) {ε : ℝ} (hε : 0 < ε)
    (h : 1 / ε - 2 < T.ω) : 1 - T.gamma < ε := by
  have hden : 1 / ε < 2 + T.ω := by linarith
  have hpos : 0 < 1 / ε := by positivity
  rw [T.gamma_eq_one_sub (by linarith)]
  have hinv : 1 / (2 + T.ω) < 1 / (1 / ε) := one_div_lt_one_div_of_lt hpos hden
  rw [one_div_one_div] at hinv
  linarith

/-- For a Dicke coupling `T.ω` above the Cassini lower bound `40000`, `1 - T.gamma` is smaller
than `1 / 40000`. -/
lemma one_sub_gamma_lt_cassini (T : BransDickeTheory) (h : 40000 < T.ω) :
    1 - T.gamma < 1 / 40000 :=
  T.one_sub_gamma_lt_of_gt (by norm_num) (by linarith)

/-- In the general-relativity limit `ω → ∞`, the PPN parameter `gamma` approaches `1`. -/
lemma tendsto_gamma_atTop :
    Filter.Tendsto (fun ω : ℝ => (⟨ω⟩ : BransDickeTheory).gamma) Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun ω : ℝ => 2 + ω) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 2 Filter.tendsto_id
  have hinv : Filter.Tendsto (fun ω : ℝ => 1 / (2 + ω)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Filter.Tendsto (fun ω : ℝ => 1 - 1 / (2 + ω)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ω hω
  exact (gamma_eq_one_sub ⟨ω⟩ (by linarith)).symm

/-- The metric `f(R)` specialization `BransDickeTheory.fR` (`ω = 0`) has `gamma = 1 / 2`. -/
@[simp]
lemma fR_gamma : fR.gamma = 1 / 2 := by
  norm_num [fR, gamma]

/-!

## B. The effective gravitational coupling and dimensional correctness

Virtual scalar exchange enhances Newton's gravitational constant between non-relativistic masses
by the dimensionless factor `effectiveCouplingRatio = (4 + 2ω) / (3 + 2ω)`.

-/

/-- The dimensionless Brans–Dicke effective gravitational coupling ratio
`(4 + 2 * T.ω) / (3 + 2 * T.ω)`. -/
noncomputable def effectiveCouplingRatio (T : BransDickeTheory) : ℝ :=
  (4 + 2 * T.ω) / (3 + 2 * T.ω)

/-- The scalar-exchange excess of `T.effectiveCouplingRatio` over `1` equals `1 / (3 + 2 * T.ω)`. -/
lemma effectiveCouplingRatio_eq_one_add (T : BransDickeTheory) (h : 3 + 2 * T.ω ≠ 0) :
    T.effectiveCouplingRatio = 1 + 1 / (3 + 2 * T.ω) := by
  simp only [effectiveCouplingRatio]
  field_simp
  ring

/-- For nonnegative Dicke coupling `T.ω`, `T.effectiveCouplingRatio` lies in `[1, 4 / 3]`. -/
lemma effectiveCouplingRatio_bounds (T : BransDickeTheory) (hω : 0 ≤ T.ω) :
    1 ≤ T.effectiveCouplingRatio ∧ T.effectiveCouplingRatio ≤ 4 / 3 := by
  have hden : (0 : ℝ) < 3 + 2 * T.ω := by linarith
  have hinv_le : 1 / (3 + 2 * T.ω) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv_pos : (0 : ℝ) < 1 / (3 + 2 * T.ω) := by positivity
  rw [T.effectiveCouplingRatio_eq_one_add (by linarith)]
  constructor <;> linarith

/-- The effective gravitational constant `T.effectiveCouplingRatio * G.val` between
non-relativistic masses for Newton's gravitational constant `G`. -/
noncomputable def effectiveGravitationalConstant (T : BransDickeTheory)
    (G : GravitationalConstant) : ℝ :=
  T.effectiveCouplingRatio * G.val

/-- The dimension-tagged relation `Geff.val = T.effectiveGravitationalConstant G` between the
effective gravitational constant `Geff` and Newton's gravitational constant `G`. -/
noncomputable def EffectiveGravitationalConstantLaw (T : BransDickeTheory)
    (G : GravitationalConstant)
    (Geff : WithDim (dim GravitationalConstant) ℝ) : Prop :=
  Geff.val = T.effectiveGravitationalConstant G

/-- The effective gravitational constant relation is invariant under every change of units. -/
lemma effectiveGravitationalConstantLaw_isDimensionallyCorrect (T : BransDickeTheory) :
    IsDimensionallyCorrect (EffectiveGravitationalConstantLaw T) := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun_left, funext_iff,
    EffectiveGravitationalConstantLaw, effectiveGravitationalConstant,
    GravitationalConstant.scaleUnit_val, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul,
    show dim GravitationalConstant = L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹ from rfl]
  intro u1 u2 G Geff
  have hs : (↑((u2.dimScale u1) (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹)) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  apply propext
  constructor <;> intro h
  · field_simp [hs] at h ⊢
    linarith
  · field_simp [hs] at h ⊢
    linarith

/-!

## C. The Jordan-to-Einstein conformal frame transformation

Rescaling a Jordan-frame coordinate metric `C` by the Brans–Dicke scalar field `φ` produces the
Einstein-frame metric `g̃ = φ g` via `Metrics.Conformal.conformal`, preserving null vectors.

-/

/-- The Einstein-frame metric `g̃ = φ g` obtained by conformally rescaling a Jordan-frame
coordinate metric `C` by the Brans–Dicke scalar field `φ`. -/
noncomputable def einsteinFrameMetric {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) : CoordinateMetric d :=
  Metrics.Conformal.conformal C φ

/-- The covariant components of `einsteinFrameMetric C φ` are `φ x * C.gComp x μ ν`. -/
lemma einsteinFrameMetric_gComp {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (einsteinFrameMetric C φ).gComp x μ ν = φ x * C.gComp x μ ν :=
  Metrics.Conformal.conformal_gComp C φ x μ ν

/-- The contravariant inverse components of `einsteinFrameMetric C φ` are
`(φ x)⁻¹ * C.ginvComp x μ ν`. -/
lemma einsteinFrameMetric_ginvComp {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (einsteinFrameMetric C φ).ginvComp x μ ν = (φ x)⁻¹ * C.ginvComp x μ ν :=
  Metrics.Conformal.conformal_ginvComp C φ x μ ν

/-- A vector is null in the Einstein-frame metric `einsteinFrameMetric C φ` if and only if it is
null in the Jordan-frame metric `C`, wherever `φ x ≠ 0`. -/
lemma einsteinFrameMetric_isNull {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hφ : φ x ≠ 0) (v : Fin 1 ⊕ Fin d → ℝ) :
    IsNullVector (einsteinFrameMetric C φ) x v ↔ IsNullVector C x v :=
  Metrics.Conformal.isNullVector_conformal_iff C φ x hφ v

end BransDickeTheory

end GeneralRelativity.Modified
