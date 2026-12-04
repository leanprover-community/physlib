/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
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

Parameterized post-Newtonian (PPN) parameter `γ`, effective gravitational coupling, solar-system
Shapiro delay bounds, and the general-relativity limit `ω → ∞`.

## i. Overview

In Brans–Dicke gravity, a massless scalar field `φ` couples non-minimally to the Ricci scalar
with dimensionless Dicke parameter `ω`. In the weak-field parameterized post-Newtonian (PPN)
expansion, space curvature produced by unit rest mass scales with `γ(ω) = (1 + ω) / (2 + ω)`,
while the effective gravitational constant scales as `coupling(ω) = (4 + 2ω) / (3 + 2ω)`. Precision
Doppler tracking of the Cassini spacecraft near solar conjunction measured the Shapiro gravitational
time delay to constrain `|γ - 1| ≲ 2.3 × 10⁻⁵`, forcing `ω > 40000` in Solar-System tests.

This module formalises `gamma` and `coupling`, proves `1/2 < γ < 1` for `ω > 0`, establishes the
Cassini Shapiro time-delay bound `ω > 40000 ⇒ 1 - γ < 1/40000`, proves the `ω → ∞` limit `γ → 1`,
exhibits `ω = 0` (`γ = 1/2`) as the metric `f(R)` value, and proves `1 ≤ coupling ω ≤ 4/3` for
`ω ≥ 0`.

## ii. Key results

- `BransDickeTheory` : Brans–Dicke scalar–tensor theory parameterized by `ω`.
- `gamma` : Brans–Dicke PPN parameter `(1 + ω) / (2 + ω)`.
- `gamma_bounds`, `cassini_deviation`, `gamma_tendsto_atTop` : bounds, Cassini constraint, and
  GR limit as `ω → ∞`.
- `fR_gamma` : `γ(0) = 1/2`, matching unscreened metric `f(R)` gravity.
- `coupling`, `coupling_eq_one_add`, `coupling_bounds` : effective coupling
  `1 + 1/(3 + 2ω)` and its weak-field bounds.

## iii. Table of contents

- A. The PPN parameter and the general-relativity limit
- B. The effective gravitational coupling

## iv. References

* Carl Brans and Robert H. Dicke, *Mach's Principle and a Relativistic Theory of Gravitation*,
  *Physical Review* 124, pp. 925-935 (1961), Sec. II-III. [ref: BransDicke1961]
* Bruno Bertotti, Luciano Iess, and Paolo Tortora, *A Test of General Relativity Using Radio Links
  with the Cassini Spacecraft*, *Nature* 425, pp. 374-376 (2003), the Shapiro delay on
  pp. 374-375. [ref: BertottiIessTortora2003]
* Clifford M. Will, *The Confrontation between General Relativity and Experiment*, *Living Reviews
  in Relativity* 17, 4 (2014), Sec. 3.3 & Sec. 5.1 (https://arxiv.org/pdf/1403.7377#page=37).
  [ref: Will2014]
* Clifford M. Will, *Theory and Experiment in Gravitational Physics* (2018), Ch. 5.
  [ref: will_2018_tegp]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace BransDicke

/-!

## A. The PPN parameter and the general-relativity limit

In weak-field solar-system experiments, the scalar coupling `ω` determines the space-curvature
PPN parameter `γ = (1 + ω) / (2 + ω)`, which recovers General Relativity (`γ → 1`) as `ω → ∞`.

-/

/-- Brans–Dicke scalar–tensor gravity parameterized by its dimensionless Dicke coupling `ω`. -/
structure BransDickeTheory where
  /-- Dimensionless Brans–Dicke scalar coupling parameter `ω`. -/
  ω : ℝ

/-- The Brans–Dicke PPN parameter `γ = (1 + ω) / (2 + ω)`. -/
noncomputable def gamma (ω : ℝ) : ℝ := (1 + ω) / (2 + ω)

/-- The Brans–Dicke PPN parameter `γ` of a `BransDickeTheory`. -/
noncomputable def BransDickeTheory.gamma (T : BransDickeTheory) : ℝ := BransDicke.gamma T.ω

/-- `γ = 1 - 1 / (2 + ω)`: the deviation from general relativity is reciprocal in `2 + ω`. -/
lemma gamma_eq_one_sub (ω : ℝ) (h : 2 + ω ≠ 0) : gamma ω = 1 - 1 / (2 + ω) := by
  simp only [gamma]
  field_simp
  ring

/-- For every `ω > 0`, Brans–Dicke satisfies `1/2 < γ < 1`. -/
lemma gamma_bounds (ω : ℝ) (hω : 0 < ω) : 1 / 2 < gamma ω ∧ gamma ω < 1 := by
  have h2 : (2 : ℝ) < 2 + ω := by linarith
  have hinv_lt : 1 / (2 + ω) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) h2
  have hinv_pos : (0 : ℝ) < 1 / (2 + ω) := by positivity
  rw [gamma_eq_one_sub ω (by linarith)]
  constructor <;> linarith

/-- Cassini spacecraft bound: `ω > 40000` forces `1 - γ < 1 / 40000`. -/
lemma cassini_deviation (ω : ℝ) (h : 40000 < ω) : 1 - gamma ω < 1 / 40000 := by
  rw [gamma_eq_one_sub ω (by linarith)]
  have h2 : (40000 : ℝ) < 2 + ω := by linarith
  have hinv : 1 / (2 + ω) < 1 / 40000 :=
    one_div_lt_one_div_of_lt (by norm_num) h2
  linarith

/-- The general-relativity limit: as `ω → ∞`, `gamma ω → 1`. -/
lemma gamma_tendsto_atTop :
    Filter.Tendsto (fun ω : ℝ => gamma ω) Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun ω : ℝ => 2 + ω) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨b - 2, fun ω hω => by linarith⟩
  have hinv : Filter.Tendsto (fun ω : ℝ => 1 / (2 + ω)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Filter.Tendsto (fun ω : ℝ => 1 - 1 / (2 + ω)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ω hω
  exact (gamma_eq_one_sub ω (by linarith)).symm

/-- Metric `f(R)` gravity corresponds to Brans–Dicke with `ω = 0`, giving `γ = 1/2`. -/
lemma fR_gamma : gamma 0 = 1 / 2 := by
  norm_num [gamma]

/-- Metric `f(R)` gravity as a `BransDickeTheory` with `ω = 0`. -/
def BransDickeTheory.fR : BransDickeTheory := ⟨0⟩

/-- The `f(R)` specialization has `γ = 1/2`. -/
@[simp] lemma BransDickeTheory.fR_gamma : BransDickeTheory.fR.gamma = 1 / 2 :=
  GeneralRelativity.Modified.BransDicke.fR_gamma

/-- `γ = 1 - 1 / (2 + ω)` for a `BransDickeTheory`. -/
lemma BransDickeTheory.gamma_eq_one_sub (T : BransDickeTheory) (h : 2 + T.ω ≠ 0) :
    T.gamma = 1 - 1 / (2 + T.ω) :=
  GeneralRelativity.Modified.BransDicke.gamma_eq_one_sub T.ω h

/-- For every `ω > 0`, a `BransDickeTheory` satisfies `1/2 < γ < 1`. -/
lemma BransDickeTheory.gamma_bounds (T : BransDickeTheory) (hω : 0 < T.ω) :
    1 / 2 < T.gamma ∧ T.gamma < 1 :=
  GeneralRelativity.Modified.BransDicke.gamma_bounds T.ω hω

/-- Cassini bound for a `BransDickeTheory`: `ω > 40000` forces `1 - γ < 1 / 40000`. -/
lemma BransDickeTheory.cassini_deviation (T : BransDickeTheory) (h : 40000 < T.ω) :
    1 - T.gamma < 1 / 40000 :=
  GeneralRelativity.Modified.BransDicke.cassini_deviation T.ω h

/-!

## B. The effective gravitational coupling

Virtual scalar exchange enhances Newton's gravitational constant between non-relativistic masses
by the weak-field factor `effectiveCouplingRatio ω = (4 + 2ω) / (3 + 2ω)`.

-/

/-- The Brans–Dicke effective gravitational coupling ratio `(4 + 2ω) / (3 + 2ω)`. -/
noncomputable def effectiveCouplingRatio (ω : ℝ) : ℝ := (4 + 2 * ω) / (3 + 2 * ω)

/-- `(4 + 2ω) / (3 + 2ω) = 1 + 1 / (3 + 2ω)`. -/
lemma effectiveCouplingRatio_eq_one_add (ω : ℝ) (h : 3 + 2 * ω ≠ 0) :
    effectiveCouplingRatio ω = 1 + 1 / (3 + 2 * ω) := by
  simp only [effectiveCouplingRatio]
  field_simp
  ring

/-- For `ω ≥ 0`, the effective coupling lies in `[1, 4/3]`. -/
lemma effectiveCouplingRatio_bounds (ω : ℝ) (hω : 0 ≤ ω) :
    1 ≤ effectiveCouplingRatio ω ∧ effectiveCouplingRatio ω ≤ 4 / 3 := by
  have hden : (0 : ℝ) < 3 + 2 * ω := by linarith
  have hinv_le : 1 / (3 + 2 * ω) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv_pos : (0 : ℝ) < 1 / (3 + 2 * ω) := by positivity
  rw [effectiveCouplingRatio_eq_one_add ω (by linarith)]
  constructor <;> linarith

/-- The effective gravitational coupling ratio of a `BransDickeTheory`. -/
noncomputable def BransDickeTheory.effectiveCouplingRatio (T : BransDickeTheory) : ℝ :=
  BransDicke.effectiveCouplingRatio T.ω

/-- `(4 + 2ω) / (3 + 2ω) = 1 + 1 / (3 + 2ω)` for a `BransDickeTheory`. -/
lemma BransDickeTheory.effectiveCouplingRatio_eq_one_add (T : BransDickeTheory)
    (h : 3 + 2 * T.ω ≠ 0) :
    T.effectiveCouplingRatio = 1 + 1 / (3 + 2 * T.ω) :=
  GeneralRelativity.Modified.BransDicke.effectiveCouplingRatio_eq_one_add T.ω h

/-- For `ω ≥ 0`, the effective coupling of a `BransDickeTheory` lies in `[1, 4/3]`. -/
lemma BransDickeTheory.effectiveCouplingRatio_bounds (T : BransDickeTheory) (hω : 0 ≤ T.ω) :
    1 ≤ T.effectiveCouplingRatio ∧ T.effectiveCouplingRatio ≤ 4 / 3 :=
  GeneralRelativity.Modified.BransDicke.effectiveCouplingRatio_bounds T.ω hω

end BransDicke

end GeneralRelativity.Modified
