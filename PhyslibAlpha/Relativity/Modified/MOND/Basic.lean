/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Physlib.Units.WithDim.Basic
public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.NewtonianGravity
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Modified Newtonian Dynamics (MOND)

The MOND relation, flat rotation curves, and the bridge to classical Newtonian gravity.

## i. Overview

Milgrom's MOND relates the true acceleration `a` to the Newtonian gravitational acceleration
`g_N = G M / r²` by `μ(a / a₀) a = g_N`. Here `a₀` is a universal acceleration scale and `μ` is
an interpolating function. The function obeys `μ(x) → 1` for `x ≫ 1` and `μ(x) ~ x` for
`x ≪ 1`.

This module defines `MONDTheory` (with a `CarriesDimension` instance), the Newtonian limit
(`μ = 1`), and the deep-MOND regime. In the deep-MOND regime `a = √(a₀ g_N)` and rotation curves
are flat with constant `v⁴ = G M a₀`. The module also records circular-speed relations, the
bridge to Physlib's classical Newtonian acceleration, and dimensional correctness of the core
MOND and Newtonian laws.

## ii. Key results

- `MONDTheory`, `newtonianAcceleration`, `MONDTheory.deepMONDAcceleration`,
  `MONDTheory.Relation` : MOND theory parameterized by `a₀`, Newtonian point-mass acceleration,
  deep-MOND acceleration, and the MOND interpolating relation.
- `MONDTheory.newtonian_limit`, `MONDTheory.flat_rotation` : Newtonian recovery and flat rotation
  curves `v⁴ = G M a₀`.
- `MONDTheory.le_of_relation_of_le_one`, `MONDTheory.deepMONDAcceleration_le`,
  `MONDTheory.deepMONDAcceleration_relation` : bounds on the interpolated acceleration and
  verification of the deep-MOND law.
- `circularSpeedSq`, `MONDTheory.circularSpeedSq_mul_mu`, `newtonian_circularSpeedSq`,
  `newtonian_circularSpeedSq_ne`, `newtonian_circularSpeedSq_strictAnti`,
  `MONDTheory.circularSpeedSq_of_mu_eq_one`,
  `MONDTheory.circularSpeedSq_deepMONDAcceleration_sq_eq` : circular-speed relations for arbitrary
  interpolating functions, Keplerian decline, and radius independence in the deep-MOND regime.
- `norm_pairGravityAcceleration_eq_newtonianAcceleration` : agreement with Physlib's classical
  `pairGravityAcceleration`.
- `MONDRelation`, `NewtonianAccelerationLaw`, `CircularSpeedSqLaw`, `BaryonicTullyFisherLaw` :
  dimension-tagged MOND and Newtonian laws with `IsDimensionallyCorrect` proofs.

## iii. Table of contents

- A. The MOND relation and flat rotation curves
- B. Rotation curves
- C. Bridge to Physlib Newtonian gravity
- D. Dimensional correctness

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxies*, *The
  Astrophysical Journal* 270, pp. 371-383 (1983), Sec. II
  (https://doi.org/10.1086/161131). [ref: Milgrom1983b]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* 15, 10 (2012),
  Sec. 5 (https://arxiv.org/pdf/1112.3960#page=32). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open Dimension
open GeneralRelativity.Modified.Common
open scoped NNReal

/-!

## A. The MOND relation and flat rotation curves

At accelerations below `a₀`, the deep-MOND acceleration replaces Keplerian orbital decay with
asymptotically flat circular speeds satisfying `v⁴ = G M a₀`.

-/

/-- Milgrom's Modified Newtonian Dynamics (MOND) theory parameterized by the universal
acceleration scale `a0`. -/
structure MONDTheory where
  /-- Critical transition acceleration scale `a0`, of dimension `L T⁻²`. -/
  a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ

instance : HasDim MONDTheory where
  d := L𝓭 * T𝓭⁻¹ * T𝓭⁻¹

instance : MulAction ℝ≥0ˣ MONDTheory where
  smul c T := ⟨c • T.a0⟩
  one_smul T := by
    cases T with
    | mk a0 => exact congrArg MONDTheory.mk (one_smul ℝ≥0ˣ a0)
  mul_smul c₁ c₂ T := by
    cases T with
    | mk a0 => exact congrArg MONDTheory.mk (mul_smul c₁ c₂ a0)

@[simp]
lemma MONDTheory.scaleUnit_a0 (u1 u2 : LTMCTUnitChoices) (T : MONDTheory) :
    (UnitDependent.scaleUnit u1 u2 T).a0 = UnitDependent.scaleUnit u1 u2 T.a0 := rfl

/-- Newtonian gravitational acceleration `G.val * M / r ^ 2` of a point mass `M` at radius `r`. -/
noncomputable def newtonianAcceleration (G : GravitationalConstant) (M r : ℝ) : ℝ :=
  G.val * M / r ^ 2

lemma newtonianAcceleration_eq (G : GravitationalConstant) (M r : ℝ) :
    newtonianAcceleration G M r = G.val * M / r ^ 2 := rfl

/-- For a nonnegative mass `M`, the Newtonian acceleration `newtonianAcceleration G M r` is
nonnegative. -/
lemma newtonianAcceleration_nonneg (G : GravitationalConstant) {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    0 ≤ newtonianAcceleration G M r := by
  rw [newtonianAcceleration_eq]
  exact div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)

/-- Deep-MOND acceleration `√(T.a0.val * gN)` solving `μ(a / T.a0.val) * a = gN` when
`μ(x) = x`. -/
noncomputable def MONDTheory.deepMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  Real.sqrt (T.a0.val * gN)

lemma MONDTheory.deepMONDAcceleration_eq (T : MONDTheory) (gN : ℝ) :
    T.deepMONDAcceleration gN = Real.sqrt (T.a0.val * gN) := rfl

/-- The MOND interpolating relation `μ (a / T.a0.val) * a = gN` for a `MONDTheory`. -/
def MONDTheory.Relation (T : MONDTheory) (μ : ℝ → ℝ) (a gN : ℝ) : Prop :=
  μ (a / T.a0.val) * a = gN

lemma MONDTheory.relation_iff (T : MONDTheory) (μ : ℝ → ℝ) (a gN : ℝ) :
    T.Relation μ a gN ↔ μ (a / T.a0.val) * a = gN := Iff.rfl

/-- Where the interpolating function saturates at `1`, `MONDTheory.Relation` reproduces the
Newtonian acceleration `a = gN`. -/
lemma MONDTheory.newtonian_limit (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (hμ : μ (a / T.a0.val) = 1) (h : T.Relation μ a gN) : a = gN := by
  rw [MONDTheory.relation_iff, hμ, one_mul] at h
  exact h

/-- The square of `T.deepMONDAcceleration gN` equals `T.a0.val * gN`. -/
lemma MONDTheory.deepMONDAcceleration_sq (T : MONDTheory) {gN : ℝ} (h : 0 ≤ T.a0.val * gN) :
    T.deepMONDAcceleration gN ^ 2 = T.a0.val * gN := by
  rw [MONDTheory.deepMONDAcceleration_eq, Real.sq_sqrt h]

/-- In the deep-MOND regime, `(T.deepMONDAcceleration (newtonianAcceleration G M r) * r) ^ 2`
equals `G.val * M * T.a0.val`, independent of radius `r`. -/
lemma MONDTheory.flat_rotation (T : MONDTheory) (G : GravitationalConstant) (M r : ℝ)
    (hr : r ≠ 0) (h : 0 ≤ T.a0.val * newtonianAcceleration G M r) :
    (T.deepMONDAcceleration (newtonianAcceleration G M r) * r) ^ 2 = G.val * M * T.a0.val := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [mul_pow, T.deepMONDAcceleration_sq h, newtonianAcceleration_eq, mul_assoc,
    div_mul_cancel₀ _ hr2]
  ring

/-- If the interpolating function does not exceed `1`, a nonnegative acceleration `a` satisfying
`T.Relation μ a gN` is at least the Newtonian acceleration `gN`. -/
lemma MONDTheory.le_of_relation_of_le_one (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (ha : 0 ≤ a) (hμ : μ (a / T.a0.val) ≤ 1) (h : T.Relation μ a gN) : gN ≤ a := by
  rw [MONDTheory.relation_iff] at h
  calc
    gN = μ (a / T.a0.val) * a := h.symm
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right hμ ha
    _ = a := one_mul a

/-- If the interpolating function does not exceed the identity and the acceleration `a` is
nonnegative, then `T.deepMONDAcceleration gN ≤ a`. -/
lemma MONDTheory.deepMONDAcceleration_le (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (ha : 0 ≤ a) (ha0 : 0 < T.a0.val) (hμ : μ (a / T.a0.val) ≤ a / T.a0.val)
    (h : T.Relation μ a gN) :
    T.deepMONDAcceleration gN ≤ a := by
  rw [MONDTheory.relation_iff] at h
  have hstep : gN ≤ (a / T.a0.val) * a := by
    rw [← h]
    exact mul_le_mul_of_nonneg_right hμ ha
  have hsq : T.a0.val * gN ≤ a ^ 2 := by
    calc
      T.a0.val * gN ≤ T.a0.val * ((a / T.a0.val) * a) := mul_le_mul_of_nonneg_left hstep ha0.le
      _ = a ^ 2 := by
        field_simp [ha0.ne']
  rw [MONDTheory.deepMONDAcceleration_eq, Real.sqrt_le_left ha]
  exact hsq

/-- For positive acceleration scale `T.a0.val` and nonnegative Newtonian acceleration `gN`,
`T.deepMONDAcceleration gN` satisfies `T.Relation` with the identity interpolating function. -/
lemma MONDTheory.deepMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation (fun x => x) (T.deepMONDAcceleration gN) gN := by
  have hprod : 0 ≤ T.a0.val * gN := mul_nonneg ha0.le hgN
  rw [MONDTheory.relation_iff, MONDTheory.deepMONDAcceleration_eq, div_mul_eq_mul_div,
    Real.mul_self_sqrt hprod]
  field_simp [ha0.ne']

/-!

## B. Rotation curves

Circular speeds follow from the centripetal acceleration via `circularSpeedSq a r = a * r`.
Substituting the MOND relation yields a rotation-curve relation for any interpolating function,
which reduces to Keplerian decline in the Newtonian limit and radius independence in the deep-MOND
regime.

-/

/-- Squared circular orbital speed `a * r` at radius `r` for centripetal acceleration `a`. -/
def circularSpeedSq (a r : ℝ) : ℝ := a * r

lemma circularSpeedSq_eq (a r : ℝ) : circularSpeedSq a r = a * r := rfl

/-- If centripetal acceleration `a` satisfies `T.Relation μ a (newtonianAcceleration G M r)` at a
nonzero radius `r`, then `circularSpeedSq a r * μ (a / T.a0.val) = G.val * M / r`. -/
lemma MONDTheory.circularSpeedSq_mul_mu (T : MONDTheory) (G : GravitationalConstant)
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r * μ (a / T.a0.val) = G.val * M / r := by
  rw [MONDTheory.relation_iff] at h
  calc
    circularSpeedSq a r * μ (a / T.a0.val) = (μ (a / T.a0.val) * a) * r := by
      rw [circularSpeedSq_eq]
      ring
    _ = newtonianAcceleration G M r * r := by rw [h]
    _ = G.val * M / r := by
      rw [newtonianAcceleration_eq]
      field_simp [hr]

/-- For a nonzero radius `r`, the Newtonian squared circular speed equals `G.val * M / r`. -/
lemma newtonian_circularSpeedSq (G : GravitationalConstant) (M r : ℝ) (hr : r ≠ 0) :
    circularSpeedSq (newtonianAcceleration G M r) r = G.val * M / r := by
  rw [circularSpeedSq_eq, newtonianAcceleration_eq]
  field_simp [hr]

/-- For a fixed nonzero enclosed mass `M`, two distinct nonzero radii have different Newtonian
squared circular speeds. -/
lemma newtonian_circularSpeedSq_ne (G : GravitationalConstant) (M r₁ r₂ : ℝ) (hM : M ≠ 0)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (h : r₁ ≠ r₂) :
    circularSpeedSq (newtonianAcceleration G M r₁) r₁ ≠
      circularSpeedSq (newtonianAcceleration G M r₂) r₂ := by
  rw [newtonian_circularSpeedSq G M r₁ hr₁, newtonian_circularSpeedSq G M r₂ hr₂]
  have hGM : G.val * M ≠ 0 := mul_ne_zero G.pos.ne' hM
  intro heq
  rw [div_eq_div_iff hr₁ hr₂] at heq
  exact h (mul_left_cancel₀ hGM heq).symm

/-- For a positive enclosed mass `M`, the Newtonian squared circular speed decreases strictly with
radius. -/
lemma newtonian_circularSpeedSq_strictAnti (G : GravitationalConstant) {M r₁ r₂ : ℝ}
    (hM : 0 < M) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    circularSpeedSq (newtonianAcceleration G M r₂) r₂ <
      circularSpeedSq (newtonianAcceleration G M r₁) r₁ := by
  have hr₂pos : 0 < r₂ := lt_trans hr₁ hr₂
  rw [newtonian_circularSpeedSq G M r₂ hr₂pos.ne',
    newtonian_circularSpeedSq G M r₁ hr₁.ne']
  have hGM : 0 < G.val * M := mul_pos G.pos hM
  rw [div_lt_div_iff₀ hr₂pos hr₁]
  exact mul_lt_mul_of_pos_left hr₂ hGM

/-- Where the interpolating function equals `1`, the squared circular speed equals
`G.val * M / r` at every nonzero radius `r`. -/
lemma MONDTheory.circularSpeedSq_of_mu_eq_one (T : MONDTheory) (G : GravitationalConstant)
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0) (hμ : μ (a / T.a0.val) = 1)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r = G.val * M / r := by
  rw [T.newtonian_limit μ hμ h]
  exact newtonian_circularSpeedSq G M r hr

/-- In the deep-MOND regime, the square of `circularSpeedSq` is the same at any two nonzero
radii with nonnegative `T.a0.val * newtonianAcceleration G M r`. -/
lemma MONDTheory.circularSpeedSq_deepMONDAcceleration_sq_eq (T : MONDTheory)
    (G : GravitationalConstant) (M r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : 0 ≤ T.a0.val * newtonianAcceleration G M r₁)
    (h₂ : 0 ≤ T.a0.val * newtonianAcceleration G M r₂) :
    circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₁)) r₁ ^ 2 =
      circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₂)) r₂ ^ 2 := by
  rw [circularSpeedSq_eq, circularSpeedSq_eq, T.flat_rotation G M r₁ hr₁ h₁,
    T.flat_rotation G M r₂ hr₂ h₂]

/-!

## C. Bridge to Physlib Newtonian gravity

Comparing `newtonianAcceleration` with the Euclidean norm of Physlib's pairwise classical gravity
acceleration identifies the scalar input `g_N` of the MOND law with Physlib's reference-frame force.

-/

open scoped Classical in
/-- In Physlib's classical reference frame, the norm of `pairGravityAcceleration` between
non-coincident particles equals `newtonianAcceleration`. -/
lemma norm_pairGravityAcceleration_eq_newtonianAcceleration {d : ℕ}
    {frame : ClassicalMechanics.ReferenceFrame d}
    (G : GravitationalConstant) (particles : Multiset frame.Particle)
    (source target : particles.ToType) (t : ℝ)
    (hne : source.1.pos t ≠ target.1.pos t) :
    ‖ClassicalMechanics.ReferenceFrame.pairGravityAcceleration G.val particles source target t‖ =
      newtonianAcceleration G source.1.mass.val ‖source.1.pos t - target.1.pos t‖ := by
  rw [newtonianAcceleration_eq]
  simp only [ClassicalMechanics.ReferenceFrame.pairGravityAcceleration,
    norm_smul, Real.norm_eq_abs]
  have hG : 0 < G.val := G.pos
  have hr : 0 < ‖source.1.pos t - target.1.pos t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hm : 0 ≤ source.1.mass.val := le_of_lt source.1.mass.property
  have hnum : 0 ≤ G.val * source.1.mass.val / ‖source.1.pos t - target.1.pos t‖ ^ 3 := by
    positivity
  rw [abs_of_nonneg hnum]
  have hne0 : ‖source.1.pos t - target.1.pos t‖ ≠ 0 := hr.ne'
  field_simp [hne0]

/-!

## D. Dimensional correctness

The MOND relation, the Newtonian acceleration law, the circular-speed relation, and the baryonic
Tully–Fisher relation are stated on quantities carrying their physical dimensions (`MONDTheory`,
`GravitationalConstant`, and `WithDim`) and proved invariant under every change of units.

-/

open UnitDependent LTMCTUnitChoices

/-- The MOND relation `T.Relation μ a.val gN.val` on a `MONDTheory` and dimension-tagged
accelerations `a` and `gN`. -/
def MONDRelation (μ : ℝ → ℝ) (T : MONDTheory)
    (a gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  T.Relation μ a.val gN.val

/-- The dimension-tagged MOND relation is invariant under every change of units. -/
lemma mondRelation_isDimensionallyCorrect (μ : ℝ → ℝ) :
    IsDimensionallyCorrect (MONDRelation μ) := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, MONDRelation, MONDTheory.relation_iff,
    MONDTheory.scaleUnit_a0, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  intro u1 u2 T a gN
  have hs : (↑((u2.dimScale u1) (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  apply propext
  constructor <;> intro h
  · field_simp [hs] at h ⊢
    simpa using h
  · field_simp [hs] at h ⊢
    simpa using h

/-- The Newtonian acceleration law `gN.val = newtonianAcceleration G M.val r.val` on
`GravitationalConstant`, mass `M`, radius `r`, and acceleration `gN`. -/
noncomputable def NewtonianAccelerationLaw (G : GravitationalConstant)
    (M : WithDim M𝓭 ℝ) (r : WithDim L𝓭 ℝ)
    (gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  gN.val = newtonianAcceleration G M.val r.val

/-- The Newtonian acceleration law is invariant under every change of units. -/
lemma newtonianAccelerationLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect NewtonianAccelerationLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, NewtonianAccelerationLaw,
    newtonianAcceleration_eq, GravitationalConstant.scaleUnit_val,
    GravitationalConstant.gravitationalConstantDimension, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  intro u1 u2 G M r gN
  have hL : (↑((u2.dimScale u1) L𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  have hM : (↑((u2.dimScale u1) M𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  have hT : (↑((u2.dimScale u1) T𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  simp only [map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
  apply propext
  constructor <;> intro h
  · field_simp [hL, hM, hT] at h ⊢
    linarith
  · field_simp [hL, hM, hT] at h ⊢
    linarith

/-- The circular-speed law `v2.val = circularSpeedSq a.val r.val` on dimension-tagged
acceleration `a`, radius `r`, and squared speed `v2`. -/
def CircularSpeedSqLaw (a : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (r : WithDim L𝓭 ℝ)
    (v2 : WithDim (L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  v2.val = circularSpeedSq a.val r.val

/-- The circular-speed law is invariant under every change of units. -/
lemma circularSpeedSqLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect CircularSpeedSqLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, CircularSpeedSqLaw, circularSpeedSq_eq,
    WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  intro u1 u2 a r v2
  have hL : (↑((u2.dimScale u1) L𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  have hT : (↑((u2.dimScale u1) T𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  simp only [map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
  apply propext
  constructor <;> intro h
  · field_simp [hL, hT] at h ⊢
    linarith
  · field_simp [hL, hT] at h ⊢
    linarith

/-- The baryonic Tully–Fisher law `v2.val ^ 2 = G.val * M.val * T.a0.val` on `MONDTheory`,
`GravitationalConstant`, mass `M`, and squared circular speed `v2`. -/
def BaryonicTullyFisherLaw (T : MONDTheory) (G : GravitationalConstant)
    (M : WithDim M𝓭 ℝ) (v2 : WithDim (L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  v2.val ^ 2 = G.val * M.val * T.a0.val

/-- The baryonic Tully–Fisher law is invariant under every change of units. -/
lemma baryonicTullyFisherLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect BaryonicTullyFisherLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, BaryonicTullyFisherLaw,
    MONDTheory.scaleUnit_a0, GravitationalConstant.scaleUnit_val,
    GravitationalConstant.gravitationalConstantDimension, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  intro u1 u2 T G M v2
  have hL : (↑((u2.dimScale u1) L𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  have hM : (↑((u2.dimScale u1) M𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  have hT : (↑((u2.dimScale u1) T𝓭) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  simp only [map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
  apply propext
  constructor <;> intro h
  · field_simp [hL, hM, hT] at h ⊢
    linarith
  · field_simp [hL, hM, hT] at h ⊢
    linarith

end MOND

end GeneralRelativity.Modified
