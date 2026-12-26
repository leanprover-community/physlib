/-
Copyright (c) 2026 Waleed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Waleed
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
/-!

# Carnot efficiency and heat engines

Formalization of cyclic heat engines, refrigerators, and heat pumps operating between two
thermal reservoirs at positive absolute temperatures `T_C < T_H`, and proofs of Carnot's
theorem and the corresponding coefficient-of-performance bounds.

## i. Overview

A cyclic heat engine operates between a hot reservoir at temperature `T_H > 0` and a cold
reservoir at temperature `T_C > 0`. In each cycle it absorbs heat `Q_H > 0` from the hot
reservoir, rejects heat `Q_C` to the cold reservoir, and performs net work `W = Q_H - Q_C`
(First Law of Thermodynamics for a cycle). By the Clausius inequality (Second Law),
`Q_H / T_H - Q_C / T_C ≤ 0`.

From these two laws we prove Carnot's theorem: the thermal efficiency `η = W / Q_H` satisfies
`η ≤ 1 - T_C / T_H`, with equality if and only if the cycle is reversible
(`Q_H / T_H = Q_C / T_C`), and strictly `η < 1` whenever `0 < T_C`. We also establish the
analogous Carnot upper bounds for the coefficient of performance (COP) of cyclic refrigerators
and heat pumps.

## ii. Key results

- `Thermodynamics.carnotEfficiency` : The Carnot efficiency `1 - T_C / T_H`.
- `Thermodynamics.HeatEngine.efficiency_le_carnot` : Carnot's theorem `η ≤ 1 - T_C / T_H`.
- `Thermodynamics.HeatEngine.efficiency_eq_carnot_iff` : Equality holds iff the cycle is
  reversible.
- `Thermodynamics.HeatEngine.efficiency_lt_one` : No cyclic engine reaches 100% efficiency when
  `0 < T_C`.
- `Thermodynamics.Refrigerator.cop_le_carnot` : Carnot COP bound for refrigerators.
- `Thermodynamics.HeatPump.cop_le_carnot` : Carnot COP bound for heat pumps.

## iii. Table of contents

- A. Carnot efficiency
- B. Cyclic heat engines and Carnot's theorem
- C. Refrigerators and heat pumps

## iv. References

* H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley, 1985,
  Chapter 4.
* E. Fermi, *Thermodynamics*, Dover Publications, 1956, Chapter 3.
-/

@[expose] public section

namespace Thermodynamics

/-!

## A. Carnot efficiency

-/

/-- The Carnot thermal efficiency `1 - T_C / T_H` of a reversible heat engine operating between
a cold reservoir at temperature `T_C` and a hot reservoir at temperature `T_H`. -/
noncomputable def carnotEfficiency (T_C T_H : Temperature) : ℝ :=
  1 - (T_C : ℝ) / (T_H : ℝ)

/-- The Carnot efficiency is strictly positive when `0 < T_H` and `T_C < T_H`. -/
lemma carnotEfficiency_pos {T_C T_H : Temperature} (hH : 0 < (T_H : ℝ))
    (hCH : (T_C : ℝ) < (T_H : ℝ)) : 0 < carnotEfficiency T_C T_H := by
  unfold carnotEfficiency
  have hlt : (T_C : ℝ) / (T_H : ℝ) < 1 := (div_lt_one hH).mpr hCH
  linarith

/-- The Carnot efficiency is strictly less than `1` when both reservoir temperatures are
strictly positive. -/
lemma carnotEfficiency_lt_one {T_C T_H : Temperature} (hC : 0 < (T_C : ℝ))
    (hH : 0 < (T_H : ℝ)) : carnotEfficiency T_C T_H < 1 := by
  unfold carnotEfficiency
  have hpos : 0 < (T_C : ℝ) / (T_H : ℝ) := div_pos hC hH
  linarith

/-- Lowering the cold reservoir temperature does not decrease the Carnot efficiency. -/
lemma carnotEfficiency_antitone_cold {T_C₁ T_C₂ T_H : Temperature} (hH : 0 < (T_H : ℝ))
    (h : (T_C₁ : ℝ) ≤ (T_C₂ : ℝ)) :
    carnotEfficiency T_C₂ T_H ≤ carnotEfficiency T_C₁ T_H := by
  unfold carnotEfficiency
  have hdiv : (T_C₁ : ℝ) / (T_H : ℝ) ≤ (T_C₂ : ℝ) / (T_H : ℝ) :=
    div_le_div_of_nonneg_right h hH.le
  linarith

/-- Raising the hot reservoir temperature does not decrease the Carnot efficiency. -/
lemma carnotEfficiency_monotone_hot {T_C T_H₁ T_H₂ : Temperature} (hH₁ : 0 < (T_H₁ : ℝ))
    (h : (T_H₁ : ℝ) ≤ (T_H₂ : ℝ)) :
    carnotEfficiency T_C T_H₁ ≤ carnotEfficiency T_C T_H₂ := by
  unfold carnotEfficiency
  have hdiv : (T_C : ℝ) / (T_H₂ : ℝ) ≤ (T_C : ℝ) / (T_H₁ : ℝ) :=
    div_le_div_of_nonneg_left T_C.val.2 hH₁ h
  linarith

/-!

## B. Cyclic heat engines and Carnot's theorem

-/

/-- A cyclic thermodynamic heat engine operating between a hot reservoir at temperature `T_H`
and a cold reservoir at temperature `T_C`, obeying the First and Second Laws of Thermodynamics
for a cycle. -/
structure HeatEngine where
  /-- Temperature of the cold reservoir. -/
  T_C : Temperature
  /-- Temperature of the hot reservoir. -/
  T_H : Temperature
  /-- The cold reservoir has positive absolute temperature. -/
  T_C_pos : 0 < (T_C : ℝ)
  /-- The hot reservoir has positive absolute temperature. -/
  T_H_pos : 0 < (T_H : ℝ)
  /-- Heat absorbed from the hot reservoir in one cycle. -/
  Q_H : ℝ
  /-- Heat rejected to the cold reservoir in one cycle. -/
  Q_C : ℝ
  /-- The engine absorbs positive heat from the hot reservoir. -/
  Q_H_pos : 0 < Q_H
  /-- Clausius inequality (Second Law): net entropy exported to the reservoirs is nonnegative. -/
  clausius : Q_H / (T_H : ℝ) ≤ Q_C / (T_C : ℝ)

namespace HeatEngine

/-- Net work extracted per cycle, `W = Q_H - Q_C` (First Law for a cyclic process). -/
def work (E : HeatEngine) : ℝ :=
  E.Q_H - E.Q_C

/-- Thermal efficiency `η = W / Q_H` of a cyclic heat engine. -/
noncomputable def efficiency (E : HeatEngine) : ℝ :=
  E.work / E.Q_H

/-- A cyclic heat engine is reversible when the Clausius inequality holds with equality. -/
def IsReversible (E : HeatEngine) : Prop :=
  E.Q_H / (E.T_H : ℝ) = E.Q_C / (E.T_C : ℝ)

/-- The thermal efficiency equals `1 - Q_C / Q_H`. -/
lemma efficiency_eq_one_sub (E : HeatEngine) :
    E.efficiency = 1 - E.Q_C / E.Q_H := by
  unfold efficiency work
  rw [sub_div, div_self E.Q_H_pos.ne']

/-- The heat rejected to the cold reservoir is strictly positive. -/
lemma Q_C_pos (E : HeatEngine) : 0 < E.Q_C := by
  have h1 : 0 < E.Q_H / (E.T_H : ℝ) := div_pos E.Q_H_pos E.T_H_pos
  have h2 : 0 < E.Q_C / (E.T_C : ℝ) := lt_of_lt_of_le h1 E.clausius
  exact (div_pos_iff_of_pos_right E.T_C_pos).mp h2

/-- **Carnot's theorem**: the efficiency of any cyclic heat engine operating between reservoirs
at temperatures `T_C` and `T_H` is bounded above by the Carnot efficiency `1 - T_C / T_H`. -/
theorem efficiency_le_carnot (E : HeatEngine) :
    E.efficiency ≤ carnotEfficiency E.T_C E.T_H := by
  rw [E.efficiency_eq_one_sub, carnotEfficiency]
  have hratio : (E.T_C : ℝ) / (E.T_H : ℝ) ≤ E.Q_C / E.Q_H := by
    rw [div_le_div_iff₀ E.T_H_pos E.Q_H_pos]
    have hcl := (div_le_div_iff₀ E.T_H_pos E.T_C_pos).mp E.clausius
    linarith
  linarith

/-- Carnot's efficiency bound is achieved if and only if the engine cycle is reversible. -/
theorem efficiency_eq_carnot_iff (E : HeatEngine) :
    E.efficiency = carnotEfficiency E.T_C E.T_H ↔ E.IsReversible := by
  rw [E.efficiency_eq_one_sub, carnotEfficiency, IsReversible]
  have h1 : 1 - E.Q_C / E.Q_H = 1 - (E.T_C : ℝ) / (E.T_H : ℝ) ↔
      E.Q_C / E.Q_H = (E.T_C : ℝ) / (E.T_H : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [h1, div_eq_div_iff E.Q_H_pos.ne' E.T_H_pos.ne',
    div_eq_div_iff E.T_H_pos.ne' E.T_C_pos.ne']
  constructor <;> intro h <;> linarith

/-- No cyclic heat engine operating with a positive cold-reservoir temperature can achieve
100% thermal efficiency. -/
theorem efficiency_lt_one (E : HeatEngine) : E.efficiency < 1 :=
  lt_of_le_of_lt E.efficiency_le_carnot (carnotEfficiency_lt_one E.T_C_pos E.T_H_pos)

end HeatEngine

/-!

## C. Refrigerators and heat pumps

-/

/-- The Carnot coefficient of performance `T_C / (T_H - T_C)` of a reversible refrigerator. -/
noncomputable def carnotRefrigeratorCOP (T_C T_H : Temperature) : ℝ :=
  (T_C : ℝ) / ((T_H : ℝ) - (T_C : ℝ))

/-- The Carnot coefficient of performance `T_H / (T_H - T_C)` of a reversible heat pump. -/
noncomputable def carnotHeatPumpCOP (T_C T_H : Temperature) : ℝ :=
  (T_H : ℝ) / ((T_H : ℝ) - (T_C : ℝ))

/-- The Carnot heat-pump COP exceeds the Carnot refrigerator COP by `1`. -/
lemma carnotHeatPumpCOP_eq_refrigerator_add_one {T_C T_H : Temperature}
    (hCH : (T_C : ℝ) < (T_H : ℝ)) :
    carnotHeatPumpCOP T_C T_H = carnotRefrigeratorCOP T_C T_H + 1 := by
  unfold carnotHeatPumpCOP carnotRefrigeratorCOP
  have hne : (T_H : ℝ) - (T_C : ℝ) ≠ 0 := sub_ne_zero.mpr hCH.ne'
  field_simp [hne]
  ring

/-- A cyclic refrigerator or heat pump driven by external work `W = Q_H - Q_C > 0`, extracting
heat `Q_C` from the cold reservoir at `T_C` and delivering heat `Q_H` to the hot reservoir
at `T_H > T_C`. -/
structure ReversedEngine where
  /-- Temperature of the cold reservoir. -/
  T_C : Temperature
  /-- Temperature of the hot reservoir. -/
  T_H : Temperature
  /-- The cold reservoir has positive absolute temperature. -/
  T_C_pos : 0 < (T_C : ℝ)
  /-- The hot reservoir is strictly hotter than the cold reservoir. -/
  T_C_lt_T_H : (T_C : ℝ) < (T_H : ℝ)
  /-- Heat extracted from the cold reservoir in one cycle. -/
  Q_C : ℝ
  /-- Heat delivered to the hot reservoir in one cycle. -/
  Q_H : ℝ
  /-- Positive net work `W = Q_H - Q_C` is supplied to drive the cycle. -/
  work_pos : 0 < Q_H - Q_C
  /-- Clausius inequality (Second Law): `Q_C / T_C ≤ Q_H / T_H`. -/
  clausius : Q_C / (T_C : ℝ) ≤ Q_H / (T_H : ℝ)

namespace ReversedEngine

/-- The hot reservoir has positive absolute temperature. -/
lemma T_H_pos (R : ReversedEngine) : 0 < (R.T_H : ℝ) :=
  lt_trans R.T_C_pos R.T_C_lt_T_H

/-- Net work supplied per cycle, `W = Q_H - Q_C`. -/
def work (R : ReversedEngine) : ℝ :=
  R.Q_H - R.Q_C

/-- Coefficient of performance as a refrigerator, `COP_R = Q_C / W`. -/
noncomputable def copRefrigerator (R : ReversedEngine) : ℝ :=
  R.Q_C / R.work

/-- Coefficient of performance as a heat pump, `COP_HP = Q_H / W`. -/
noncomputable def copHeatPump (R : ReversedEngine) : ℝ :=
  R.Q_H / R.work

/-- The heat-pump COP exceeds the refrigerator COP by `1`. -/
lemma copHeatPump_eq_copRefrigerator_add_one (R : ReversedEngine) :
    R.copHeatPump = R.copRefrigerator + 1 := by
  unfold copHeatPump copRefrigerator work
  have hne : R.Q_H - R.Q_C ≠ 0 := R.work_pos.ne'
  field_simp [hne]
  ring

/-- Carnot COP bound for refrigerators: `COP_R ≤ T_C / (T_H - T_C)`. -/
theorem copRefrigerator_le_carnot (R : ReversedEngine) :
    R.copRefrigerator ≤ carnotRefrigeratorCOP R.T_C R.T_H := by
  unfold copRefrigerator carnotRefrigeratorCOP work
  have hdiff : 0 < (R.T_H : ℝ) - (R.T_C : ℝ) := sub_pos.mpr R.T_C_lt_T_H
  rw [div_le_div_iff₀ R.work_pos hdiff]
  have hcl := (div_le_div_iff₀ R.T_C_pos R.T_H_pos).mp R.clausius
  linarith

/-- Carnot COP bound for heat pumps: `COP_HP ≤ T_H / (T_H - T_C)`. -/
theorem copHeatPump_le_carnot (R : ReversedEngine) :
    R.copHeatPump ≤ carnotHeatPumpCOP R.T_C R.T_H := by
  rw [R.copHeatPump_eq_copRefrigerator_add_one,
    carnotHeatPumpCOP_eq_refrigerator_add_one R.T_C_lt_T_H]
  linarith [R.copRefrigerator_le_carnot]

end ReversedEngine

end Thermodynamics
