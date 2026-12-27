/-
Copyright (c) 2026 Raidh Shaaz Waleed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raidh Shaaz Waleed
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
/-!

# Carnot efficiency and heat engines

Formalization of cyclic heat engines, refrigerators, and heat pumps operating between two
thermal reservoirs at positive absolute temperatures `T_C < T_H`, and proofs of Carnot's theorem
and the corresponding coefficient-of-performance bounds.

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
- `Thermodynamics.ReversedEngine.copRefrigerator_le_carnot` : Carnot COP bound for refrigerators.
- `Thermodynamics.ReversedEngine.copHeatPump_le_carnot` : Carnot COP bound for heat pumps.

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

/-- A cyclic thermodynamic heat engine operating between a hot reservoir at temperature
`hotTemperature` and a cold reservoir at temperature `coldTemperature`, obeying the First and
Second Laws of Thermodynamics for a cycle. -/
structure HeatEngine where
  /-- Temperature of the cold reservoir. -/
  coldTemperature : Temperature
  /-- Temperature of the hot reservoir. -/
  hotTemperature : Temperature
  /-- The cold reservoir has positive absolute temperature. -/
  coldTemperature_pos : 0 < (coldTemperature : ℝ)
  /-- The hot reservoir has positive absolute temperature. -/
  hotTemperature_pos : 0 < (hotTemperature : ℝ)
  /-- Heat absorbed from the hot reservoir in one cycle. -/
  heatAbsorbed : ℝ
  /-- Heat rejected to the cold reservoir in one cycle. -/
  heatRejected : ℝ
  /-- The engine absorbs positive heat from the hot reservoir. -/
  heatAbsorbed_pos : 0 < heatAbsorbed
  /-- The Clausius inequality from the Second Law: net entropy exported is nonnegative. -/
  clausius : heatAbsorbed / (hotTemperature : ℝ) ≤ heatRejected / (coldTemperature : ℝ)

namespace HeatEngine

/-- Net work extracted per cycle, `heatAbsorbed - heatRejected` (First Law for a cyclic
process). -/
def work (E : HeatEngine) : ℝ :=
  E.heatAbsorbed - E.heatRejected

/-- Thermal efficiency `work / heatAbsorbed` of a cyclic heat engine. -/
noncomputable def efficiency (E : HeatEngine) : ℝ :=
  E.work / E.heatAbsorbed

/-- A cyclic heat engine is reversible when the Clausius inequality holds with equality. -/
def IsReversible (E : HeatEngine) : Prop :=
  E.heatAbsorbed / (E.hotTemperature : ℝ) = E.heatRejected / (E.coldTemperature : ℝ)

/-- The thermal efficiency equals `1 - heatRejected / heatAbsorbed`. -/
lemma efficiency_eq_one_sub (E : HeatEngine) :
    E.efficiency = 1 - E.heatRejected / E.heatAbsorbed := by
  unfold efficiency work
  rw [sub_div, div_self E.heatAbsorbed_pos.ne']

/-- The heat rejected to the cold reservoir is strictly positive. -/
lemma heatRejected_pos (E : HeatEngine) : 0 < E.heatRejected := by
  have h1 : 0 < E.heatAbsorbed / (E.hotTemperature : ℝ) :=
    div_pos E.heatAbsorbed_pos E.hotTemperature_pos
  have h2 : 0 < E.heatRejected / (E.coldTemperature : ℝ) := lt_of_lt_of_le h1 E.clausius
  exact (div_pos_iff_of_pos_right E.coldTemperature_pos).mp h2

/-- **Carnot's theorem**: the efficiency of any cyclic heat engine operating between reservoirs
at temperatures `coldTemperature` and `hotTemperature` is bounded above by the Carnot
efficiency `1 - coldTemperature / hotTemperature`. -/
lemma efficiency_le_carnot (E : HeatEngine) :
    E.efficiency ≤ carnotEfficiency E.coldTemperature E.hotTemperature := by
  rw [E.efficiency_eq_one_sub, carnotEfficiency]
  have hratio : (E.coldTemperature : ℝ) / (E.hotTemperature : ℝ) ≤
      E.heatRejected / E.heatAbsorbed := by
    rw [div_le_div_iff₀ E.hotTemperature_pos E.heatAbsorbed_pos]
    have hcl := (div_le_div_iff₀ E.hotTemperature_pos E.coldTemperature_pos).mp E.clausius
    linarith
  linarith

/-- Carnot's efficiency bound is achieved if and only if the engine cycle is reversible. -/
lemma efficiency_eq_carnot_iff (E : HeatEngine) :
    E.efficiency = carnotEfficiency E.coldTemperature E.hotTemperature ↔ E.IsReversible := by
  rw [E.efficiency_eq_one_sub, carnotEfficiency, IsReversible]
  have h1 : 1 - E.heatRejected / E.heatAbsorbed =
      1 - (E.coldTemperature : ℝ) / (E.hotTemperature : ℝ) ↔
      E.heatRejected / E.heatAbsorbed =
        (E.coldTemperature : ℝ) / (E.hotTemperature : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [h1, div_eq_div_iff E.heatAbsorbed_pos.ne' E.hotTemperature_pos.ne',
    div_eq_div_iff E.hotTemperature_pos.ne' E.coldTemperature_pos.ne']
  constructor <;> intro h <;> linarith

/-- No cyclic heat engine operating with a positive cold-reservoir temperature can achieve
100% thermal efficiency. -/
lemma efficiency_lt_one (E : HeatEngine) : E.efficiency < 1 :=
  lt_of_le_of_lt E.efficiency_le_carnot
    (carnotEfficiency_lt_one E.coldTemperature_pos E.hotTemperature_pos)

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
lemma carnotHeatPumpCOP_eq_carnotRefrigeratorCOP_add_one {T_C T_H : Temperature}
    (hCH : (T_C : ℝ) < (T_H : ℝ)) :
    carnotHeatPumpCOP T_C T_H = carnotRefrigeratorCOP T_C T_H + 1 := by
  unfold carnotHeatPumpCOP carnotRefrigeratorCOP
  have hne : (T_H : ℝ) - (T_C : ℝ) ≠ 0 := sub_ne_zero.mpr hCH.ne'
  field_simp [hne]
  ring

/-- A cyclic refrigerator or heat pump driven by external work
`heatDelivered - heatExtracted > 0`, extracting heat `heatExtracted` from the cold reservoir at
`coldTemperature` and delivering heat `heatDelivered` to the hot reservoir at
`hotTemperature > coldTemperature`. -/
structure ReversedEngine where
  /-- Temperature of the cold reservoir. -/
  coldTemperature : Temperature
  /-- Temperature of the hot reservoir. -/
  hotTemperature : Temperature
  /-- The cold reservoir has positive absolute temperature. -/
  coldTemperature_pos : 0 < (coldTemperature : ℝ)
  /-- The hot reservoir is strictly hotter than the cold reservoir. -/
  coldTemperature_lt_hotTemperature : (coldTemperature : ℝ) < (hotTemperature : ℝ)
  /-- Heat extracted from the cold reservoir in one cycle. -/
  heatExtracted : ℝ
  /-- Heat delivered to the hot reservoir in one cycle. -/
  heatDelivered : ℝ
  /-- Positive net work `heatDelivered - heatExtracted` is supplied to drive the cycle. -/
  work_pos : 0 < heatDelivered - heatExtracted
  /-- The Clausius inequality from the Second Law,
  `heatExtracted / coldTemperature ≤ heatDelivered / hotTemperature`. -/
  clausius : heatExtracted / (coldTemperature : ℝ) ≤ heatDelivered / (hotTemperature : ℝ)

namespace ReversedEngine

/-- The hot reservoir has positive absolute temperature. -/
lemma hotTemperature_pos (R : ReversedEngine) : 0 < (R.hotTemperature : ℝ) :=
  lt_trans R.coldTemperature_pos R.coldTemperature_lt_hotTemperature

/-- Net work supplied per cycle, `heatDelivered - heatExtracted`. -/
def work (R : ReversedEngine) : ℝ :=
  R.heatDelivered - R.heatExtracted

/-- Coefficient of performance as a refrigerator, `heatExtracted / work`. -/
noncomputable def copRefrigerator (R : ReversedEngine) : ℝ :=
  R.heatExtracted / R.work

/-- Coefficient of performance as a heat pump, `heatDelivered / work`. -/
noncomputable def copHeatPump (R : ReversedEngine) : ℝ :=
  R.heatDelivered / R.work

/-- The heat-pump COP exceeds the refrigerator COP by `1`. -/
lemma copHeatPump_eq_copRefrigerator_add_one (R : ReversedEngine) :
    R.copHeatPump = R.copRefrigerator + 1 := by
  unfold copHeatPump copRefrigerator work
  have hne : R.heatDelivered - R.heatExtracted ≠ 0 := R.work_pos.ne'
  field_simp [hne]
  ring

/-- Carnot COP bound for refrigerators:
`copRefrigerator ≤ coldTemperature / (hotTemperature - coldTemperature)`. -/
lemma copRefrigerator_le_carnot (R : ReversedEngine) :
    R.copRefrigerator ≤ carnotRefrigeratorCOP R.coldTemperature R.hotTemperature := by
  unfold copRefrigerator carnotRefrigeratorCOP work
  have hdiff : 0 < (R.hotTemperature : ℝ) - (R.coldTemperature : ℝ) :=
    sub_pos.mpr R.coldTemperature_lt_hotTemperature
  rw [div_le_div_iff₀ R.work_pos hdiff]
  have hcl := (div_le_div_iff₀ R.coldTemperature_pos R.hotTemperature_pos).mp R.clausius
  linarith

/-- Carnot COP bound for heat pumps:
`copHeatPump ≤ hotTemperature / (hotTemperature - coldTemperature)`. -/
lemma copHeatPump_le_carnot (R : ReversedEngine) :
    R.copHeatPump ≤ carnotHeatPumpCOP R.coldTemperature R.hotTemperature := by
  rw [R.copHeatPump_eq_copRefrigerator_add_one,
    carnotHeatPumpCOP_eq_carnotRefrigeratorCOP_add_one R.coldTemperature_lt_hotTemperature]
  linarith [R.copRefrigerator_le_carnot]

end ReversedEngine

end Thermodynamics
