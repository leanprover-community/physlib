/-
Copyright (c) 2026 Trong-Nghia Be. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trong-Nghia Be
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
/-!

# Positive temperature

Absolute temperatures strictly above absolute zero, on which temperature and inverse temperature
determine one another.

## i. Overview

In equilibrium at temperature `T`, a state of energy `E` carries the Boltzmann factor
`exp (-β E)`. Here `β = 1 / (kB T)` is the inverse temperature and `kB` is the Boltzmann
constant. These factors need a finite, positive `β`, so they need `T` strictly above absolute
zero.

A `Temperature` is a nonnegative real, so absolute zero is one of its values. There `1 / (kB T)`
has no finite value. Lean sets division by zero to zero, so `Temperature.β` gives absolute zero
the inverse temperature `0`, which belongs to an infinitely hot system. Statements about
`Temperature.β` therefore carry the hypothesis that the temperature is positive.

A `PositiveTemperature` is a temperature together with a proof that it lies strictly above
absolute zero. Its inverse temperature is a positive real, so no convention is needed at
absolute zero. Temperature and inverse temperature determine one another, and a hotter system
has a smaller inverse temperature.

Absolute zero and infinite temperature are limits of positive temperatures, not values. The
limit `T → 0⁺` is the filter `atBot` on positive temperatures, and along it the inverse
temperature diverges. The limit `T → ∞` is the filter `atTop`, and along it the inverse
temperature tends to zero from above.

## ii. Key results

- `PositiveTemperature` : a temperature strictly above absolute zero.
- `PositiveTemperature.β` : the inverse temperature, a positive real.
- `PositiveTemperature.ofβ` : the positive temperature of a positive inverse temperature.
- `PositiveTemperature.βOrderIso` : temperature and inverse temperature determine one another,
  in reverse order.
- `PositiveTemperature.tendsto_β_atBot` : as `T → 0⁺` the inverse temperature diverges.
- `PositiveTemperature.tendsto_β_atTop_nhdsGT_zero` : as `T → ∞` the inverse temperature tends
  to `0⁺`.

## iii. Table of contents

- A. The type
- B. Order
- C. Inverse temperature
- D. The temperature of an inverse temperature
- E. Low and high temperature limits

## iv. References

* L. D. Landau & E. M. Lifshitz, Statistical Physics, Part 1, 3rd ed., §9 and §31.
  [ref: landau_statphys1]
* D. Tong, Lecture Notes on Statistical Physics, Chapter 1,
  https://www.damtp.cam.ac.uk/user/tong/statphys/one.pdf [ref: tong_statphys_notes_one]

-/

@[expose] public section

open NNReal Filter Topology

/-!

## A. The type

A positive temperature is a temperature together with a proof that it lies strictly above
absolute zero. It is determined by its real value.

-/

/-- An absolute temperature strictly above absolute zero.

Excluding absolute zero makes the inverse temperature `1 / (kB T)` finite and strictly positive,
so that temperature and inverse temperature determine one another. -/
structure PositiveTemperature where
  /-- The underlying temperature. -/
  toTemperature : Temperature
  /-- The temperature lies strictly above absolute zero. -/
  pos : 0 < toTemperature.val

namespace PositiveTemperature

variable (kB : BoltzmannConstant)

/-- Coercion to `Temperature`. -/
instance : Coe PositiveTemperature Temperature := ⟨toTemperature⟩

/-- The underlying real number of the positive temperature. -/
noncomputable def toReal (T : PositiveTemperature) : ℝ := T.toTemperature.toReal

/-- Coercion to `ℝ`. -/
noncomputable instance : Coe PositiveTemperature ℝ := ⟨toReal⟩

@[simp]
lemma toReal_toTemperature (T : PositiveTemperature) : T.toTemperature.toReal = (T : ℝ) := rfl

lemma toReal_pos (T : PositiveTemperature) : 0 < (T : ℝ) := NNReal.coe_pos.mpr T.pos

lemma toTemperature_injective : Function.Injective toTemperature := by
  rintro ⟨T₁, _⟩ ⟨T₂, _⟩ rfl
  rfl

@[ext]
lemma ext {T₁ T₂ : PositiveTemperature} (h : (T₁ : ℝ) = (T₂ : ℝ)) : T₁ = T₂ :=
  toTemperature_injective (Temperature.ext (NNReal.coe_injective h))

/-- The positive temperature with a given strictly positive real value. -/
noncomputable def ofRealPos (t : ℝ) (ht : 0 < t) : PositiveTemperature :=
  ⟨Temperature.ofRealNonneg t ht.le, NNReal.coe_pos.mp ht⟩

@[simp]
lemma toReal_ofRealPos (t : ℝ) (ht : 0 < t) : (ofRealPos t ht : ℝ) = t := rfl

/-!

## B. Order

Positive temperatures are ordered by their values, so `T₁ < T₂` when `T₂` is hotter.

-/

/-- Positive temperatures are ordered by their real values. `Temperature` carries no order yet;
once it does, this order should be its restriction to positive temperatures. -/
noncomputable instance : LinearOrder PositiveTemperature :=
  LinearOrder.lift' (fun T => (T : ℝ)) fun _ _ h => ext h

lemma le_iff_toReal_le {T₁ T₂ : PositiveTemperature} : T₁ ≤ T₂ ↔ (T₁ : ℝ) ≤ (T₂ : ℝ) := Iff.rfl

lemma lt_iff_toReal_lt {T₁ T₂ : PositiveTemperature} : T₁ < T₂ ↔ (T₁ : ℝ) < (T₂ : ℝ) := Iff.rfl

/-- There is no lowest positive temperature: below every positive temperature there is a
colder one. -/
instance : NoMinOrder PositiveTemperature where
  exists_lt T := ⟨ofRealPos ((T : ℝ) / 2) (half_pos T.toReal_pos), by
    simpa [lt_iff_toReal_lt] using half_lt_self T.toReal_pos⟩

/-- There is no highest positive temperature: above every positive temperature there is a
hotter one. -/
instance : NoMaxOrder PositiveTemperature where
  exists_gt T := ⟨ofRealPos ((T : ℝ) + 1) (by linarith [T.toReal_pos]), by
    simp [lt_iff_toReal_lt]⟩

/-- The positive temperature of value `1` in the chosen units, used as a default element. -/
noncomputable instance : Inhabited PositiveTemperature := ⟨ofRealPos 1 one_pos⟩

/-!

## C. Inverse temperature

On positive temperatures the inverse temperature is a positive real. It decreases as the system
gets hotter.

-/

/-- The inverse temperature `1 / (kB T)` of a positive temperature `T`, where `kB` is the
Boltzmann constant. It is the inverse temperature of the underlying `Temperature`, as a positive
real. -/
noncomputable def β (T : PositiveTemperature) : {x : ℝ // 0 < x} :=
  ⟨T.toTemperature.β kB, T.toTemperature.beta_pos kB T.pos⟩

lemma coe_β (T : PositiveTemperature) : (β kB T : ℝ) = T.toTemperature.β kB := rfl

lemma β_toReal (T : PositiveTemperature) : (β kB T : ℝ) = 1 / ((kB : ℝ) * (T : ℝ)) :=
  Temperature.β_toReal kB T.toTemperature

lemma β_pos (T : PositiveTemperature) : 0 < (β kB T : ℝ) := (β kB T).2

/-- A hotter system has a smaller inverse temperature. -/
lemma β_strictAnti : StrictAnti (β kB) := by
  intro T₁ T₂ h
  rw [← Subtype.coe_lt_coe, β_toReal, β_toReal]
  exact one_div_lt_one_div_of_lt (mul_pos kB.val_pos T₁.toReal_pos)
    (mul_lt_mul_of_pos_left h kB.val_pos)

lemma β_lt_β_iff {T₁ T₂ : PositiveTemperature} : β kB T₁ < β kB T₂ ↔ T₂ < T₁ :=
  (β_strictAnti kB).lt_iff_gt

lemma β_le_β_iff {T₁ T₂ : PositiveTemperature} : β kB T₁ ≤ β kB T₂ ↔ T₂ ≤ T₁ :=
  (β_strictAnti kB).le_iff_ge

/-!

## D. The temperature of an inverse temperature

Every positive inverse temperature belongs to exactly one positive temperature.

-/

/-- The positive temperature `1 / (kB b)` whose inverse temperature is the positive real `b`,
where `kB` is the Boltzmann constant. -/
noncomputable def ofβ (b : {x : ℝ // 0 < x}) : PositiveTemperature :=
  ofRealPos (1 / ((kB : ℝ) * b)) (one_div_pos.mpr (mul_pos kB.val_pos b.2))

@[simp]
lemma toReal_ofβ (b : {x : ℝ // 0 < x}) : (ofβ kB b : ℝ) = 1 / ((kB : ℝ) * b) := rfl

lemma toTemperature_ofβ (b : {x : ℝ // 0 < x}) :
    (ofβ kB b).toTemperature = Temperature.ofβ kB ⟨b, b.2.le⟩ := rfl

@[simp]
lemma β_ofβ (b : {x : ℝ // 0 < x}) : β kB (ofβ kB b) = b := by
  ext
  rw [β_toReal, toReal_ofβ, mul_one_div, one_div_div, mul_div_cancel_left₀ _ kB.val_ne_zero]

@[simp]
lemma ofβ_β (T : PositiveTemperature) : ofβ kB (β kB T) = T := by
  ext
  rw [toReal_ofβ, β_toReal, mul_one_div, one_div_div, mul_div_cancel_left₀ _ kB.val_ne_zero]

/-- A larger inverse temperature belongs to a colder system. -/
lemma ofβ_strictAnti : StrictAnti (ofβ kB) := fun b₁ b₂ h => by
  rwa [← β_lt_β_iff kB, β_ofβ, β_ofβ]

/-- Temperature and inverse temperature determine one another on positive temperatures, and a
higher temperature corresponds to a lower inverse temperature. -/
noncomputable def βOrderIso : PositiveTemperature ≃o {x : ℝ // 0 < x}ᵒᵈ :=
  Equiv.toOrderIso
    { toFun := fun T => OrderDual.toDual (β kB T)
      invFun := fun b => ofβ kB (OrderDual.ofDual b)
      left_inv := fun T => by simp
      right_inv := fun b => by simp }
    (β_strictAnti kB).antitone.dual_right
    fun _ _ h => (ofβ_strictAnti kB).antitone h

/-!

## E. Low and high temperature limits

The filter `atBot` on positive temperatures is the limit `T → 0⁺`, and `atTop` is `T → ∞`.

-/

/-- As a positive temperature decreases towards absolute zero, its value tends to `0⁺`. -/
lemma tendsto_toReal_atBot_nhdsGT_zero :
    Tendsto (fun T : PositiveTemperature => (T : ℝ)) atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩,
    Eventually.of_forall toReal_pos⟩
  · exact Eventually.of_forall fun T => ha.trans T.toReal_pos
  · filter_upwards [eventually_le_atBot (ofRealPos (a / 2) (half_pos ha))] with T hT
    exact (le_iff_toReal_le.1 hT).trans_lt (by simpa using half_lt_self ha)

/-- As a positive temperature increases without bound, so does its value. -/
lemma tendsto_toReal_atTop :
    Tendsto (fun T : PositiveTemperature => (T : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨ofRealPos (max b 1) (by positivity),
    fun T hT => (le_max_left b 1).trans (le_iff_toReal_le.1 hT)⟩

/-- As the temperature decreases towards absolute zero, the inverse temperature diverges. -/
lemma tendsto_β_atBot :
    Tendsto (fun T : PositiveTemperature => (β kB T : ℝ)) atBot atTop := by
  have h := TendstoNhdsWithinIoi.const_mul kB.val_pos tendsto_toReal_atBot_nhdsGT_zero
  rw [mul_zero] at h
  simpa only [β_toReal, one_div, Pi.inv_def] using h.inv_tendsto_nhdsGT_zero

/-- As the temperature increases without bound, the inverse temperature tends to `0⁺`. -/
lemma tendsto_β_atTop_nhdsGT_zero :
    Tendsto (fun T : PositiveTemperature => (β kB T : ℝ)) atTop (𝓝[>] 0) := by
  simpa only [β_toReal, one_div, Function.comp_def] using
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_toReal_atTop.const_mul_atTop kB.val_pos)

end PositiveTemperature
