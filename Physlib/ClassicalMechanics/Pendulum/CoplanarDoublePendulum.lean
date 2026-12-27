/-
Copyright (c) 2025 Shlok Vaibhav Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shlok Vaibhav Singh
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Geometric.Basic
/-!
# Coplanar double pendulum

Two angles determine the positions of the two bobs in a vertical plane and their gravitational
potential energy.

## i. Overview

The first string hangs from a fixed pivot and the second starts at the first bob. We measure
both angles from the downward vertical, so each string contributes the displacement of a
simple pendulum. Subtracting the first bob's position from the second recovers the displacement
along the second string. The heights of the two bobs give the gravitational potential energy,
which is lowest when both strings point straight down.

## ii. Key results

- `ConfigurationSpace.toSpace` gives the two positions subject to the string length constraints.
- `ConfigurationSpace.toSpace_injective` shows that they determine the configuration when both
  strings have nonzero length.
- `ConfigurationSpace.potentialEnergy_eq` writes the potential energy in terms of the cosines of
  the two angles.
- `ConfigurationSpace.potentialEnergy_eq_hanging_iff` shows that for positive string lengths the
  hanging configuration is the unique minimum of the potential energy.

## iii. Table of contents

- A. Configuration space
- B. Gravitational potential energy
- C. Relation to the Lagrangian

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §5, Problem 1 (`LnL_1.5.1`). [ref: landau_mechanics]
-/

@[expose] public section

noncomputable section

namespace ClassicalMechanics

/-- The fixed data of a coplanar double pendulum: the string lengths, the masses of the two
bobs and the gravitational acceleration. The masses and the gravitational acceleration are
positive. -/
structure CoplanarDoublePendulum where
  /-- Length of the string from the pivot to the first bob. -/
  ℓ₁ : ℝ
  /-- Length of the string from the first bob to the second bob. -/
  ℓ₂ : ℝ
  /-- Mass of the first bob. -/
  m₁ : ℝ
  /-- Mass of the second bob. -/
  m₂ : ℝ
  /-- The gravitational acceleration. -/
  g : ℝ
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  g_pos : 0 < g

namespace CoplanarDoublePendulum

/-!
## A. Configuration space

With the pivot at the origin and the vertical axis pointing upwards, the positions of masses
$m_1$ and $m_2$ in terms of the string lengths $l_1$, $l_2$ and angles $\phi_1$, $\phi_2$ are
$$
\begin{aligned}
x_1 &= l_1\sin\phi_1\\
y_1 &= -l_1\cos\phi_1\\
x_2 &= l_1\sin\phi_1 + l_2\sin\phi_2\\
y_2 &= -l_1\cos\phi_1 - l_2\cos\phi_2
\end{aligned}
$$
-/

/-- The two string angles from the downward vertical, each taken modulo a full turn. -/
@[ext]
structure ConfigurationSpace where
  /-- The angle of the string attached to the pivot. -/
  φ₁ : SimplePendulum.ConfigurationSpace
  /-- The angle of the string attached to the first bob. -/
  φ₂ : SimplePendulum.ConfigurationSpace

namespace ConfigurationSpace

variable (P : CoplanarDoublePendulum)

/-- The positions of the two bobs of `P`, with the pivot at the origin. -/
def toSpace (q : ConfigurationSpace) : Space 2 × Space 2 :=
  let r₁ := q.φ₁.toSpace P.ℓ₁
  (r₁, r₁ + q.φ₂.toSpace P.ℓ₂)

/-- The first bob stays one string length from the pivot. -/
@[simp]
lemma norm_toSpace_fst (q : ConfigurationSpace) :
    ‖(toSpace P q).1‖ = |P.ℓ₁| :=
  q.φ₁.toSpace_norm P.ℓ₁

/-- The distance between the bobs is the length of the second string. -/
@[simp]
lemma norm_toSpace_snd_sub_fst (q : ConfigurationSpace) :
    ‖(toSpace P q).2 - (toSpace P q).1‖ = |P.ℓ₂| := by
  simp [toSpace]

/-- For nonzero string lengths, the two bob positions determine both string angles. -/
lemma toSpace_injective (h₁ : P.ℓ₁ ≠ 0) (h₂ : P.ℓ₂ ≠ 0) :
    Function.Injective (toSpace P) := by
  intro p q h
  refine ConfigurationSpace.ext
    (SimplePendulum.ConfigurationSpace.toSpace_injective h₁ (congrArg Prod.fst h))
    (SimplePendulum.ConfigurationSpace.toSpace_injective h₂ ?_)
  simpa [toSpace] using congrArg (fun r => r.2 - r.1) h

end ConfigurationSpace

/-!
## B. Gravitational potential energy

We take the pivot as the zero of height, so each bob contributes its mass times the
gravitational acceleration times its height. Both strings pointing straight down is the
lowest configuration. For positive string lengths it is the unique minimum of the potential
energy.
-/

namespace ConfigurationSpace

variable (P : CoplanarDoublePendulum)

/-- The gravitational potential energy of the two bobs, with the pivot at height zero. -/
def potentialEnergy (q : ConfigurationSpace) : ℝ :=
  P.m₁ * P.g * (toSpace P q).1 1 + P.m₂ * P.g * (toSpace P q).2 1

/-- The potential energy in terms of the cosines of the two angles. -/
lemma potentialEnergy_eq (q : ConfigurationSpace) :
    potentialEnergy P q =
      -((P.m₁ + P.m₂) * P.g * P.ℓ₁ * q.φ₁.cos + P.m₂ * P.g * P.ℓ₂ * q.φ₂.cos) := by
  simp only [potentialEnergy, toSpace, Space.add_apply,
    SimplePendulum.ConfigurationSpace.toSpace_apply_one]
  ring

/-- The configuration in which both strings point straight down. -/
def hanging : ConfigurationSpace :=
  ⟨SimplePendulum.ConfigurationSpace.ofAngle 0, SimplePendulum.ConfigurationSpace.ofAngle 0⟩

/-- The potential energy when both strings point straight down. -/
lemma potentialEnergy_hanging :
    potentialEnergy P hanging = -((P.m₁ + P.m₂) * P.g * P.ℓ₁ + P.m₂ * P.g * P.ℓ₂) := by
  simp [potentialEnergy_eq, hanging]

/-- For non-negative string lengths, no configuration has lower potential energy than the
hanging one. -/
lemma potentialEnergy_hanging_le (h₁ : 0 ≤ P.ℓ₁) (h₂ : 0 ≤ P.ℓ₂) (q : ConfigurationSpace) :
    potentialEnergy P hanging ≤ potentialEnergy P q := by
  have hc₁ := q.φ₁.cos_le_one
  have hc₂ := q.φ₂.cos_le_one
  have hm := add_pos P.m₁_pos P.m₂_pos
  rw [potentialEnergy_hanging, potentialEnergy_eq]
  nlinarith [mul_nonneg (mul_nonneg hm.le P.g_pos.le) h₁,
    mul_nonneg (mul_nonneg P.m₂_pos.le P.g_pos.le) h₂,
    mul_le_mul_of_nonneg_left hc₁ (mul_nonneg (mul_nonneg hm.le P.g_pos.le) h₁),
    mul_le_mul_of_nonneg_left hc₂ (mul_nonneg (mul_nonneg P.m₂_pos.le P.g_pos.le) h₂)]

/-- For positive string lengths, the hanging configuration is the only one with the minimal
potential energy. -/
lemma potentialEnergy_eq_hanging_iff (h₁ : 0 < P.ℓ₁) (h₂ : 0 < P.ℓ₂) (q : ConfigurationSpace) :
    potentialEnergy P q = potentialEnergy P hanging ↔ q = hanging := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hc₁ := q.φ₁.cos_le_one
  have hc₂ := q.φ₂.cos_le_one
  have a₁ : 0 < (P.m₁ + P.m₂) * P.g * P.ℓ₁ :=
    mul_pos (mul_pos (add_pos P.m₁_pos P.m₂_pos) P.g_pos) h₁
  have a₂ : 0 < P.m₂ * P.g * P.ℓ₂ := mul_pos (mul_pos P.m₂_pos P.g_pos) h₂
  rw [potentialEnergy_hanging, potentialEnergy_eq] at h
  -- Each cosine is at most one, so both must equal one.
  have e₁ : q.φ₁.cos = 1 := by nlinarith [mul_le_mul_of_nonneg_left hc₂ a₂.le]
  have e₂ : q.φ₂.cos = 1 := by nlinarith [mul_le_mul_of_nonneg_left hc₁ a₁.le]
  exact ConfigurationSpace.ext ((q.φ₁.cos_eq_one_iff).mp e₁) ((q.φ₂.cos_eq_one_iff).mp e₂)

end ConfigurationSpace

/-!
## C. Relation to the Lagrangian

The following calculation gives the physical motivation for the position map. It has yet to
be formalized. Differentiating the positions gives the velocities. Taking the pivot as the
zero of gravitational potential energy, the kinetic and potential energies are
$$
\begin{aligned}
T_1 &= \tfrac{1}{2}m_1(\dot{x}_1^2 + \dot{y}_1^2) = \tfrac{1}{2}m_1 l_1^2\dot{\phi}_1^2\\
V_1 &= m_1 g y_1 = -m_1 g l_1\cos\phi_1\\
T_2 &= \tfrac{1}{2}m_2(\dot{x}_2^2 + \dot{y}_2^2)
    = \tfrac{1}{2}m_2\bigl(l_1^2\dot{\phi}_1^2 + l_2^2\dot{\phi}_2^2
      + 2l_1 l_2\dot{\phi}_1\dot{\phi}_2\cos(\phi_1 - \phi_2)\bigr)\\
V_2 &= m_2 g y_2 = -m_2 g\bigl(l_1\cos\phi_1 + l_2\cos\phi_2\bigr)
\end{aligned}
$$

Combining these terms gives the Lagrangian $\mathcal{L} = T_1 + T_2 - V_1 - V_2$.
$$
\mathcal{L} = \tfrac{1}{2}(m_1 + m_2)l_1^2\dot{\phi}_1^2 + \tfrac{1}{2}m_2 l_2^2\dot{\phi}_2^2+
  m_2 l_1 l_2\dot{\phi}_1\dot{\phi}_2\cos(\phi_1 - \phi_2)+
  (m_1 + m_2)g l_1\cos\phi_1 + m_2 g l_2\cos\phi_2
$$
-/

end CoplanarDoublePendulum

end ClassicalMechanics

end
