/-
Copyright (c) 2025 Shlok Vaibhav Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shlok Vaibhav Singh
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Geometric.Basic
/-!
# Coplanar double pendulum

Two angles determine the positions of the two bobs in a vertical plane.

## i. Overview

The first string hangs from a fixed pivot and the second starts at the first bob. We measure
both angles from the downward vertical, so each string contributes the displacement of a
simple pendulum. Subtracting the first bob's position from the second recovers the displacement
along the second string.

## ii. Key results

- `ConfigurationSpace.toSpace` gives the two positions subject to the string length constraints.
- `ConfigurationSpace.norm_toSpace_snd_mem_Icc` bounds the distance from the pivot to the second
  bob by the difference and the sum of the two string lengths.
- `ConfigurationSpace.toSpace_injective` shows that they determine the configuration when both
  strings have nonzero length.

## iii. Table of contents

- A. Configuration space
- B. Relation to the Lagrangian

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §5, Problem 1 (`LnL_1.5.1`). [ref: landau_mechanics]
-/

@[expose] public section

noncomputable section

namespace ClassicalMechanics

/-- The fixed string lengths of a coplanar double pendulum. -/
structure CoplanarDoublePendulum where
  /-- Length of the string from the pivot to the first bob. -/
  ℓ₁ : ℝ
  /-- Length of the string from the first bob to the second bob. -/
  ℓ₂ : ℝ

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

/-- The second bob is at least the difference and at most the sum of the two string lengths
from the pivot. The bounds are reached when the strings point in opposite or equal
directions. -/
lemma norm_toSpace_snd_mem_Icc (q : ConfigurationSpace) :
    ‖(toSpace P q).2‖ ∈ Set.Icc |(|P.ℓ₁| - |P.ℓ₂|)| (|P.ℓ₁| + |P.ℓ₂|) := by
  set p := toSpace P q
  have h₁ : ‖p.1‖ = |P.ℓ₁| := norm_toSpace_fst P q
  have h₂ : ‖p.2 - p.1‖ = |P.ℓ₂| := norm_toSpace_snd_sub_fst P q
  have hadd : ‖p.2‖ ≤ ‖p.2 - p.1‖ + ‖p.1‖ := by
    simpa using norm_add_le (p.2 - p.1) p.1
  have hfst : ‖p.1‖ ≤ ‖p.2‖ + ‖p.2 - p.1‖ := by
    simpa using norm_sub_le p.2 (p.2 - p.1)
  have hsub : ‖p.2 - p.1‖ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le p.2 p.1
  exact ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, by linarith⟩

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
## B. Relation to the Lagrangian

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
