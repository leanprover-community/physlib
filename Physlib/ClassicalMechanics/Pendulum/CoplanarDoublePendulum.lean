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

- `ConfigurationSpace` is a pair of simple pendulum configurations, one for each string.

## iii. Table of contents

- A. Configuration space
- B. Relation to the Lagrangian

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §5, Problem 1 (`LnL_1.5.1`). [ref: landau_mechanics]
-/

@[expose] public section

noncomputable section

namespace ClassicalMechanics.CoplanarDoublePendulum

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

/-- A configuration consists of the two string angles from the downward vertical, each taken
modulo a full turn. The first string starts at the fixed pivot and the second at the first bob. -/
abbrev ConfigurationSpace :=
  SimplePendulum.ConfigurationSpace × SimplePendulum.ConfigurationSpace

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

end ClassicalMechanics.CoplanarDoublePendulum

end
