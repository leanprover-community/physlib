/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
/-!

# The momentum of a charged particle

The nonrelativistic momentum and its rate of change.

## i. Overview

The nonrelativistic momentum of a particle of mass `m` with velocity `v` is `m v`. Newton's second
law equates its rate of change to the force. In this form the law also holds for relativistic
motion, with another relation between momentum and velocity.

This is the kinetic momentum. The canonical momentum of a charged particle contains in addition, in
SI units, the charge times the vector potential.

## ii. Key results

- `ChargedParticle.momentum` : The momentum `m v`.
- `ChargedParticle.deriv_momentum` : The rate of change is the mass times the acceleration.

## iii. Table of contents

- A. The momentum
- B. The rate of change of the momentum

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

open Time

namespace ChargedParticle

variable (S : ChargedParticle)

/-!

## A. The momentum

-/

/-- The nonrelativistic kinetic momentum `m v` of a particle of mass `m` with the velocity `v`. -/
noncomputable def momentum (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := S.mass • v

/-- Reversal of the charge does not change the momentum. -/
@[simp]
lemma momentum_chargeConjugate (v : EuclideanSpace ℝ (Fin 3)) :
    S.chargeConjugate.momentum v = S.momentum v := rfl

/-!

## B. The rate of change of the momentum

-/

/-- The rate of change of the momentum of a particle with the velocity `v(t)` is the mass times the
acceleration. -/
lemma deriv_momentum {v : Time → EuclideanSpace ℝ (Fin 3)} (hv : Differentiable ℝ v) (t : Time) :
    ∂ₜ (fun t => S.momentum (v t)) t = S.mass • ∂ₜ v t :=
  Time.deriv_smul v S.mass hv

end ChargedParticle

end ClassicalMechanics
