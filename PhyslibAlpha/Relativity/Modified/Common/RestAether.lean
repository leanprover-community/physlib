/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic

/-!

# The Minkowski rest-frame aether vector

The canonical rest-frame four-velocity `u^a = (1, 0, 0, 0)` as a `Lorentz.Vector 3`, shared by
modified-gravity theories that choose a preferred rest frame.

## i. Overview

In the `+---` convention the preferred rest frame selects the vector underlying the zero
Lorentz velocity `Lorentz.Velocity.zero` of `Lorentz.Velocity 3`, namely the timelike standard
basis vector `Lorentz.Vector.basis (Sum.inl 0)`. It has only its time component nonvanishing and
unit Minkowski norm, which is the normalization used by Einstein–Aether and TeVeS when writing
their rest-frame configurations.

## ii. Key results

- `minkowskiRestAether` : the rest-frame four-velocity `(1, 0, 0, 0)` as a `Lorentz.Vector 3`,
  the vector underlying `Lorentz.Velocity.zero`.
- `minkowskiRestAether_norm` : its Minkowski product with itself is `1`.

## iii. Table of contents

- A. The rest-frame vector

## iv. References

* Ted Jacobson and David Mattingly, *Gravity with a Dynamical Preferred Frame*, *Physical Review D*
  (2001), Sec. II (https://arxiv.org/pdf/gr-qc/0007031#page=2). [ref: JacobsonMattingly2001]
* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. The rest-frame vector

The rest-frame aether is the temporal standard basis vector of `Lorentz.Vector 3`.

-/

/-- The rest-frame aether four-velocity `u^a = (1, 0, 0, 0)` as the vector underlying the zero
Lorentz velocity `Lorentz.Velocity.zero` of `Lorentz.Velocity 3`. -/
noncomputable def minkowskiRestAether : Lorentz.Vector 3 :=
  (Lorentz.Velocity.zero).1

/-- The rest-frame aether has unit Minkowski norm in the `+---` convention. -/
lemma minkowskiRestAether_norm :
    Lorentz.Vector.minkowskiProductMap minkowskiRestAether minkowskiRestAether = 1 := by
  rw [minkowskiRestAether, ← Lorentz.Vector.minkowskiProduct_apply]
  exact Lorentz.Velocity.minkowskiProduct_self_eq_one Lorentz.Velocity.zero

end Common

end Modified

end GeneralRelativity
