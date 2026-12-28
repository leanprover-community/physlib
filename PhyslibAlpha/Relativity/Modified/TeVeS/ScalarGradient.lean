/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.ScalarGradient
public import PhyslibAlpha.Relativity.Modified.TeVeS.Basic

/-!

# The TeVeS scalar gradient

The TeVeS scalar-field gradient as a real Lorentz tensor.

## i. Overview

The shared scalar gradient tensor in `Modified.Common.ScalarGradient` packages the partial
derivatives `∂_μ f` of a scalar field on `SpaceTime 3` as a lower-index real Lorentz tensor. This
module specializes it to the TeVeS scalar field `φ`.

## ii. Key results

- `TeVeSMetric.scalarGradientTensor` : the gradient `∂_μ φ` of the TeVeS scalar field.

## iii. Table of contents

- A. Scalar gradient tensor

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. Scalar gradient tensor

The scalar gradient is a covariant vector field on spacetime.

-/

/-- The TeVeS scalar gradient `∂_μ φ` as a lower-index real Lorentz tensor. -/
noncomputable def TeVeSMetric.scalarGradientTensor (T : TeVeSMetric) (x : SpaceTime 3) :
    ℝT[3, .down] :=
  _root_.GeneralRelativity.Modified.Common.scalarGradientTensor T.φ x

end TeVeS

end Modified

end GeneralRelativity
