/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!

# The torsion vector trace

The torsion vector trace `T_i = T^m_{im}` of an affine connection on the `(1 + d)`-dimensional
Lorentz index set, shared by Einstein–Cartan and teleparallel gravity.

## i. Overview

For an affine connection `T^k_{ij}` on the spacetime index set `Fin 1 ⊕ Fin d`, contracting the
first and third indices gives the torsion trace `T_i = T^m_{im} = -T^m_{mi}` for antisymmetric
torsion. The trace is the contraction entering the modified torsion of Einstein–Cartan theory and
the superpotential of teleparallel gravity, so its definition is shared here.

## ii. Key results

- `torsionTrace` : the torsion vector trace `T_i = T^m_{im}`.

## iii. Table of contents

- A. Definition

## iv. References

* Friedrich W. Hehl et al., *General Relativity with Spin and Torsion: Foundations and Prospects*,
  *Reviews of Modern Physics* 48, pp. 393-416 (1976), Sec. II
  (https://doi.org/10.1103/RevModPhys.48.393). [ref: Hehl1976]
* I. L. Shapiro, *Physical Aspects of the Space-Time Torsion*, *Physics Reports* 357, pp. 113-213
  (2002), Sec. 2 (https://arxiv.org/pdf/hep-th/0103093#page=4). [ref: Shapiro2002torsion]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Definition

The torsion trace contracts the first and third indices of the connection array. The coefficient
function stores the connection components `T^k_{ij}` in a chosen frame; the trace contracts the
first and third slots, so `T m i m` is the `(m, i, m)` component.

-/

/-- Torsion vector trace `T_i = T^m_{im}` of an affine connection on the `(1 + d)`-dimensional
Lorentz index set `Fin 1 ⊕ Fin d`. The argument `T` is the frame-component array `T^k_{ij}` of
the connection. -/
def torsionTrace {d : ℕ}
    (T : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (i : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ m : Fin 1 ⊕ Fin d, T m i m

end Common

end Modified

end GeneralRelativity
