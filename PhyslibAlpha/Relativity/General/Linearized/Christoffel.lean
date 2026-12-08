/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Linearized.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Ring

/-!

# Linearized Christoffel symbols

The first-order connection of the metric `η_{μν} + h_{μν}`, as a function of the perturbation.

## i. Overview

Expanding the Levi-Civita connection `Γ^ρ_{μν} = ½ g^{ρl} (∂_μ g_{νl} + ∂_ν g_{μl} - ∂_l g_{μν})`
of `g_{μν} = η_{μν} + h_{μν}` to first order in `h`, the background contributes nothing (its
connection vanishes, `CoordinateMetric.minkowski` being constant) and the inverse metric enters to
zeroth order only, at its background value `η^{ρl}`. The first-order connection is therefore

`Γ^{(1)ρ}_{μν} = ½ η^{ρl} (∂_μ h_{νl} + ∂_ν h_{μl} - ∂_l h_{μν})`,

written here in the chart as `linearizedChristoffel`, with the partial derivatives `∂_` of
`SpaceAndTime.SpaceTime.Derivatives` and the inverse background metric `η^{ρl}` read off the
Minkowski coordinate metric.

The perturbation enters only through its first derivatives, so the symbols are symmetric in their
lower indices and differentiable wherever the components of `h` are twice differentiable.

## ii. Key results

- `linearizedChristoffel` : the first-order connection `Γ^{(1)ρ}_{μν}`.
- `linearizedChristoffel_symm` : symmetry `Γ^{(1)ρ}_{μν} = Γ^{(1)ρ}_{νμ}` in the lower indices.
- `differentiableAt_linearizedChristoffel` : differentiability at a `C²` point.

## iii. Table of contents

- A. The linearized symbols
- B. Symmetry and regularity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 (Sec. 18.1).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Linearized

variable {d : ℕ}

/-!

## A. The linearized symbols

The connection is contracted with the inverse of the flat background, which is constant, so the
whole first-order dependence sits in the three partial derivatives of `h`.

-/

/-- The inverse background metric `η^{ρl}` is the same at every chart point, the Minkowski
coordinate metric being constant. -/
lemma minkowski_ginvComp_eq (x y : SpaceTime d) (ρ l : Fin 1 ⊕ Fin d) :
    (CoordinateMetric.minkowski d).ginvComp y ρ l =
      (CoordinateMetric.minkowski d).ginvComp x ρ l :=
  rfl

/-- The first-order Christoffel symbols
`Γ^{(1)ρ}_{μν} = ½ η^{ρl} (∂_μ h_{νl} + ∂_ν h_{μl} - ∂_l h_{μν})` of the metric
`η_{μν} + h_{μν}`. -/
noncomputable def linearizedChristoffel (P : MetricPerturbation d) (x : SpaceTime d)
    (ρ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (1 / 2) * ∑ l, (CoordinateMetric.minkowski d).ginvComp x ρ l *
    (∂_ μ (fun z => P.hComp z ν l) x + ∂_ ν (fun z => P.hComp z μ l) x
      - ∂_ l (fun z => P.hComp z μ ν) x)

/-!

## B. Symmetry and regularity

The symbols inherit the symmetry of `h` in the lower indices, and their differentiability follows
from the components of `∂_ h` of a `C²` perturbation.

-/

/-- Symmetry of the linearized Christoffel symbols in their lower indices. -/
lemma linearizedChristoffel_symm (P : MetricPerturbation d) (x : SpaceTime d)
    (ρ μ ν : Fin 1 ⊕ Fin d) :
    linearizedChristoffel P x ρ μ ν = linearizedChristoffel P x ρ ν μ := by
  have hfun : (fun z => P.hComp z μ ν) = fun z => P.hComp z ν μ :=
    funext fun z => P.hComp_symm z μ ν
  simp only [linearizedChristoffel, hfun]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A `C²` perturbation has differentiable linearized Christoffel symbols at the point. -/
lemma differentiableAt_linearizedChristoffel {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (ρ μ ν : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => linearizedChristoffel P y ρ μ ν) x := by
  have hη : ∀ l, DifferentiableAt ℝ
      (fun y => (CoordinateMetric.minkowski d).ginvComp y ρ l) x := by
    intro l
    have hc : (fun y => (CoordinateMetric.minkowski d).ginvComp y ρ l) =
        fun _ => (CoordinateMetric.minkowski d).ginvComp x ρ l :=
      funext fun y => minkowski_ginvComp_eq x y ρ l
    rw [hc]
    exact differentiableAt_const _
  have hterm : ∀ l, DifferentiableAt ℝ
      (fun y => (CoordinateMetric.minkowski d).ginvComp y ρ l *
        (∂_ μ (fun z => P.hComp z ν l) y + ∂_ ν (fun z => P.hComp z μ l) y
          - ∂_ l (fun z => P.hComp z μ ν) y)) x := by
    intro l
    exact (hη l).mul (((SpaceTime.deriv_differentiableAt μ (hP ν l)).add
      (SpaceTime.deriv_differentiableAt ν (hP μ l))).sub
        (SpaceTime.deriv_differentiableAt l (hP μ ν)))
  simp only [linearizedChristoffel]
  have h := (DifferentiableAt.sum (u := Finset.univ) fun l _ => hterm l).const_mul (1 / 2)
  simpa only [Finset.sum_apply] using h

end Linearized

end GeneralRelativity
