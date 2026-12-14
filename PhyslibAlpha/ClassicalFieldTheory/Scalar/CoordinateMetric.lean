/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.Scalar.Metric
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic

/-!
# Coordinate metrics for scalar fields

Relate the signed scalar density to the Physlib coordinate metric.

## i. Overview

Evaluate a coordinate metric at a point of its chart. Simultaneous reversal
acts on both metric tensors and preserves the domain. The positive timelike
sign agrees with the Minkowski metric of Physlib.

## ii. Key results

- `reversed_density` is independent of the chosen metric sign.
- `minkowski_eq` matches the upstream flat convention.
- `flrw` gives a conformally flat coordinate metric on the regular patch.

## iii. Table of contents

- A. General coordinate metrics
- B. Conformally flat coordinates

## iv. References

- Physlib, `GeneralRelativity.CoordinateMetric` and `minkowskiMatrix`.
-/

open GeneralRelativity Matrix
@[expose] public noncomputable section
namespace ClassicalFieldTheory.Scalar

/-!
## A. General coordinate metrics
-/

variable {d : ℕ}

/-- Density evaluated on the coordinate components supplied by Physlib. -/
def atPoint (s : Signature) (C : CoordinateMetric d) (x : SpaceTime d)
    (p : (Fin 1 ⊕ Fin d) → ℝ) (V : ℝ) := density s (C.gMatrix x) (C.ginvMatrix x) p V

/-- Reverse the two metric tensors without changing the regular domain. -/
def reversed (C : CoordinateMetric d) : CoordinateMetric d :=
  CoordinateMetric.ofComponents (fun x μ ν => -C.gComp x μ ν)
    (fun x μ ν => -C.ginvComp x μ ν) C.domain
    (fun x μ ν => by rw [C.gComp_symm x μ ν])
    (fun x hx μ ν => by
      simp only [neg_mul_neg]
      exact C.sum_g_mul_ginv hx μ ν)

lemma reversed_density (s : Signature) (C : CoordinateMetric d) (x : SpaceTime d)
    (p : (Fin 1 ⊕ Fin d) → ℝ) (V : ℝ) :
    atPoint (flip s) (reversed C) x p V = atPoint s C x p V := by
  have hg : (reversed C).gMatrix x = -C.gMatrix x := by
    ext i j
    simp [reversed, CoordinateMetric.gMatrix]
  have hi : (reversed C).ginvMatrix x = -C.ginvMatrix x := by
    ext i j
    simp [reversed, CoordinateMetric.ginvMatrix]
  rw [atPoint, hg, hi, flip_density]
  rfl

/-!
## B. Conformally flat coordinates
-/

lemma minkowski_eq (x : SpaceTime 3) :
    (CoordinateMetric.minkowski 3).gMatrix x = flat mostlyMinus 1 := by
  have hm : (CoordinateMetric.minkowski 3).gMatrix x = minkowskiMatrix := by
    ext i j
    simp [CoordinateMetric.minkowski, CoordinateMetric.const, CoordinateMetric.ofInvLeft,
      CoordinateMetric.gMatrix, CoordinateMetric.gComp,
      realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
  rw [hm, minkowskiMatrix.as_diagonal, flat]
  congr 1
  funext i
  cases i <;> simp [mostlyMinus]

/-- Conformally flat metric on the patch where a ≠ 0. When a depends only on
conformal time this is the spatially flat FLRW metric. -/
def flrw (s : Signature) (a : SpaceTime 3 → ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun x => flat s (a x)) (fun x => flat s (a x)⁻¹)
    {x | a x ≠ 0} (fun x μ ν => by simp [flat, diagonal_apply, eq_comm]; grind)
    (fun x hx μ ν => by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun A : Matrix Index Index ℝ => A μ ν) (inverse s (a := a x) hx))

lemma atPoint_ofComponents (s : Signature)
    {g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    {domain : Set (SpaceTime d)} {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0} (x : SpaceTime d) (p : Fin 1 ⊕ Fin d → ℝ) (V : ℝ) :
    atPoint s (CoordinateMetric.ofComponents g ginv domain hg hinv) x p V =
      density s (of (g x)) (of (ginv x)) p V := by
  unfold atPoint
  congr 1 <;> ext i j <;>
    simp only [CoordinateMetric.gMatrix, CoordinateMetric.ginvMatrix, Matrix.of_apply,
      CoordinateMetric.ofComponents_gComp, CoordinateMetric.ofComponents_ginvComp]

lemma flrw_density (s : Signature) (a : SpaceTime 3 → ℝ) {x : SpaceTime 3} (ha : a x ≠ 0)
    (p : Index → ℝ) (V : ℝ) :
    atPoint s (flrw s a) x p V =
      a x^2/2 * ((p (.inl 0))^2 - ∑ i, (p (.inr i))^2) - a x^4*V := by
  unfold flrw
  refine (atPoint_ofComponents s x p V).trans ?_
  exact flat_density s ha p V

end ClassicalFieldTheory.Scalar
