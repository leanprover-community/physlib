/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!

# Divergence theorem on a spatial box

## i. Overview

This file supplies the spatial integration-by-parts tool used by the
three-dimensional wave energy method.  It records Mathlib's Bochner divergence
theorem in the form needed for the wave energy: for a continuous vector field
on a closed box whose derivatives exist in the interior and whose normal
components vanish on every face, the integral of the divergence is zero.

The three-dimensional wave energy identifies its time derivative with this
divergence for a solution of `u_tt = Δu`.

## ii. Key results

- `SpaceChart` : the coordinate model `Fin 3 → ℝ` for the spatial box.
- `integral_divergence_box_eq_zero` : the divergence theorem on a box, for a field whose
  boundary flux vanishes.

## iii. Table of contents

- A. The divergence theorem in a box

## iv. References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §C.2. [ref: Evans2010PDE]
-/
@[expose] public section

/-! ## A. The divergence theorem in a box -/

open Set MeasureTheory BoxIntegral

namespace GeneralRelativity.InitialData

/-- The coordinate model for a three-dimensional spatial chart, identified with
`Fin 3 → ℝ`. -/
abbrev SpaceChart : Type := Fin 3 → ℝ

/-- **Divergence theorem with vanishing boundary flux.**  If `F` is continuous
on the closed box, differentiable in its interior with derivative `F'`, and each
face integral of the normal component of `F` vanishes, then the integral of the
divergence of `F` is zero. -/
lemma integral_divergence_box_eq_zero
    (I : Box (Fin 3)) (F : SpaceChart → SpaceChart) (F' : SpaceChart → SpaceChart →L[ℝ] SpaceChart)
    (hF_cont : ContinuousOn F (Box.Icc I))
    (hF_deriv : ∀ x ∈ Box.Ioo I, HasFDerivAt F (F' x) x)
    (hdiv_int : IntegrableOn (fun x => ∑ i, F' x (Pi.single i 1) i) (Box.Icc I))
    (hface_upper : ∀ i : Fin 3,
      (∫ x in Box.Icc (I.face i), F (i.insertNth (I.upper i) x) i) = 0)
    (hface_lower : ∀ i : Fin 3,
      (∫ x in Box.Icc (I.face i), F (i.insertNth (I.lower i) x) i) = 0) :
    (∫ x in Box.Icc I, ∑ i, F' x (Pi.single i 1) i) = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable
    (n := 2) (E := ℝ) (a := I.lower) (b := I.upper) I.lower_le_upper F F' ∅
    (by simp) hF_cont
    (by
      intro x hx
      refine hF_deriv x ?_
      rw [Box.Ioo]
      exact hx.1)
    hdiv_int
  have hR :
      (∑ i : Fin 3,
        ((∫ x in Icc (I.lower ∘ i.succAbove) (I.upper ∘ i.succAbove),
            F (i.insertNth (I.upper i) x) i) -
          ∫ x in Icc (I.lower ∘ i.succAbove) (I.upper ∘ i.succAbove),
            F (i.insertNth (I.lower i) x) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hu :
        (∫ x in Icc (I.lower ∘ i.succAbove) (I.upper ∘ i.succAbove),
          F (i.insertNth (I.upper i) x) i) = 0 := by
      simpa [Box.Icc_def, Box.face] using hface_upper i
    have hl :
        (∫ x in Icc (I.lower ∘ i.succAbove) (I.upper ∘ i.succAbove),
          F (i.insertNth (I.lower i) x) i) = 0 := by
      simpa [Box.Icc_def, Box.face] using hface_lower i
    rw [hu, hl, sub_self]
  rw [hR] at h
  simpa [Box.Icc_def] using h

end GeneralRelativity.InitialData
