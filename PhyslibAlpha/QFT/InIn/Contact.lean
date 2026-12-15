/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhyslibAlpha.QFT.InIn.Basic

/-!
# Regulated contact diagrams

Use the positive-branch leg product as the input.

## i. Overview

For a real Hamiltonian coupling the two branch integrals select an imaginary
part. The real parts may have no limit as the regulator is removed.

## ii. Key results

- `contactPlus_eq` translates the two external-leg orderings.
- `contactPlus_tendsto` passes to the limit after pairing the branches.

## iii. Table of contents

- A. Positive-branch convention and convergence

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open Complex MeasureTheory
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Positive-branch convention and convergence
-/

/-- Fplus contains the actual forward external legs, with the real Hamiltonian
coupling g kept outside. The lower-level contactSum takes the opposite order. -/
def contactPlus (μ : Measure ℝ) (g : ℝ) (Fplus : ℝ → ℂ) :=
  ∑ a : Bool, ∫ τ, phase a * (-(g : ℂ)) * (if a then Fplus τ else conj (Fplus τ)) ∂μ

lemma contactPlus_eq (μ : Measure ℝ) (g : ℝ) (Fplus : ℝ → ℂ) :
    contactPlus μ g Fplus = contactSum μ g (fun τ => conj (Fplus τ)) ∧
    contactPlus μ g Fplus = ↑(2 * g * (∫ τ, Fplus τ ∂μ).im) := by
  have h : contactPlus μ g Fplus = contactSum μ g (fun τ => conj (Fplus τ)) := by
    simp [contactPlus, contactSum]
  exact ⟨h, by rw [h, contactSum_eq, integral_conj, conj_im]; push_cast; ring⟩

/-- Removing a regulator after the branch sum only needs a majorant for
the imaginary parts. The real parts need not converge. -/
lemma contactPlus_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure ℝ) (g : ℝ) (F : ι → ℝ → ℂ) (f B : ℝ → ℝ)
    (hi : ∀ᶠ n in l, Integrable (F n) μ)
    (hb : ∀ᶠ n in l, ∀ᵐ t ∂μ, ‖(F n t).im‖ ≤ B t)
    (hB : Integrable B μ)
    (hl : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => (F n t).im) l (nhds (f t))) :
    Filter.Tendsto (fun n => contactPlus μ g (F n)) l
      (nhds (ofReal (2*g * ∫ t, f t ∂μ))) := by
  have lim := tendsto_integral_filter_of_dominated_convergence B
    (hi.mono fun _ h => h.im.aestronglyMeasurable) hb hB hl
  refine ((continuous_ofReal.tendsto _).comp (lim.const_mul (2*g))).congr' ?_
  filter_upwards [hi] with n hn
  rw [(contactPlus_eq μ g (F n)).2]
  exact congrArg (fun x : ℝ => ofReal (2*g*x)) (integral_im hn)

end QFT.InIn
