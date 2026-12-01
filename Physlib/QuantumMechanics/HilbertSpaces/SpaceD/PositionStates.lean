/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Physlib.QuantumMechanics.Operators.SpaceD.Position
/-!

# Position states

## i. Overview

Informally, the position "state" at `x : Space d` has a non-normalizable wavefunction which is
a Dirac-delta function centered at `x`. More precisely, the position "state" lives in the _rigged_
Hilbert space `𝓢(Space d, ℂ) < SpaceDHilbertSpace d μ < StrongDual ℂ 𝓢(Space d, ℂ)` as the element
of the dual of `𝓢(Space d, ℂ)` defined by evaluation at `x`.

## ii. Key results

- `positionState` : the position state as a member of the strong dual of the Schwartz space.
- `positionState_mulOperator` : on the Schwartz subspace, the position state at `x` is a
  generalized eigenvector of `𝓜 μ f` with eigenvalue `f x`.
- `positionState_comp_positionCLM` : the position state `positionState x` is a generalized
  eigenvector of `𝐱 i` with eigenvalue `xᵢ`.

## iii. Table of contents

- A. Position states
- B. Position states as generalized eigenvectors

## iv. References

* https://en.wikipedia.org/wiki/Rigged_Hilbert_space. [ref: wiki_rigged_hilbert_space]
-/

@[expose] public section

namespace QuantumMechanics
namespace SpaceDHilbertSpace

noncomputable section

open MeasureTheory
open scoped SchwartzMap

variable {d : ℕ}

/-!

## A. Position states

-/

/-- Position state as a member of the strong dual of the Schwartz space.

  For a given `x` this corresponds to the non-normalizable wavefunction `ψ(y) = δᵈ(y - x) -/
def positionState (x : Space d) : StrongDual ℂ 𝓢(Space d, ℂ) := TemperedDistribution.delta x

/-- The defining property of position states. -/
@[simp]
lemma positionState_apply (x : Space d) (f : 𝓢(Space d, ℂ)) : positionState x f = f x := rfl

/-- Two Schwartz maps are equal if they are equal on all position states. -/
lemma eq_of_eq_positionState {f g : 𝓢(Space d, ℂ)}
    (h : ∀ x, positionState x f = positionState x g) : f = g := by
  ext x
  exact h x

/-!

## B. Position states as generalized eigenvectors

-/

/-- The position state at `x` is a generalized eigenvector of Schwartz multiplication with
  eigenvalue `f x`. -/
lemma positionState_comp_smulLeftCLM (x : Space d) {f : Space d → ℂ} (hf : f.HasTemperateGrowth) :
    positionState x ∘L SchwartzMap.smulLeftCLM ℂ f = f x • positionState x := by
  ext ψ
  simp [SchwartzMap.smulLeftCLM_apply_apply hf]

/-- If `φ` represents the result of applying `𝓜 μ f` to the embedded Schwartz map `ψ`,
  then evaluating `φ` at `x` multiplies the evaluation of `ψ` by `f x`. The measure
  assigns positive mass to every nonempty open set, so the Schwartz representative is unique. -/
lemma positionState_mulOperator (μ : Measure (Space d)) [μ.HasTemperateGrowth]
    [μ.IsOpenPosMeasure] (x : Space d) {f : Space d → ℂ} (hf : f.HasTemperateGrowth)
    {ψ φ : 𝓢(Space d, ℂ)}
    (hφ : schwartzIncl μ φ =
      𝓜 μ f ⟨schwartzIncl μ ψ, mulOperator_domain_ge_of_hasTemperateGrowth hf μ ⟨ψ, rfl⟩⟩) :
    positionState x φ = f x * positionState x ψ := by
  have h : φ = SchwartzMap.smulLeftCLM ℂ f ψ := by
    apply (schwartzEquiv μ).injective
    apply Subtype.ext
    simpa only [SchwartzSubmodule.schwartzEquiv_apply_coe] using
      hφ.trans (mulOperator_apply_schwartzIncl hf μ ψ)
  simp [h, SchwartzMap.smulLeftCLM_apply_apply hf]

/-- The position state `positionState x` is a generalized eigenvector of `𝐱 i` with eigenvalue
`xᵢ`, in the bra form `⟨x| 𝐱ᵢ = xᵢ ⟨x|` as functionals on Schwartz space. Since `𝐱 i` is
symmetric and `xᵢ` is real, this is equivalent to the ket form `𝐱ᵢ |x⟩ = xᵢ |x⟩`. -/
lemma positionState_comp_positionCLM (x : Space d) (i : Fin d) :
    positionState x ∘L 𝐱 i = (x i : ℂ) • positionState x := by
  simpa [positionCLM, Space.coordCLM_apply, Space.coord_apply] using
    positionState_comp_smulLeftCLM x (f := Complex.ofRealCLM ∘L Space.coordCLM i) (by fun_prop)

end
end SpaceDHilbertSpace
end QuantumMechanics
