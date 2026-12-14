/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import PhyslibAlpha.QFT.Wightman

/-!
# Coupled scalar modes at constant turn

Propagate exact mixed external legs in a two-field inflationary model.

## i. Overview

Use dimensionless time z = −kτ > 0 and unit sound speeds. The parameters m and
ℓ stand for the entropy mass squared in Hubble units and the turn coupling.
The first-order equations retain the derivative mixing in the quadratic action.
Boundary amplitudes enter only when a field is contracted with an external state.

## ii. Key results

- `solves_external` propagates the two external legs at any mixing.
- `external_tendsto_power` identifies the adiabatic boundary value with the power.

## iii. Table of contents

- A. Two-field dynamics
- B. Exact external legs

## iv. References

- Huenupi et al., [Pushing the Primordial Frontier: Exact Linear Solutions in Multifield
  Inflation](https://arxiv.org/pdf/2606.18248v3#page=2), Eqs. (6)–(7). [ref: huenupi2026]
- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2),
  Eqs. (10)–(11) and [Eqs. (23)–(24)](https://arxiv.org/html/2607.14891v2#S2.SS3). [ref: wang2026]
-/

open Complex Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.TwoField
open QFT.Wightman

/-!
## A. Two-field dynamics
-/

/-- A scalar mode as a function of z = −kτ. -/
abbrev Wave := ℝ → ℂ

/-- The adiabatic mode q and entropy mode σ obey the coupled equations with
p = q′ + ℓσ/z and v = σ′. In the physical system m and ℓ
are real. Complex parameters allow analytic continuations of the mode equations. -/
def Solves (m ℓ : ℂ) (q σ : Wave) : Prop :=
  ∃ p v : Wave, ∀ z : ℝ, 0 < z →
    HasDerivAt q (p z - ℓ / z * σ z) z ∧
    HasDerivAt p (2 / (z : ℂ) * p z - q z) z ∧
    HasDerivAt σ (v z) z ∧
    HasDerivAt v (2 / (z : ℂ) * v z - (1 + m / z^2) * σ z + ℓ / z * p z) z

/-!
## B. Exact external legs
-/

variable {ι : Type*} [Fintype ι]

/-- Bulk field u contracted against the late adiabatic amplitudes Q. -/
def external (u : ι → Wave) (Q : ι → ℂ) (z : ℝ) := modeSum (fun b => u b z) Q

/-- Contracting with a fixed boundary row preserves the full coupled equations.
No expansion in the mixing and no division by the mixing is needed. -/
lemma solves_external {m ℓ : ℂ} {q σ : ι → Wave}
    (h : ∀ b, Solves m ℓ (q b) (σ b)) (Q : ι → ℂ) :
    Solves m ℓ (external q Q) (external σ Q) := by
  choose p v hp using h
  refine ⟨external p Q, external v Q, ?_⟩
  intro z hz
  have contract (u : ι → Wave) (u' : ι → ℂ) (d : ∀ b, HasDerivAt (u b) (u' b) z) :
      HasDerivAt (external u Q) (modeSum u' Q) z :=
    HasDerivAt.fun_sum (A := fun b x => u b x * conj (Q b))
      (fun b _ => (d b).mul_const _)
  refine ⟨(contract q _ (fun b => (hp b z hz).1)).congr_deriv ?_,
    (contract p _ (fun b => (hp b z hz).2.1)).congr_deriv ?_,
    contract σ _ (fun b => (hp b z hz).2.2.1),
    (contract v _ (fun b => (hp b z hz).2.2.2)).congr_deriv ?_⟩ <;>
    simp only [external, modeSum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro b _ <;> ring

/-- The external q leg approaches the same power as a sum of absolute squares. -/
lemma external_tendsto_power {q : ι → Wave} {Q : ι → ℂ}
    (hq : ∀ b, Tendsto (q b) (𝓝[>] 0) (𝓝 (Q b))) :
    Tendsto (external q Q) (𝓝[>] 0) (𝓝 (↑(∑ b, normSq (Q b)) : ℂ)) := by
  rw [← modeSum_self]
  exact modeSum_tendsto (u := fun z b => q b z) (v := fun _ => Q) hq
    (fun _ => tendsto_const_nhds)

end Cosmology.Inflation.TwoField
