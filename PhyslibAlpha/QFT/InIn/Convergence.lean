/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Contact

/-!
# Convergence of contact diagrams

Separate absolute convergence, cancellation between branches and regulator removal.

## i. Overview

In the bulk-to-boundary convention of `contactSum`, a common real tail cancels
pointwise. Thus the sum of the densities can be integrable even when each
branch diverges. A regulated value also records the family and limiting filter.

## ii. Key results

- `HasSeparateContact.combined` interchanges the branch sum and the integral.
- `HasCombinedContact.regulated` identifies the limit under imaginary-part domination.

## iii. Table of contents

- A. Separate and combined integrals
- B. Regulator removal

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Separate and combined integrals
-/

/-- One branch including the Hamiltonian coupling and orientation. -/
def contactBranch (g : ℝ) (F : ℝ → ℂ) (a : Bool) (t : ℝ) : ℂ :=
  phase a * (-(g : ℂ)) * (if a then conj (F t) else F t)

/-- Sum before integration, at one common time. -/
def contactDensity (g : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ a : Bool, contactBranch g F a t

/-- Both weighted branches have Bochner integrals whose sum is z. -/
structure HasSeparateContact (μ : Measure ℝ) (g : ℝ) (F : ℝ → ℂ) (z : ℂ) : Prop where
  integrable : ∀ a, Integrable (contactBranch g F a) μ
  value : contactSum μ g F = z

/-- Only the pointwise sum needs to be integrable. -/
structure HasCombinedContact (μ : Measure ℝ) (g : ℝ) (F : ℝ → ℂ) (z : ℂ) : Prop where
  integrable : Integrable (contactDensity g F) μ
  value : (∫ t, contactDensity g F t ∂μ) = z

variable {μ : Measure ℝ} {g : ℝ} {F : ℝ → ℂ} {z : ℂ}

lemma HasSeparateContact.of_integrable (g : ℝ) (h : Integrable F μ) :
    HasSeparateContact μ g F (contactSum μ g F) := by
  refine ⟨fun a => ?_, rfl⟩
  cases a
  · exact h.const_mul _
  · exact (conjCLE.toContinuousLinearMap.integrable_comp h).const_mul _

/-- A nonzero coupling lets us recover integrability of the original amplitude. -/
lemma HasSeparateContact.integrable_input (h : HasSeparateContact μ g F z) (hg : g ≠ 0) :
    Integrable F μ :=
  (integrable_const_mul_iff (c := phase false * (-(g : ℂ))) (by simp [phase, hg]) F).mp
    (h.integrable false)

lemma HasSeparateContact.combined (h : HasSeparateContact μ g F z) :
    HasCombinedContact μ g F z := by
  have hi := fun a (_ : a ∈ (Finset.univ : Finset Bool)) => h.integrable a
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans h.value⟩

lemma contactDensity_eq (g : ℝ) (F : ℝ → ℂ) (t : ℝ) :
    contactDensity g F t = ↑(-2 * g * (F t).im) := by
  apply Complex.ext <;> simp [contactDensity, contactBranch, phase]; ring

/-- For nonzero coupling, convergence after summation requires an integrable
imaginary part. -/
lemma HasCombinedContact.integrable_im (h : HasCombinedContact μ g F z) (hg : g ≠ 0) :
    Integrable (fun t => (F t).im) μ := by
  have hr : Integrable (fun t => (contactDensity g F t).re) μ := h.integrable.re
  simp_rw [contactDensity_eq, ofReal_re] at hr
  exact (integrable_const_mul_iff (c := -2 * g) (by simp [hg]) _).mp hr

lemma HasCombinedContact.eq_im (h : HasCombinedContact μ g F z) :
    z = ofReal (-2 * g * ∫ t, (F t).im ∂μ) := by
  simp only [← h.value, contactDensity_eq, integral_complex_ofReal, integral_const_mul]

/-- The surviving imaginary part suffices to evaluate the combined integral. -/
lemma HasCombinedContact.of_im (g : ℝ) (hi : Integrable (fun t => (F t).im) μ) :
    HasCombinedContact μ g F (ofReal (-2 * g * ∫ t, (F t).im ∂μ)) := by
  constructor
  · rw [funext (contactDensity_eq g F)]
    exact (hi.const_mul (-2 * g)).ofReal
  · simp_rw [contactDensity_eq]
    rw [integral_complex_ofReal, integral_const_mul]

/-!
## B. Regulator removal
-/

/-- At sufficiently late indices both branches are integrable. Their sum tends
to z along the specified nontrivial filter. -/
structure HasRegulatedContact {ι : Type*} (μ : Measure ℝ) (g : ℝ) (R : ι → ℝ → ℂ)
    (l : Filter ι) [l.NeBot] (z : ℂ) : Prop where
  integrable : ∀ᶠ i in l, ∀ a, Integrable (contactBranch g (R i) a) μ
  limit : Tendsto (fun i => contactSum μ g (R i)) l (𝓝 z)

variable {ι : Type*} {R : ι → ℝ → ℂ} {l : Filter ι} [l.NeBot]

lemma HasRegulatedContact.unique {w : ℂ} (h : HasRegulatedContact μ g R l z)
    (h' : HasRegulatedContact μ g R l w) : z = w :=
  tendsto_nhds_unique h.limit h'.limit

/-- The same limit is obtained by combining branches at each regulator. -/
lemma HasRegulatedContact.tendsto_combined (h : HasRegulatedContact μ g R l z) :
    Tendsto (fun i => ∫ t, contactDensity g (R i) t ∂μ) l (𝓝 z) := by
  refine h.limit.congr' ?_
  filter_upwards [h.integrable] with i hi
  exact (HasSeparateContact.combined ⟨hi, rfl⟩).value.symm

/-- Apply the positive-branch convergence theorem with reversed coupling to
match the bulk-to-boundary sign. Only the imaginary parts need a majorant. -/
lemma HasCombinedContact.regulated [l.IsCountablyGenerated] (h : HasCombinedContact μ g F z)
    (hi : ∀ᶠ i in l, Integrable (R i) μ) {B : ℝ → ℝ}
    (hb : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖(R i t).im‖ ≤ B t) (hB : Integrable B μ)
    (hl : ∀ᵐ t ∂μ, Tendsto (fun i => (R i t).im) l (𝓝 (F t).im)) :
    HasRegulatedContact μ g R l z := by
  refine ⟨hi.mono fun _ hi' => (HasSeparateContact.of_integrable g hi').integrable, ?_⟩
  rw [h.eq_im, neg_mul, ← mul_neg]
  refine (contactPlus_tendsto μ (-g) R _ B hi hb hB hl).congr' ?_
  filter_upwards with i
  rw [(contactPlus_eq μ (-g) (R i)).2, contactSum_eq, mul_neg, ← neg_mul 2 g]

end QFT.InIn
