/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Exchange
public import PhyslibAlpha.QFT.InIn.Transfer

/-!
# Time integrals on a finite contour

## i. Overview

On a finite window, two bounded measurable Wightman functions suffice for
all four branch assignments. The ordered kernel can jump on the diagonal.
The same estimates work with finite regulator measures, even with atoms,
because the time prescription specifies the value at a tie.

## ii. Key results

- `Regular.scalarLine` inserts physical time ordering.
- `regular_mixed` allows an integrated leg to enter a second vertex.
- `exchange_integrable` and `star_integrable` supply the Fubini hypotheses
  of `Contour.exchange_eq_attach` and `Contour.star_eq_prod_mixed`.

## iii. Table of contents

- A. Bounds local to a window
- B. Ordered and mixed propagators
- C. Joint integrals

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166),
  Eqs. (74) and (96)–(100). [ref: chen2017]
-/

open MeasureTheory Set
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn.Contour.TimeWindow

/-!
## A. Bounds local to a window
-/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {s : Set X} {t : Set Y} {f g : X → ℂ}

/-- Measurable with a uniform bound on the window. A representative lets
the same kernel be pulled back along projections, including fixed-time slices. -/
structure Regular (s : Set X) (f : X → ℂ) : Prop where
  representative : ∃ F, Measurable F ∧ EqOn f F s
  bound : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C

namespace Regular

/-- Compact cutoffs allow endpoint singularities outside the window. -/
lemma of_continuousOn [TopologicalSpace X] [OpensMeasurableSpace X]
    [T2Space X] (hs : IsCompact s) (hf : ContinuousOn f s) : Regular s f := by
  classical
  refine ⟨⟨_, hf.measurable_piecewise (continuousOn_const (c := 0)) hs.measurableSet, ?_⟩,
    hs.exists_bound_of_continuousOn hf⟩
  intro x hx
  simp [hx]

lemma const (c : ℂ) : Regular s (fun _ => c) :=
  ⟨⟨_, measurable_const, fun _ _ => rfl⟩, ‖c‖, fun _ _ => le_rfl⟩

lemma comp (hf : Regular s f) {u : Y → X} (hu : Measurable u) (ht : MapsTo u t s) :
    Regular t (fun y => f (u y)) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  exact ⟨⟨_, hF.comp hu, fun _ hy => e (ht hy)⟩, C, fun y hy => hC _ (ht hy)⟩

lemma mul (hf : Regular s f) (hg : Regular s g) : Regular s (fun x => f x * g x) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  obtain ⟨⟨G, hG, d⟩, D, hD⟩ := hg
  refine ⟨⟨_, hF.mul hG, fun x hx => congrArg₂ (· * ·) (e hx) (d hx)⟩, C * D, ?_⟩
  intro x hx
  rw [norm_mul]
  exact mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) ((norm_nonneg _).trans (hC x hx))

lemma add (hf : Regular s f) (hg : Regular s g) : Regular s (fun x => f x + g x) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  obtain ⟨⟨G, hG, d⟩, D, hD⟩ := hg
  exact ⟨⟨_, hF.add hG, fun x hx => congrArg₂ (· + ·) (e hx) (d hx)⟩, C + D,
    fun x hx => (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

lemma conjugate (hf : Regular s f) : Regular s (fun x => conj (f x)) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  exact ⟨⟨_, Complex.continuous_conj.measurable.comp hF,
    fun _ hx => congrArg _ (e hx)⟩, C, fun x hx => by simpa using hC x hx⟩

lemma ite {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    (hf : Regular s f) (hg : Regular s g) :
    Regular s (fun x => if p x then f x else g x) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  obtain ⟨⟨G, hG, d⟩, D, hD⟩ := hg
  refine ⟨⟨fun x => if p x then F x else G x, Measurable.ite hp hF hG, ?_⟩, max C D, ?_⟩
  · intro x hx
    simp only [e hx, d hx]
  intro x hx
  split
  · exact le_max_of_le_left (hC x hx)
  · exact le_max_of_le_right (hD x hx)

lemma prod {ι : Type*} {F : ι → X → ℂ} (u : Finset ι) (h : ∀ i, Regular s (F i)) :
    Regular s (fun x => ∏ i ∈ u, F i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (const (s := s) 1)
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma integrable {μ : Measure X} [IsFiniteMeasure μ] (hf : Regular s f)
    (hs : ∀ᵐ x ∂μ, x ∈ s) : Integrable f μ := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hf
  apply (integrable_const C).mono' (hF.aestronglyMeasurable.congr _)
  · exact hs.mono hC
  exact hs.mono fun _ hx => (e hx).symm

/-- Partial integration preserves a bound independent of the open time. -/
lemma integral {ν : Measure Y} [IsFiniteMeasure ν] {k : X → Y → ℂ}
    (hk : Regular (s ×ˢ t) (Function.uncurry k)) (ht : ∀ᵐ y ∂ν, y ∈ t) :
    Regular s (fun x => ∫ y, k x y ∂ν) := by
  obtain ⟨⟨F, hF, e⟩, C, hC⟩ := hk
  refine ⟨⟨fun x => ∫ y, F (x,y) ∂ν, ?_, ?_⟩, C * ν.real univ, ?_⟩
  · exact (StronglyMeasurable.integral_prod_right (f := fun x y => F (x,y))
      hF.stronglyMeasurable).measurable
  · intro x hx
    exact integral_congr_ae (ht.mono fun y hy => e (show (x,y) ∈ s ×ˢ t from ⟨hx, hy⟩))
  intro x hx
  exact norm_integral_le_of_norm_le_const (ht.mono fun y hy => hC (x,y) ⟨hx, hy⟩)

/-!
## B. Ordered and mixed propagators
-/

/-- The measurable ordering region may use either sign of conformal time. -/
lemma scalarLine {S : Set (ℝ × ℝ)} {P : ℝ → ℝ → Pair} {o : ℝ → ℝ → TimeOrder}
    (hg : Regular S (fun p => (P p.1 p.2).greater))
    (hl : Regular S (fun p => (P p.1 p.2).lesser))
    (ho : MeasurableSet {p : ℝ × ℝ | (o p.1 p.2).firstLater = true}) (a b : Branch) :
    Regular S (Function.uncurry (Contour.scalarLine o P a b)) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a <;> cases b
  · exact ite ho hl hg
  · exact hg
  · exact hl
  · exact ite ho hg hl

end Regular

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {S T : Set ℝ} {U V : Center} {D : Line}

/-- A mixed propagator can serve as a bounded measurable vertex factor. -/
lemma regular_mixed (ht : ∀ᵐ y ∂ν, y ∈ T) (a : Branch)
    (h : ∀ b, Regular (S ×ˢ T) (Function.uncurry (D a b))) :
    Regular S (mixed ν D a) := by
  have hi (b : Branch) : Regular S (fun x => ∫ y, b.phase * D a b x y ∂ν) :=
    Regular.integral (k := fun x y => b.phase * D a b x y)
      ((Regular.const _).mul (h b)) ht
  unfold mixed
  simp only [Branch.sum_eq]
  exact (hi .forward).add (hi .backward)

/-!
## C. Joint integrals
-/

omit [IsFiniteMeasure μ] in
lemma prod_mem (hs : ∀ᵐ x ∂μ, x ∈ S) {ρ : Measure X} (ht : ∀ᵐ y ∂ρ, y ∈ s) :
    ∀ᵐ p ∂μ.prod ρ, p ∈ S ×ˢ s := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae ht] with p hp hq
  exact ⟨hp, hq⟩

/-- Absolute integrability of a branch assignment for exchange. -/
lemma exchange_integrable (hs : ∀ᵐ x ∂μ, x ∈ S) (ht : ∀ᵐ y ∂ν, y ∈ T)
    (a b : Branch) (hu : Regular S (U a)) (hv : Regular T (V b))
    (hd : Regular (S ×ˢ T) (Function.uncurry (D a b))) :
    Integrable (exchangeTerm U V D a b) (μ.prod ν) := by
  have h₁ := hu.comp measurable_fst (t := S ×ˢ T) (fun _ hp => hp.1)
  have h₂ := hv.comp measurable_snd (t := S ×ˢ T) (fun _ hp => hp.2)
  exact (((Regular.const b.phase).mul h₂).mul
    ((Regular.const a.phase).mul (h₁.mul hd))).integrable (prod_mem hs ht)

/-- Absolute integrability for any finite number of independent ordered legs. -/
lemma star_integrable {n : ℕ} {ρ : Fin n → Measure ℝ} [∀ i, IsFiniteMeasure (ρ i)]
    {W : Fin n → Set ℝ} {K : Fin n → Line}
    (hs : ∀ᵐ x ∂μ, x ∈ S) (hw : ∀ i, ∀ᵐ y ∂ρ i, y ∈ W i)
    (a : Branch) (b : Fin n → Branch) (hv : Regular S (V a))
    (hk : ∀ i, Regular (S ×ˢ W i) (Function.uncurry (K i a (b i)))) :
    Integrable (starIntegrand V K a b) (μ.prod (Measure.pi ρ)) := by
  let L := {y : Fin n → ℝ | ∀ i, y i ∈ W i}
  have hL : ∀ᵐ y ∂Measure.pi ρ, y ∈ L :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval ρ i).ae (hw i)
  have hc := hv.comp measurable_fst (t := S ×ˢ L) (fun _ hp => hp.1)
  have he (i : Fin n) := (hk i).comp
    (measurable_fst.prodMk (measurable_snd.eval (a := i))) (t := S ×ˢ L)
    (fun _ hp => ⟨hp.1, hp.2 i⟩)
  exact (((Regular.const a.phase).mul hc).mul (Regular.prod Finset.univ
    (fun i => (Regular.const (b i).phase).mul (he i)))).integrable (prod_mem hs hL)

end QFT.InIn.Contour.TimeWindow
