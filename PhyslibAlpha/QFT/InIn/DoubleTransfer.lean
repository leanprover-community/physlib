/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Diagram
public import PhyslibAlpha.QFT.InIn.Exchange

/-!
# Two quadratic transfers in the scalar power spectrum

Reduce a two-species exchange graph to integrals of mixed propagators.

## i. Overview

The observed and exchanged fields belong to distinct species. Both quadratic
insertions have the same coupling and derivative labels. The two external
assignments may require different internal momentum routings.

## ii. Key results

- `DoubleTransfer.terms` computes the two integrand terms by Wick contraction.
- `DoubleTransfer.treeOrder_eq_attach` reduces the regulated second order to two dressed legs.

## iii. Table of contents

- A. Two-species interaction
- B. Integrated power spectrum

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory QFT.Scalar
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Two-species interaction
-/

/-- Derivative labels and signed Lagrangian coefficient of a quadratic transfer. -/
structure DoubleTransfer where
  /-- Species of both external observables. -/
  visible : ℕ
  /-- Species of the exchanged field. -/
  exchanged : ℕ
  /-- A mixed free contraction is excluded in the diagonal basis. -/
  distinct : visible ≠ exchanged
  /-- Derivatives on each external observable. -/
  observed : ℕ
  /-- Derivatives on the observed species at each vertex. -/
  localOrder : ℕ
  /-- Derivatives on the exchanged species at each vertex. -/
  internalOrder : ℕ
  /-- Time-dependent coupling, including the volume factor. -/
  coupling : ℝ → ℝ

namespace DoubleTransfer

variable (T : DoubleTransfer) (R : Rules 2)

/-- The two observed modes carry separate momentum labels. -/
def external : List Field :=
  [⟨T.visible, T.observed⟩, ⟨T.visible, T.observed⟩]

/-- One insertion of the mixing interaction. -/
def vertex : Monomial :=
  ⟨[⟨T.visible, T.localOrder⟩, ⟨T.exchanged, T.internalOrder⟩], T.coupling⟩

/-- Graph with external legs 0 and 1 attached to vertices i and j. -/
def assignment (i j : Fin 2) : Graph 2 :=
  [.boundary 0 i ⟨T.visible, T.observed⟩ ⟨T.visible, T.localOrder⟩,
   .boundary 1 j ⟨T.visible, T.observed⟩ ⟨T.visible, T.localOrder⟩,
   .bulk 0 1 ⟨T.exchanged, T.internalOrder⟩ ⟨T.exchanged, T.internalOrder⟩]

/-- Positions 3 and 5 carry the exchanged field. -/
private def isInternal (i : Fin 6) : Bool := decide (i = 3 ∨ i = 5)

/-- Positions 0 and 1 are external, then come two fields at each vertex. -/
private def allowed (i j : Fin 6) : Bool :=
  decide (i.val / 2 ≠ j.val / 2) && decide (isInternal i = isInternal j)

private lemma compatible_eq :
    QFT.Wick.compatible sameSpecies (word T.external (fun _ : Fin 2 => T.vertex)) = allowed := by
  let w := word T.external (fun _ : Fin 2 => T.vertex)
  have species (i : Fin 6) :
      (w.get i).field.species = if isInternal i then T.exchanged else T.visible := by
    fin_cases i <;> rfl
  refine funext fun (i : Fin 6) => funext fun (j : Fin 6) => ?_
  unfold QFT.Wick.compatible sameSpecies allowed
  rw [species, species]
  congr 1
  · fin_cases i <;> fin_cases j <;> rfl
  · cases isInternal i <;> cases isInternal j <;> simp [T.distinct, T.distinct.symm]

private lemma pairings_eq :
    QFT.Wick.pairings allowed =
      [![2, 4, 0, 5, 1, 3], ![4, 2, 1, 5, 0, 3]] := by
  decide +kernel

/-- Wick pairing fixes the internal edge and leaves two assignments of external legs. -/
lemma graphs_eq : graphs (word T.external (fun _ : Fin 2 => T.vertex)) =
    [T.assignment 0 1, T.assignment 1 0] := by
  rw [graphs_eq_map_filter]
  let w := word T.external (fun _ : Fin 2 => T.vertex)
  let build := fun ps : List (Fin 6 → Fin 6) =>
    (ps.filter (QFT.Wick.atLoopOrder 0 w)).map (QFT.Wick.graph w)
  rw [T.compatible_eq]
  exact (congrArg build pairings_eq).trans rfl

/-- External contraction including the coupling at the attached vertex. -/
def leg (i : ℕ) : Contour.Center := fun a x =>
  T.coupling x * contourPropagator false .second a .forward
    (R.boundary i ⟨T.visible, T.observed⟩ ⟨T.visible, T.localOrder⟩ x)

/-- Internal scalar line routed according to the assignment of external legs. -/
def line (i j : Fin 2) : Contour.Line :=
  Contour.scalarLine (fun x y => .ofTimes (R.time x) (R.time y))
    (R.bulk (T.assignment i j) 2 0 1 ⟨T.exchanged, T.internalOrder⟩ ⟨T.exchanged, T.internalOrder⟩)

/-- Both assignments contribute at fixed branches and times. -/
lemma terms (a b : Branch) (p : ℝ × ℝ) :
    integrand T.external (fun _ => T.vertex) R ![a.isForward,b.isForward] ![p.1,p.2] =
      Contour.exchangeTerm (T.leg R 0) (T.leg R 1) (T.line R 0 1) a b p +
      Contour.exchangeTerm (T.leg R 1) (T.leg R 0) (T.line R 1 0) a b p := by
  have h := T.graphs_eq
  unfold graphs at h
  rw [integrand, loopIntegrand, h]
  simp [Fin.prod_univ_two, lineProduct, assignment, edgeValue, vertex, leg, line,
    Contour.exchangeTerm, Contour.scalarLine, contourPropagator_boson, TimeOrder.ofTimes,
    TimeOrder.second, Branch.phase, Branch.forward]
  ring

/-!
## B. Integrated power spectrum
-/

/-- Integrate each assignment over independent vertex times. The factor 1/2
comes from the perturbative expansion. No symmetry of the measures is required. -/
lemma treeOrder_eq_attach (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (hi : ∀ a b, Integrable
      (Contour.exchangeTerm (T.leg R 0) (T.leg R 1) (T.line R 0 1) a b) (μ.prod ν))
    (hj : ∀ a b, Integrable
      (Contour.exchangeTerm (T.leg R 1) (T.leg R 0) (T.line R 1 0) a b) (μ.prod ν)) :
    treeOrder (fun _ : Unit => T.vertex) T.external R (μ.prod ν) (fun p => ![p.1,p.2]) =
    (2 : ℂ)⁻¹ * ((∑ b : Branch, ∫ y, b.phase * T.leg R 1 b y *
        Contour.attach μ (T.leg R 0) (T.line R 0 1) b y ∂ν) +
      ∑ b : Branch, ∫ y, b.phase * T.leg R 0 b y *
        Contour.attach μ (T.leg R 1) (T.line R 1 0) b y ∂ν) := by
  rw [treeOrder_two, ← Contour.exchange_eq_attach _ _ _ _ _ hi,
    ← Contour.exchange_eq_attach _ _ _ _ _ hj, Finset.sum_comm]
  simp_rw [fun a b => T.terms R ⟨a⟩ ⟨b⟩, integral_add (hi _ _) (hj _ _), Finset.sum_add_distrib]
  simp only [Contour.exchange, Branch.sum_eq, Fintype.sum_bool]
  rfl

end DoubleTransfer
end QFT.InIn
