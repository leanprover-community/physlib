/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.ScalarEvaluation
public import PhyslibAlpha.QFT.InIn.Convergence
public import PhyslibAlpha.QFT.Wick.Star

/-!
# A scalar contact vertex of arbitrary valence

Cancel the vertex factorial and evaluate the resulting contour integral.

## i. Overview

For a normal-ordered Lagrangian term c(t) φᵐ/m!, the m! assignments of
external momenta to identical slots cancel the factorial exactly. The
external field and the vertex field can carry different derivatives.
Only boundary contractions enter this tree.

## ii. Key results

- `power_integrand` evaluates the graph sum on either branch.
- `power_order` reduces the integral to a product of boundary legs.
- `HasRegulatedContact.power_limit` lifts the regulated value to the scalar expansion.

## iii. Table of contents

- A. Boundary contractions
- B. A single interaction
- C. Removal of a common regulator

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory Complex QFT.Scalar Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Boundary contractions
-/

/-- The external observation is later and on the forward branch. -/
def boundaryLeg (R : Rules 1) (f g : Field) (a : Branch) (t : ℝ) (i : ℕ) : ℂ :=
  if a.isForward then (R.boundary i f g t).lesser else (R.boundary i f g t).greater

lemma lineProduct_star (R : Rules 1) (m : ℕ) (f g : Field) (a : Branch) (t : ℝ) :
    lineProduct R (Wick.star m f g) (fun _ => a.isForward) (fun _ => t) =
      ∏ i ∈ Finset.range m, boundaryLeg R f g a t i := by
  rw [lineProduct, ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  congr 1
  apply List.ext_getElem (by simp [Wick.star])
  intro i hi hj
  simp only [Wick.star, List.getElem_mapIdx, List.getElem_map, edgeValue, edgeValue_boundary,
    boundaryLeg]
  cases a with
  | mk b => cases b <;> rfl

/-!
## B. A single interaction
-/

variable {f g : Field}

/-- The Wick multiplicity cancels the factorial before integrating. -/
lemma power_integrand (m : ℕ) (h : f.species = g.species) (c : ℝ → ℝ)
    (R : Rules 1) (a : Branch) (t : ℝ) :
    integrand (List.replicate m f) (fun _ => power m g c) R (fun _ => a.isForward) (fun _ => t) =
      a.phase * c t * ∏ i ∈ Finset.range m, boundaryLeg R f g a t i := by
  have hg : graphs (word (List.replicate m f) (fun _ : Fin 1 => power m g c)) =
      List.replicate m.factorial (Wick.star m f g) :=
    Wick.graphs_star sameSpecies m f g (by simp [sameSpecies, h]) (by simp [sameSpecies, h])
  unfold graphs at hg
  rw [integrand, loopIntegrand, hg, List.map_replicate, List.sum_replicate, lineProduct_star]
  simp only [Fin.prod_univ_one, power, ofReal_div, ofReal_natCast, nsmul_eq_mul, Branch.phase]
  have hn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The typed scalar expansion is the integral of the sum of the two
branch densities whenever each weighted product is integrable. -/
lemma power_order (m : ℕ) (h : f.species = g.species) (c : ℝ → ℝ) (R : Rules 1)
    (μ : Measure ℝ) (hi : ∀ a : Branch,
      Integrable (fun t => a.phase * c t * ∏ i ∈ Finset.range m, boundaryLeg R f g a t i) μ) :
    scalarExpansion.order 0 (fun _ : Unit => scalarVertex (power m g c)) (List.replicate m f)
        (fun _ => R) μ (fun t _ => t) =
      ∫ t, ∑ a : Branch, a.phase * c t * ∏ i ∈ Finset.range m, boundaryLeg R f g a t i ∂μ := by
  rw [Expansion.order_one, integral_finsetSum _ (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact (scalar_integrand 0 _ (fun _ => power m g c) R (fun _ => a) (fun _ => t)).trans
    (power_integrand m h c R a t)

/-!
## C. Removal of a common regulator
-/

/-- A real time profile times the unordered product, with coupling factored out. -/
def powerAmplitude (m : ℕ) (f g : Field) (w : ℝ → ℝ) (R : Rules 1) (t : ℝ) : ℂ :=
  w t * ∏ i ∈ Finset.range m, (R.boundary i f g t).greater

lemma power_branch (m : ℕ) (f g : Field) (κ : ℝ) (w : ℝ → ℝ)
    (R : Rules 1) (a : Branch) (t : ℝ)
    (hc : ∀ i < m, (R.boundary i f g t).lesser = conj (R.boundary i f g t).greater) :
    a.phase * (↑(-κ * w t) : ℂ) * (∏ i ∈ Finset.range m, boundaryLeg R f g a t i) =
      contactBranch κ (powerAmplitude m f g w R) a.isForward t := by
  rcases a with ⟨b⟩
  cases b
  · simp [Branch.phase, contactBranch, boundaryLeg, powerAmplitude, mul_assoc]
  · have he := Finset.prod_congr (rfl : Finset.range m = Finset.range m)
      (fun i hi => hc i (Finset.mem_range.mp hi))
    simp [Branch.phase, contactBranch, boundaryLeg, powerAmplitude, he, mul_assoc]

/-- A regulated contact value lifts to the expansion of the signed density
−κ w(t) φᵐ/m!. Integrability is used only before removing the regulator. -/
lemma HasRegulatedContact.power_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : Measure ℝ} {κ : ℝ} {z : ℂ} {w : ι → ℝ → ℝ}
    {m : ℕ} {R : Rules 1} (h : f.species = g.species)
    (hc : ∀ t i, i < m → (R.boundary i f g t).lesser = conj (R.boundary i f g t).greater)
    (hv : HasRegulatedContact μ κ (fun j => powerAmplitude m f g (w j) R) l z) :
    Tendsto (fun j => scalarExpansion.order 0
      (fun _ : Unit => scalarVertex (power m g (fun t => -κ * w j t))) (List.replicate m f)
      (fun _ => R) μ (fun t _ => t)) l (𝓝 z) := by
  refine hv.tendsto_combined.congr' ?_
  filter_upwards [hv.integrable] with j hj
  symm
  rw [power_order m h]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact Fintype.sum_equiv Branch.equivBool _ _ fun a => power_branch m f g κ (w j) R a t (hc t)
  · intro a
    simp_rw [fun t => power_branch m f g κ (w j) R a t (hc t)]
    exact hj _

end QFT.InIn
