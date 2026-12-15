/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Diagram
public import PhyslibAlpha.QFT.InIn.Evaluation

/-!
# Diagonal scalar interactions as graded contour expansions

Recover the scalar diagram integral at each perturbative order and loop number.

## i. Overview

Normal ordering excludes self-contractions. In a diagonal scalar basis only
the species must match, while derivatives remain in the kernel labels.
The branch-independent real coefficients and both raw kernels are unchanged.

## ii. Key results

- `scalar_integrand` identifies the pointwise sums including Wick multiplicities.
- `scalar_order` identifies the two regulated integrals at any perturbative and loop order.

## iii. Table of contents

- A. Real interactions
- B. Equivalence of expansions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory QFT.Scalar
@[expose] public noncomputable section
namespace QFT.InIn

variable {n : ℕ}

/-!
## A. Real interactions
-/

/-- Diagonal, normal-ordered real scalar expansion. -/
def scalarExpansion : Expansion Field := .bosonic ⟨sameSpecies, false⟩

/-- Regard a real monomial as a branch-independent interaction. -/
def scalarVertex (V : Monomial) : Vertex Field := ⟨V.fields, fun _ t => V.coefficient t⟩

/-!
## B. Equivalence of expansions
-/

lemma scalar_product (R : Rules n) (G : Graph n) (b : Fin n → Branch) (t : Fin n → ℝ) :
    R.kernel.product (fun _ => false) G b t = lineProduct R G (Branch.isForward ∘ b) t := rfl

lemma scalar_integrand (ℓ : ℕ) (ext : List Field) (V : Fin n → Monomial) (R : Rules n)
    (b : Fin n → Branch) (t : Fin n → ℝ) :
    scalarExpansion.integrand ℓ ext (scalarVertex ∘ V) R.kernel b t =
      loopIntegrand ℓ ext V R (Branch.isForward ∘ b) t := by
  rw [scalarExpansion, Expansion.unsigned_integrand]
  simp only [Wick.PairingRule.select_normal, scalar_product, loopIntegrand, loopGraphs,
    Wick.loopGraphs, word, scalarVertex, Function.comp_apply, Branch.phase]

/-- Changing the branch index and using graded kernels preserves the full scalar integral. -/
lemma scalar_order {ι X : Type} [Fintype ι] [MeasurableSpace X] (ℓ : ℕ)
    (L : ι → Monomial) (ext : List Field) (R : X → Rules n) (μ : Measure X) (t : X → Fin n → ℝ) :
    scalarExpansion.order ℓ (scalarVertex ∘ L) ext (Rules.kernel ∘ R) μ t =
      loopOrder ℓ L ext R μ t := by
  unfold Expansion.order loopOrder
  congr 1
  refine Finset.sum_congr rfl fun choice _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) Branch.equivBool) _ _ fun b => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    scalar_integrand ℓ ext (L ∘ choice) (R x) b (t x))

end QFT.InIn
