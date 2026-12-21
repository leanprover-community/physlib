/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Andrea Palessandro, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Physlib.Mathematics.ForMathlib.LinearLieAlgebra
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
/-!
# The Lie algebra of a global gauge group

The infinitesimal generators of a global gauge group.

## i. Overview

Infinitesimal gauge transformations are described by the Lie algebra of the global gauge group
`G`, which consists of the matrices `X` whose one-parameter subgroups lie in `G`. It is the
general construction `ClosedSubgroup.linearLieAlgebra` for a closed group of invertible matrices.
Gauge potentials take their values in this Lie algebra, as do the right logarithmic derivatives of
gauge transformations.

## ii. Key results

- `GlobalGaugeGroup.lieAlgebra` : the Lie algebra of a global gauge group.
- `GlobalGaugeGroup.mem_lieAlgebra_iff` : membership through one-parameter subgroups.
- `GlobalGaugeGroup.conj_mem_lieAlgebra` : conjugation by the group preserves the Lie algebra.
- `GlobalGaugeGroup.fderiv_mul_inv_mem_lieAlgebra` : the right logarithmic derivative of a map
  into the group lies in the Lie algebra.
- `GlobalGaugeGroup.star_eq_neg_of_mem_lieAlgebra` : the generators of a unitary group are
  anti-Hermitian.

## iii. Table of contents

- A. The Lie algebra
- B. The commutator and conjugation
- C. Derivatives of maps into the group
- D. Generators of unitary groups

## iv. References

* None.

-/

@[expose] public section

open Matrix NormedSpace Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ] (G : GlobalGaugeGroup κ)

/-!

## A. The Lie algebra

For a group defined by matrix equations, such as `SU(n)`, it is enough to check that each
exponential satisfies the equations, since its inverse is again an exponential.

-/

/-- The Lie algebra of a global gauge group, the matrices whose one-parameter subgroups lie in
  the group. -/
noncomputable def lieAlgebra : LieSubalgebra ℝ (Matrix κ κ ℂ) :=
  open scoped Matrix.Norms.Operator in ClosedSubgroup.linearLieAlgebra G

variable {G}

/-- A matrix `X` lies in the Lie algebra exactly when every `exp (t • X)` is a group element. -/
lemma mem_lieAlgebra_iff {X : Matrix κ κ ℂ} :
    X ∈ G.lieAlgebra ↔ ∀ t : ℝ, ∃ g ∈ G.toSubgroup, (g : Matrix κ κ ℂ) = exp (t • X) :=
  open scoped Matrix.Norms.Operator in
  ClosedSubgroup.mem_linearLieAlgebra_iff.trans <| forall_congr' fun t =>
    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨g, hg, h⟩ => (Units.ext h : g = expUnit (t • X)) ▸ hg⟩

/-- An invertible matrix equal to `exp (t • X)`, with `X` in the Lie algebra, lies in the group. -/
lemma mem_toSubgroup_of_mem_lieAlgebra {X : Matrix κ κ ℂ} (hX : X ∈ G.lieAlgebra) {t : ℝ}
    {g : GeneralLinearGroup κ ℂ} (hg : (g : Matrix κ κ ℂ) = exp (t • X)) : g ∈ G.toSubgroup := by
  obtain ⟨g', hg', h⟩ := mem_lieAlgebra_iff.1 hX t
  exact Units.ext (hg.trans h.symm) ▸ hg'

/-- For the group of a closed submonoid `S`, a matrix `X` lies in the Lie algebra exactly when
  every `exp (t • X)` lies in `S`. -/
lemma mem_lieAlgebra_ofSubmonoid_iff {S : Submonoid (Matrix κ κ ℂ)}
    {hS : IsClosed (S : Set (Matrix κ κ ℂ))} {X : Matrix κ κ ℂ} :
    X ∈ (ofSubmonoid S hS).lieAlgebra ↔ ∀ t : ℝ, exp (t • X) ∈ S := by
  open scoped Matrix.Norms.Operator in
  refine ClosedSubgroup.mem_linearLieAlgebra_iff.trans
    ⟨fun h t => (mem_ofSubmonoid_iff.1 (h t)).1, fun h t => mem_ofSubmonoid_iff.2 ⟨h t, ?_⟩⟩
  rw [val_inv_expUnit, ← neg_smul]
  exact h (-t)

/-!

## B. The commutator and conjugation

The bracket of two generators is their commutator, which measures how far the gauge
transformations they generate fail to commute. Conjugation by an element of the group, the
adjoint action, maps the Lie algebra to itself.

-/

/-- The Lie bracket on the Lie algebra is the matrix commutator. -/
lemma lieAlgebra_coe_bracket (X Y : G.lieAlgebra) :
    ((⁅X, Y⁆ : G.lieAlgebra) : Matrix κ κ ℂ) = (X : Matrix κ κ ℂ) * Y - Y * X := rfl

/-- The commutator of two elements of the Lie algebra lies in the Lie algebra. -/
lemma commutator_mem_lieAlgebra {X Y : Matrix κ κ ℂ} (hX : X ∈ G.lieAlgebra)
    (hY : Y ∈ G.lieAlgebra) : X * Y - Y * X ∈ G.lieAlgebra :=
  G.lieAlgebra.lie_mem hX hY

/-- Conjugation by an element of the group preserves the Lie algebra. -/
lemma conj_mem_lieAlgebra {g : GeneralLinearGroup κ ℂ} (hg : g ∈ G.toSubgroup)
    {X : Matrix κ κ ℂ} (hX : X ∈ G.lieAlgebra) :
    (g : Matrix κ κ ℂ) * X * (↑g⁻¹ : Matrix κ κ ℂ) ∈ G.lieAlgebra :=
  open scoped Matrix.Norms.Operator in ClosedSubgroup.conj_mem_linearLieAlgebra hg hX

/-!

## C. Derivatives of maps into the group

Along a direction `v`, the rate at which a gauge transformation `U` changes, measured relative to
its current value, is the right logarithmic derivative `(∂ᵥ U) U⁻¹`. A short step along `v`
multiplies `U` on the left by an element of the group close to the identity, so this rate lies in
the Lie algebra. A gauge potential transformed by `U` is conjugated by `U` and then shifted by
minus this derivative.

-/

/-- The derivative at `0` of a curve through the identity in the group lies in the Lie
  algebra. -/
lemma mem_lieAlgebra_of_hasDerivAt {γ : ℝ → GeneralLinearGroup κ ℂ} {X : Matrix κ κ ℂ}
    (hγG : ∀ᶠ s in 𝓝 0, γ s ∈ G.toSubgroup) (h1 : γ 0 = 1)
    (hγ : HasDerivAt (fun s => (γ s : Matrix κ κ ℂ)) X 0) : X ∈ G.lieAlgebra :=
  open scoped Matrix.Norms.Operator in ClosedSubgroup.mem_linearLieAlgebra_of_hasDerivAt hγG h1 hγ

/-- The right logarithmic derivative of a map into the group lies in the Lie algebra. -/
lemma fderiv_mul_inv_mem_lieAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → G.toSubgroup} {x : E}
    (hU : DifferentiableAt ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x) (v : E) :
    fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v * (↑(U x).1⁻¹ : Matrix κ κ ℂ) ∈
      G.lieAlgebra := by
  refine mem_lieAlgebra_of_hasDerivAt (γ := fun s : ℝ => (U (x + s • v)).1 * (U x).1⁻¹)
    (.of_forall fun s => mul_mem (U _).2 (inv_mem (U x).2)) (by simp) ?_
  open scoped Matrix.Norms.Operator in
  exact HasDerivAt.mul_const (HasFDerivAt.hasLineDerivAt hU.hasFDerivAt v) _

/-!

## D. Generators of unitary groups

Physicists usually describe the generators of a unitary group by Hermitian matrices. In the
convention used here the generators `X` are anti-Hermitian, and the corresponding Hermitian
matrices are `-Complex.I • X`.

-/

variable (G) in
/-- The elements of the Lie algebra of a group of unitary matrices are anti-Hermitian. -/
lemma star_eq_neg_of_mem_lieAlgebra (hG : ∀ g ∈ G.toSubgroup, star (g : Matrix κ κ ℂ) * g = 1)
    {X : Matrix κ κ ℂ} (hX : X ∈ G.lieAlgebra) : star X = -X := by
  open scoped Matrix.Norms.Operator in
  have key (t : ℝ) : exp (t • star X) = exp (t • -X) := by
    obtain ⟨g, hg, hgX⟩ := mem_lieAlgebra_iff.1 hX t
    have h1 : exp (t • star X) * exp (t • X) = 1 := by
      have := hG g hg
      rwa [hgX, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← star_eq_conjTranspose,
        star_smul, star_trivial] at this
    have h2 : exp (t • X) * exp (t • -X) = 1 := by
      rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    exact left_inv_eq_right_inv h1 h2
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (star X) 0).congr_of_eventuallyEq
    (.of_forall fun t => (key t).symm)
  simpa using h1.unique (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0)

end GlobalGaugeGroup
