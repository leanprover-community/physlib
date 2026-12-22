/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Nathaneal Sajan
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Physlib.Mathematics.ForMathlib.LieProductFormula

/-!
# The exponential in a Banach algebra

The derivatives of the exponential and its one-parameter subgroups in groups of units.

## i. Overview

For an element `x` of a Banach algebra, `t ↦ exp (t • x)` is a curve of invertible elements which
passes through the identity with derivative `x`. Differentiating such curves and their products at
`t = 0` recovers powers, sums and commutators in the algebra. In this way the exponential connects
the algebra to its group of units, which is the basis of its use in Lie theory. A closed subgroup
of the units that contains a curve through the identity with derivative `x` contains every
`exp (t • x)`, and so also the one-parameter subgroups of sums, conjugates and commutators of such
elements.

## ii. Key results

- `iteratedDeriv_exp_smul_const` : the iterated derivatives of the exponential.
- `ContinuousLinearMap.iteratedDeriv_comp_exp_smul_const_zero` : moments as derivatives at `0`.
- `hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero` : the commutator as a derivative at `0`.
- `NormedSpace.expUnit` : the exponential as a unit.
- `ClosedSubgroup.expUnit_smul_mem_of_hasDerivAt` : a curve in a closed subgroup forces the
  one-parameter subgroup of its derivative into it.

## iii. Table of contents

- A. Iterated derivatives of the exponential
- B. Derivatives of products of exponentials
- C. The exponential as a unit
- D. Exponentials in a closed subgroup

## iv. References

* B. C. Hall, An Elementary Introduction to Groups and Representations, p. 40 (the Lie algebra of
  a matrix Lie group is closed under addition,
  https://arxiv.org/pdf/math-ph/0005032#page=46). [ref: hall2000elementary]

-/

@[expose] public section

section Derivatives

variable {𝕂 𝔸 F : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-!

## A. Iterated derivatives of the exponential

Each derivative of `t ↦ exp (t • x)` brings down a factor of `x`, so its derivatives at `0` are the
powers of `x`. Applying a continuous linear map `L` first gives the moments of `x` under `L`, just
as the derivatives of the moment generating function give the moments of a random variable.

-/

/-- The `n`-th derivative of `t ↦ exp (t • x)` is `exp (t • x) * x ^ n`. -/
lemma iteratedDeriv_exp_smul_const (x : 𝔸) (n : ℕ) (t : 𝕂) :
    iteratedDeriv n (fun u : 𝕂 ↦ NormedSpace.exp (u • x)) t = NormedSpace.exp (t • x) * x ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, ((hasDerivAt_exp_smul_const x t).mul_const _).deriv,
      pow_succ', mul_assoc]

namespace ContinuousLinearMap

/-- The `n`-th derivative of `t ↦ L (exp (t • x))` is `L (exp (t • x) * x ^ n)`. -/
lemma iteratedDeriv_comp_exp_smul_const (L : 𝔸 →L[𝕂] F) (x : 𝔸) (n : ℕ) (t : 𝕂) :
    iteratedDeriv n (fun u : 𝕂 ↦ L (NormedSpace.exp (u • x))) t =
      L (NormedSpace.exp (t • x) * x ^ n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    refine (L.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const x t).mul_const _)).deriv.trans ?_
    rw [pow_succ', ← mul_assoc]

/-- The `n`-th derivative at `0` of `t ↦ L (exp (t • x))` is the moment `L (x ^ n)`. -/
lemma iteratedDeriv_comp_exp_smul_const_zero (L : 𝔸 →L[𝕂] F) (x : 𝔸) (n : ℕ) :
    iteratedDeriv n (fun u : 𝕂 ↦ L (NormedSpace.exp (u • x))) 0 = L (x ^ n) := by
  rw [L.iteratedDeriv_comp_exp_smul_const, zero_smul, NormedSpace.exp_zero, one_mul]

end ContinuousLinearMap

/-!

## B. Derivatives of products of exponentials

The bracket of a Lie algebra arises from products of exponentials. To first order, conjugating `y`
by the exponential of `t • x` changes it by `t` times the commutator of `x` and `y`.

-/

/-- The derivative at `0` of `t ↦ exp (t • x) * y * exp (-(t • x))` is the commutator
`x * y - y * x`. -/
lemma hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero (x y : 𝔸) :
    HasDerivAt (fun t : 𝕂 ↦ NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)))
      (x * y - y * x) 0 := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_exp_smul_const x (0 : 𝕂)).mul_const y).fun_mul
    (hasDerivAt_exp_smul_const (-x) (0 : 𝕂))

end Derivatives

/-!

## C. The exponential as a unit

Every exponential is invertible, so it can be regarded as an element of the group of units. This
lets us ask directly whether it lies in a given subgroup, such as a closed group of matrices.

-/

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential `exp X` in a real Banach algebra as a unit, with inverse `exp (-X)`. -/
noncomputable def expUnit (X : 𝔸) : 𝔸ˣ :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  letI := invertibleExp X
  unitOfInvertible (exp X)

@[simp]
lemma val_expUnit (X : 𝔸) : (expUnit X : 𝔸) = exp X := rfl

@[simp]
lemma val_inv_expUnit (X : 𝔸) : (↑(expUnit X)⁻¹ : 𝔸) = exp (-X) := rfl

@[simp]
lemma expUnit_zero : expUnit (0 : 𝔸) = 1 := Units.ext (by simp)

/-- Conjugating `X` by a unit `g` conjugates `expUnit X` by `g`. -/
lemma expUnit_conj (g : 𝔸ˣ) (X : 𝔸) :
    expUnit ((g : 𝔸) * X * (↑g⁻¹ : 𝔸)) = g * expUnit X * g⁻¹ :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  Units.ext (exp_units_conj g X)

/-- The exponential is continuous as a map into the units. -/
lemma continuous_expUnit : Continuous (expUnit : 𝔸 → 𝔸ˣ) :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  Units.isOpenEmbedding_val.isInducing.continuous_iff.2 exp_continuous

end NormedSpace

/-!

## D. Exponentials in a closed subgroup

In a closed subgroup `G` of the units, a curve leaving the identity with derivative `X` already
forces the one-parameter subgroup of `X` into `G`. Sums and commutators follow, as derivatives of
products of exponentials.

-/

namespace ClosedSubgroup

open Filter Topology NormedSpace

/-- A closed subgroup of the units contains every unit that is a limit of its elements in the
  ring. -/
lemma mem_of_tendsto_val {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (G : ClosedSubgroup Rˣ) {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Rˣ} {a : Rˣ}
    (hu : ∀ᶠ i in l, u i ∈ G) (h : Tendsto (fun i => (u i : R)) l (𝓝 (a : R))) : a ∈ G :=
  G.isClosed'.mem_of_tendsto (Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.2 h) hu

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  (G : ClosedSubgroup 𝔸ˣ)

/-- A closed subgroup containing a curve through the identity with derivative `X` contains each
  `expUnit (t • X)`. -/
lemma expUnit_smul_mem_of_hasDerivAt {γ : ℝ → 𝔸ˣ} {X : 𝔸} (hγG : ∀ᶠ s in 𝓝 0, γ s ∈ G)
    (h1 : γ 0 = 1) (hγ : HasDerivAt (fun s => (γ s : 𝔸)) X 0) (t : ℝ) :
    expUnit (t • X) ∈ G := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * t) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const t
  refine G.mem_of_tendsto_val (u := fun n : ℕ => γ ((n : ℝ)⁻¹ * t) ^ n)
    ((hs.eventually hγG).mono fun n hn => pow_mem hn n) ?_
  simpa using tendsto_pow_of_hasDerivAt (by simp [h1]) hγ t

/-- The `X` whose one-parameter subgroups lie in a closed subgroup form a closed set. -/
lemma isClosed_setOfPred_expUnit_smul_mem : IsClosed {X : 𝔸 | ∀ t : ℝ, expUnit (t • X) ∈ G} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t =>
    G.isClosed'.preimage (continuous_expUnit.comp (continuous_const_smul t))

variable {G}

/-- If the one-parameter subgroups of `X` and `Y` lie in a closed subgroup, so does that of
  `X + Y`. -/
lemma expUnit_smul_add_mem {X Y : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (hY : ∀ t : ℝ, expUnit (t • Y) ∈ G) (t : ℝ) : expUnit (t • (X + Y)) ∈ G :=
  G.expUnit_smul_mem_of_hasDerivAt (γ := fun s => expUnit (s • X) * expUnit (s • Y))
    (.of_forall fun s => mul_mem (hX s) (hY s)) (by simp)
    (hasDerivAt_exp_smul_mul_exp_smul_zero X Y) t

/-- If the one-parameter subgroup of `X` lies in a closed subgroup, so does that of
  `g * X * g⁻¹` for `g` in the subgroup. -/
lemma expUnit_smul_conj_mem {g : 𝔸ˣ} (hg : g ∈ G) {X : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (t : ℝ) : expUnit (t • ((g : 𝔸) * X * (↑g⁻¹ : 𝔸))) ∈ G := by
  rw [← smul_mul_assoc, ← mul_smul_comm, expUnit_conj]
  exact mul_mem (mul_mem hg (hX t)) (inv_mem hg)

/-- If the one-parameter subgroups of `X` and `Y` lie in a closed subgroup, so does that of
  `X * Y - Y * X`. -/
lemma expUnit_smul_commutator_mem {X Y : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (hY : ∀ t : ℝ, expUnit (t • Y) ∈ G) (t : ℝ) : expUnit (t • (X * Y - Y * X)) ∈ G := by
  have hconj (s b : ℝ) : expUnit (b • (exp (s • X) * Y * exp (-(s • X)))) ∈ G :=
    expUnit_smul_conj_mem (hX s) hY b
  have hneg (b : ℝ) : expUnit (b • -Y) ∈ G := by simpa using hY (-b)
  refine G.isClosed_setOfPred_expUnit_smul_mem.mem_of_tendsto
    (hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero (𝕂 := ℝ) X Y).tendsto_slope_zero
    (.of_forall fun s b => ?_) t
  simpa [smul_smul, sub_eq_add_neg] using expUnit_smul_add_mem (hconj s) hneg (b * s⁻¹)

end ClosedSubgroup
