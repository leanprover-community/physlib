/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.SpaceTime.LorentzAction
public import Physlib.Relativity.Tensors.RealTensor.CoVector.Tensorial
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Basic
public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# Derivatives on SpaceTime

## i. Overview

In this module we define and prove basic lemmas about derivatives of functions and
distributions on `SpaceTime d`.

## ii. Key results

- `deriv` : The derivative of a function `SpaceTime d → M` along the `μ` coordinate.
- `derivOfManifold` : The derivative of a function from `SpaceTime d` to a manifold along
  the `μ` coordinate.
- `contDiff_deriv` : If `f` is `C^{n+1}` then `∂_ μ f` is `C^n`.
- `differentiable_deriv` : If `f` is `C^2` then `∂_ μ f` is differentiable.
- `deriv_commute` : Derivatives on `SpaceTime d` commute (Clairaut's theorem).
- `deriv_sum_inr` : The derivative along a spatial coordinate in terms of the
  derivative on `Space d`.
- `deriv_sum_inl` : The derivative along the temporal coordinate in terms of the
  derivative on `Time`.
- `iteratedDeriv` : Iterated derivatives along a multiset of coordinates.
- `iteratedDeriv_mul` : The all-orders Leibniz rule for iterated derivatives.
- `iteratedDeriv_tsum` : Termwise iterated differentiation of uniformly bounded smooth series.
- `derivOfTempDist` : The derivative of a tempered distribution on `SpaceTime d` along the
  `μ` coordinate.
- `derivOfTempDist_commute` : Derivatives of tempered distributions on `SpaceTime d` commute.
- `deriv_congr_nhds`, `deriv_const_at`, `deriv_add_at`, `deriv_sub_at`, `deriv_mul_at`,
  `deriv_const_mul_at`, `deriv_neg_at`, `deriv_sum_at`, `deriv_cube_at`, `deriv_inv_at`,
  `deriv_div_at` : Pointwise and neighborhood rules for `SpaceTime.deriv` on scalar fields.
- `deriv_comp_coord`, `deriv_apply_self`, `deriv_comp_coord_pair` : Single- and two-coordinate
  chain rules for `SpaceTime.deriv`.
- `deriv_differentiableAt`, `deriv_deriv_add_at`, `deriv_comm_at` : Local regularity and Schwarz
  symmetry of mixed second partial derivatives for locally `C²` scalar fields.
- `differentiableAt_coord`, `contDiff_coord`, `contDiffAt_coord` : Smoothness of spacetime
  coordinate functions.

## iii. Table of contents

- A. Derivatives of functions on `SpaceTime d`
  - A.1. The definition of the derivative
  - A.2. Basic equality lemmas
  - A.3. Linearity of the derivative
  - A.4. Smoothness and differentiability of the derivative
  - A.5. Derivatives commute
  - A.6. The derivative of a function composed with a Lorentz transformation
  - A.7. Spacetime derivatives in terms of time and space derivatives
  - A.8. Iterated derivatives
  - A.9. The product rule
  - A.10. Derivatives of maps into closed subspaces
- B. Derivatives of distributions
  - B.1. Commutation of derivatives of distributions
  - B.2. Lorentz group action on derivatives of distributions
- C. Derivatives of tensors
  - C.1. Derivatives of tensors for distributions
- D. Pointwise and neighborhood rules for spacetime derivatives
- E. The coordinates of a spacetime as smooth functions

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.2. [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, Manifolds
  (https://arxiv.org/pdf/gr-qc/9712019#page=30). [ref: Carroll1997]
-/

@[expose] public section
noncomputable section

namespace SpaceTime

open Manifold
open Matrix
open Complex
open ComplexConjugate
open TensorSpecies
open Physlib
open scoped ContDiff
/-!

## A. Derivatives of functions on `SpaceTime d`

-/

/-!

### A.1. The definition of the derivative

-/

/-- The derivative of a function `SpaceTime d → ℝ` along the `μ` coordinate. -/
noncomputable def deriv {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) : SpaceTime d → M :=
  fun y => fderiv ℝ f y (Lorentz.Vector.basis μ)

@[inherit_doc deriv]
scoped notation "∂_" => deriv

lemma deriv_eq {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (y : SpaceTime d) :
    ∂_ μ f y =
    fderiv ℝ f y (Lorentz.Vector.basis μ) := by
  rfl

/-- The derivative of a function from `SpaceTime d` to a manifold along the `μ`
coordinate, as a tangent vector at the value of the function. -/
noncomputable def derivOfManifold {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N]
    [ChartedSpace H N] {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → N) :
    (y : SpaceTime d) → TangentSpace I (f y) :=
  fun y => mfderiv 𝓘(ℝ, SpaceTime d) I f y
    ((Lorentz.Vector.basis μ : SpaceTime d) : TangentSpace 𝓘(ℝ, SpaceTime d) y)

lemma derivOfManifold_eq {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N]
    [ChartedSpace H N] {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → N)
    (y : SpaceTime d) :
    derivOfManifold I μ f y =
      mfderiv 𝓘(ℝ, SpaceTime d) I f y
        ((Lorentz.Vector.basis μ : SpaceTime d) : TangentSpace 𝓘(ℝ, SpaceTime d) y) := rfl

/-- The spacetime derivative is the manifold derivative for functions into normed spaces. -/
lemma deriv_eq_mfderiv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (y : SpaceTime d) :
    deriv μ f y =
      mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, M) f y
        ((Lorentz.Vector.basis μ : SpaceTime d) : TangentSpace 𝓘(ℝ, SpaceTime d) y) := by
  rw [deriv_eq, mfderiv_eq_fderiv]
  rfl

lemma deriv_eq_derivOfManifold {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (y : SpaceTime d) :
    deriv μ f y = derivOfManifold 𝓘(ℝ, M) μ f y := by
  rw [deriv_eq_mfderiv, derivOfManifold_eq]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma derivOfManifold_const {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N]
    [ChartedSpace H N] {d : ℕ} (μ : Fin 1 ⊕ Fin d) (n : N) (y : SpaceTime d) :
    derivOfManifold I μ (fun _ : SpaceTime d => n) y = 0 := by
  simp [derivOfManifold]

/-!

### A.2. Basic equality lemmas

-/

variable {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

lemma differentiable_vector {d : ℕ} (f : SpaceTime d → Lorentz.Vector d) :
    (∀ ν, Differentiable ℝ (fun x => f x ν)) ↔ Differentiable ℝ f := by
  refine ⟨fun h => ?_, fun h ν => ?_⟩
  · rw [← (Lorentz.Vector.equivPi d).comp_differentiable_iff]
    exact differentiable_pi'' h
  · exact (Lorentz.Vector.coordCLM ν).differentiable.comp h

lemma contDiff_vector {d : ℕ} (f : SpaceTime d → Lorentz.Vector d) :
    (∀ ν, ContDiff ℝ n (fun x => f x ν)) ↔ ContDiff ℝ n f := by
  refine ⟨fun h => ?_, fun h ν => ?_⟩
  · rw [← (Lorentz.Vector.equivPi d).comp_contDiff_iff]
    exact contDiff_pi' h
  · exact (Lorentz.Vector.coordCLM ν).contDiff.comp h

lemma fderiv_vector {d : ℕ} (f : SpaceTime d → Lorentz.Vector d)
    (hf : Differentiable ℝ f) (y dt : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    fderiv ℝ f y dt ν = fderiv ℝ (fun x => f x ν) y dt := by
  change _ = (fderiv ℝ (Lorentz.Vector.coordCLM ν ∘ f) y) dt
  rw [fderiv_comp _ (by fun_prop) (by fun_prop)]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Lorentz.Vector.coordCLM_apply]

lemma deriv_apply_eq {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) (f : SpaceTime d → Lorentz.Vector d)
    (hf : Differentiable ℝ f)
    (y : SpaceTime d) :
    ∂_ μ f y ν = fderiv ℝ (fun x => f x ν) y (Lorentz.Vector.basis μ) :=
  fderiv_vector f hf y _ ν

@[simp]
lemma deriv_coord {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun x => x ν) = if μ = ν then 1 else 0 := by
  change ∂_ μ (coordCLM ν) = _
  funext x
  rw [deriv_eq]
  simp only [ContinuousLinearMap.fderiv]
  simp [coordCLM]
  split_ifs <;> rfl

/-- Spacetime derivatives agree on a neighbourhood where two functions agree. -/
lemma deriv_eventuallyEq {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → M} {x : SpaceTime d}
    (h : f =ᶠ[nhds x] g) :
    ∂_ μ f =ᶠ[nhds x] ∂_ μ g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [deriv_eq, hy]

/-- Shifting the argument by a constant commutes with spacetime differentiation. -/
lemma deriv_comp_sub {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (x₀ : SpaceTime d) :
    ∂_ μ (fun x => f (x - x₀)) = fun x => ∂_ μ f (x - x₀) := by
  ext x
  simp [deriv_eq, fderiv_comp_sub]

/-!

### A.3. Linearity of the derivative

-/

/-- The derivative of a constant function on spacetime vanishes. -/
@[simp]
lemma deriv_const {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (m : M) :
    ∂_ μ (fun _ => m) = 0 := by
  ext x
  simp [deriv_eq]

lemma deriv_zero {d : ℕ} (μ : Fin 1 ⊕ Fin d) : SpaceTime.deriv μ (fun _ => (0 : ℝ)) = 0 :=
  deriv_const μ (0 : ℝ)

/-- Derivatives on spacetime distribute over addition. -/
@[to_fun]
lemma deriv_add {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (f g : SpaceTime d → M) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    ∂_ μ (f + g) = ∂_ μ f + ∂_ μ g := by
  ext x
  simp [deriv_eq, fderiv_add (hf x) (hg x)]

/-- Derivatives on spacetime commute with multiplication by a constant. -/
lemma deriv_const_smul {M R : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [Semiring R]
    [Module R M] [SMulCommClass ℝ R M] [ContinuousConstSMul R M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (c : R) {f : SpaceTime d → M} (hf : Differentiable ℝ f) :
    ∂_ μ (c • f) = c • ∂_ μ f := by
  ext x
  simp [deriv_eq, fderiv_const_smul (hf x) c]

/-- Derivatives on spacetime commute with continuous linear maps. -/
lemma deriv_clm_comp {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (μ : Fin 1 ⊕ Fin d) (L : M →L[ℝ] N)
    {f : SpaceTime d → M} (hf : Differentiable ℝ f) :
    ∂_ μ (L ∘ f) = L ∘ ∂_ μ f := by
  ext x
  rw [deriv_eq, L.fderiv_comp_left (hf x)]
  rfl

/-- A spacetime derivative commutes with an infinite sum under a uniform summable bound on
  first Fréchet derivatives and pointwise summability at `0`. -/
lemma deriv_tsum {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) {G : ℕ → SpaceTime d → M} {u : ℕ → ℝ} (hu : Summable u)
    (hG : ∀ k, Differentiable ℝ (G k)) (hf' : ∀ k x, ‖fderiv ℝ (G k) x‖ ≤ u k)
    (hG0 : Summable fun k => G k 0) (x : SpaceTime d) :
    ∂_ μ (fun y => ∑' k, G k y) x = ∑' k, ∂_ μ (G k) x := by
  simp only [deriv_eq]
  rw [fderiv_tsum_apply hu hG hf' hG0 x]
  exact (ContinuousLinearMap.apply ℝ M (Lorentz.Vector.basis μ)).map_tsum
    (.of_norm_bounded hu fun k => hf' k x)

attribute [-simp] Fintype.sum_sum_type

/-!

### A.4. Smoothness and differentiability of the derivative

-/

/-- If `f` is `C^{n+1}` then `∂_ μ f` is `C^n`. -/
@[fun_prop]
lemma contDiff_deriv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    {n : WithTop ℕ∞} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (∂_ μ f) := by
  -- `∂_ μ f = fun x => fderiv ℝ f x (Lorentz.Vector.basis μ)`; use
  -- `ContDiff.clm_apply` with `ContDiff.fderiv_right`.
  exact (ContDiff.fderiv_right (m := n) hf (by rfl)).clm_apply contDiff_const

/-- If `f` is `C^2` then `∂_ μ f` is differentiable. -/
@[fun_prop]
lemma differentiable_deriv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (∂_ μ f) :=
  (contDiff_deriv μ f (n := 1) (by norm_cast)).differentiable one_ne_zero

/-- The `j`-th iterated Fréchet derivative of `∂_ μ f` is bounded by the evaluation norm of
  `Lorentz.Vector.basis μ` times the `(j + 1)`-th iterated Fréchet derivative of `f`. -/
lemma norm_iteratedFDeriv_deriv_le {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → M} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (x : SpaceTime d) :
    ‖iteratedFDeriv ℝ j (∂_ μ f) x‖ ≤
      ‖ContinuousLinearMap.apply ℝ M (Lorentz.Vector.basis μ)‖ *
        ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hcomp :=
    (ContinuousLinearMap.apply ℝ M (Lorentz.Vector.basis μ)).norm_iteratedFDeriv_comp_left
      (f := fderiv ℝ f) (x := x) (n := j) hf'.contDiffAt (by simp)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ← deriv_eq,
    norm_iteratedFDeriv_fderiv] using hcomp

/-!

### A.5. Derivatives commute

-/

/-- Derivatives on spacetime commute with one another (Clairaut's theorem). -/
lemma deriv_commute {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ ν : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) (hf : ContDiff ℝ 2 f) :
    ∂_ μ (∂_ ν f) = ∂_ ν (∂_ μ f) := by
  ext x
  show fderiv ℝ (fun y => fderiv ℝ f y (Lorentz.Vector.basis ν)) x (Lorentz.Vector.basis μ) =
    fderiv ℝ (fun y => fderiv ℝ f y (Lorentz.Vector.basis μ)) x (Lorentz.Vector.basis ν)
  rw [fderiv_clm_apply, fderiv_clm_apply]
  simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [IsSymmSndFDerivAt.eq]
  · exact hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  all_goals fun_prop

/-- For a smooth function, iterated derivatives along a list of directions do not depend on the
  order of the list. -/
lemma foldl_deriv_perm {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    {l₁ l₂ : List (Fin 1 ⊕ Fin d)} (h : l₁.Perm l₂) {f : SpaceTime d → M}
    (hf : ContDiff ℝ ∞ f) :
    l₁.foldl (fun g μ => ∂_ μ g) f = l₂.foldl (fun g μ => ∂_ μ g) f := by
  induction h generalizing f with
  | nil => rfl
  | cons μ _ ih => exact ih (contDiff_deriv μ f (by simpa using hf))
  | swap μ ν l =>
    simp only [List.foldl_cons]
    rw [deriv_commute _ _ f (hf.of_le (by simp))]
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-!

### A.6. The derivative of a function composed with a Lorentz transformation

-/

lemma deriv_comp_lorentz_action {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d)
    (f : SpaceTime d → M) (hf : Differentiable ℝ f) (Λ : LorentzGroup d)
    (x : SpaceTime d) :
    ∂_ μ (fun x => f (Λ • x)) x = ∑ ν, Λ.1 ν μ • ∂_ ν f (Λ • x) := by
  change fderiv ℝ (f ∘ Lorentz.Vector.actionCLM Λ) x (Lorentz.Vector.basis μ) = _
  rw [fderiv_comp]
  simp only [Lorentz.Vector.actionCLM_apply, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
    -- Fintype.sum_sum_type
  rw [Lorentz.Vector.smul_basis]
  simp [deriv_eq]
  · fun_prop
  · fun_prop

variable
    {c : Fin n → realLorentzTensor.Color} {M : Type} [NormedAddCommGroup M]
      [NormedSpace ℝ M] [Tensorial (realLorentzTensor d) c M] [T2Space M]
lemma deriv_equivariant (f : SpaceTime d → M) (Λ : LorentzGroup d) (x : SpaceTime d)
    (hf : Differentiable ℝ f) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun x => Λ • f (Λ⁻¹ • x)) x =
    ∑ ν, Λ⁻¹.1 ν μ • Λ • ∂_ ν f (Λ⁻¹ • x) := by
  have h1 (μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      ∂_ μ (fun x => Λ • f (Λ⁻¹ • x)) x =
      Λ • ∂_ μ (fun x => f (Λ⁻¹ • x)) x := by
    change ∂_ μ (TensorSpecies.Tensorial.actionCLM _ Λ ∘ fun x => f (Λ⁻¹ • x)) x = _
    rw [deriv_eq, fderiv_comp]
    simp [Tensorial.actionCLM_apply, ← deriv_eq]
    · fun_prop
    · exact (hf.comp (Lorentz.Vector.actionCLM Λ⁻¹).differentiable).differentiableAt
  rw [h1 μ x, deriv_comp_lorentz_action]
  change (TensorSpecies.Tensorial.actionCLM _ Λ) (∑ ν, (Λ⁻¹).1 ν μ • ∂_ ν f (Λ⁻¹ • x)) = _
  simp [TensorSpecies.Tensorial.actionCLM_apply, map_sum, map_smul]
  · fun_prop

/-!

### A.7. Spacetime derivatives in terms of time and space derivatives

-/

lemma deriv_sum_inr {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (c : SpeedOfLight) (f : SpaceTime d → M)
    (hf : Differentiable ℝ f) (x : SpaceTime d) (i : Fin d) :
    ∂_ (Sum.inr i) f x
    = Space.deriv i (fun y => f ((toTimeAndSpace c).symm ((toTimeAndSpace c x).1, y)))
      (toTimeAndSpace c x).2 := by
  rw [deriv_eq, Space.deriv_eq]
  conv_rhs => rw [fderiv_fun_comp _ (by fun_prop) (by fun_prop)]
  simp only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  congr 1
  rw [fderiv_fun_comp]
  simp only [Prod.mk.eta, toTimeAndSpace_symm_fderiv, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  change _ = (toTimeAndSpace c).symm ((fderiv ℝ ((toTimeAndSpace c x).1, ·) (toTimeAndSpace c x).2)
    (Space.basis i))
  rw [DifferentiableAt.fderiv_prodMk]
  simp only [fderiv_fun_const, fderiv_fun_id, ContinuousLinearMap.prod_apply,
    _root_.zero_apply, ContinuousLinearMap.coe_id', id_eq]
  trans (toTimeAndSpace c).symm (0, Space.basis i)
  · rw [← toTimeAndSpace_basis_inr (c := c)]
    simp
  · rfl
  repeat' fun_prop

lemma deriv_sum_inl {d : ℕ} {M : Type} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (c : SpeedOfLight) (f : SpaceTime d → M)
    (hf : Differentiable ℝ f) (x : SpaceTime d) :
    ∂_ (Sum.inl 0) f x
    = (1/(c : ℝ)) • Time.deriv (fun t => f ((toTimeAndSpace c).symm (t, (toTimeAndSpace c x).2)))
      (toTimeAndSpace c x).1 := by
  rw [deriv_eq, Time.deriv_eq]
  conv_rhs => rw [fderiv_fun_comp _ (by fun_prop) (by fun_prop)]
  simp only [Fin.isValue, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  trans
    (fderiv ℝ f x)
      ((1 / c.val) • (fderiv ℝ (fun t => (toTimeAndSpace c).symm (t, ((toTimeAndSpace c) x).2))
      ((toTimeAndSpace c) x).1) 1)
  swap
  · exact ContinuousLinearMap.map_smul_of_tower (fderiv ℝ f x) (1 / c.val) _
  congr 1

  rw [fderiv_fun_comp]
  simp only [Fin.isValue, Prod.mk.eta, toTimeAndSpace_symm_fderiv, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  rw [DifferentiableAt.fderiv_prodMk]
  simp only [Fin.isValue, fderiv_fun_id, fderiv_fun_const,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    _root_.zero_apply]
  rw [← map_smul]
  rw [← toTimeAndSpace_basis_inl' (c := c)]
  simp only [Fin.isValue, ContinuousLinearEquiv.symm_apply_apply]
  repeat' fun_prop

/-!

### A.8. Iterated derivatives

Derivatives along different directions commute for smooth functions, so an iterated derivative of
a smooth function depends only on how many times each direction occurs. We therefore index iterated
derivatives by a multiset `s` of directions and write `iteratedDeriv s f`. For an arbitrary function
the derivatives are taken in the order of the list `s.toList`, and the lemmas that reorder
directions assume that `f` is smooth.

-/

/-- The iterated derivative of `f`, differentiating once along each element of `s`. -/
noncomputable def iteratedDeriv {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    {d : ℕ} (s : Multiset (Fin 1 ⊕ Fin d)) (f : SpaceTime d → M) : SpaceTime d → M :=
  s.toList.foldl (fun g μ => ∂_ μ g) f

@[simp]
lemma iteratedDeriv_zero {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] {d : ℕ}
    (f : SpaceTime d → M) :
    iteratedDeriv 0 f = f := by
  simp [iteratedDeriv]

@[simp]
lemma iteratedDeriv_singleton {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → M) :
    iteratedDeriv {μ} f = ∂_ μ f := by
  simp [iteratedDeriv]

/-- Iterated derivatives of a smooth function are smooth. -/
lemma contDiff_iteratedDeriv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) {f : SpaceTime d → M} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv s f) := by
  unfold iteratedDeriv
  induction s.toList generalizing f with
  | nil => exact hf
  | cons μ l ih => exact ih (contDiff_deriv μ f (by simpa using hf))

/-- An iterated derivative of a smooth function may begin with any of its directions. -/
lemma iteratedDeriv_cons {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (μ : Fin 1 ⊕ Fin d) (s : Multiset (Fin 1 ⊕ Fin d)) {f : SpaceTime d → M}
    (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv (μ ::ₘ s) f = iteratedDeriv s (∂_ μ f) := by
  have hp : (μ ::ₘ s).toList.Perm (μ :: s.toList) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList])
  exact foldl_deriv_perm hp hf

/-- Iterated derivatives of smooth functions distribute over addition. -/
lemma iteratedDeriv_add {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) {f g : SpaceTime d → M} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv s (f + g) = iteratedDeriv s f + iteratedDeriv s g := by
  unfold iteratedDeriv
  induction s.toList generalizing f g with
  | nil => rfl
  | cons μ l ih =>
    simp only [List.foldl_cons]
    rw [deriv_add μ f g (hf.differentiable (by simp)) (hg.differentiable (by simp))]
    exact ih (contDiff_deriv μ f (by simpa using hf)) (contDiff_deriv μ g (by simpa using hg))

/-- Iterated derivatives of smooth functions commute with multiplication by a constant. -/
lemma iteratedDeriv_const_smul {M R : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [Semiring R]
    [Module R M] [SMulCommClass ℝ R M] [ContinuousConstSMul R M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) (c : R) {f : SpaceTime d → M} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv s (c • f) = c • iteratedDeriv s f := by
  unfold iteratedDeriv
  induction s.toList generalizing f with
  | nil => rfl
  | cons μ l ih =>
    simp only [List.foldl_cons]
    rw [deriv_const_smul μ c (hf.differentiable (by simp))]
    exact ih (contDiff_deriv μ f (by simpa using hf))

/-- Iterated derivatives of smooth functions commute with continuous linear maps. -/
lemma iteratedDeriv_clm_comp {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (s : Multiset (Fin 1 ⊕ Fin d))
    (L : M →L[ℝ] N) {f : SpaceTime d → M} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv s (L ∘ f) = L ∘ iteratedDeriv s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons μ s ih =>
    rw [iteratedDeriv_cons μ s (L.contDiff.comp hf), iteratedDeriv_cons μ s hf,
      deriv_clm_comp μ L (hf.differentiable (by simp)),
      ih (contDiff_deriv μ f (by simpa using hf))]

@[simp]
lemma iteratedDeriv_const_zero {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) :
    iteratedDeriv s (0 : SpaceTime d → M) = 0 := by
  unfold iteratedDeriv
  induction s.toList with
  | nil => rfl
  | cons μ l ih =>
    have h0 : ∂_ μ (0 : SpaceTime d → M) = 0 := by
      ext x
      simp [deriv_eq]
    simp only [List.foldl_cons, h0, ih]

/-- Iterated derivatives of smooth functions distribute over finite sums. -/
lemma iteratedDeriv_sum {ι M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) (I : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) :
    iteratedDeriv s (fun x => ∑ i ∈ I, f i x) = fun x => ∑ i ∈ I, iteratedDeriv s (f i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedDeriv_const_zero s
  | insert a J ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a J, f i x) = f a + fun x => ∑ i ∈ J, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum, iteratedDeriv_add s (hf a (Finset.mem_insert_self a J))
      (ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    ext x
    simp [Finset.sum_insert ha]

/-- Iterated spacetime derivatives agree on a neighbourhood where two functions agree. -/
lemma iteratedDeriv_eventuallyEq {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) {f g : SpaceTime d → M} {x : SpaceTime d}
    (h : f =ᶠ[nhds x] g) :
    iteratedDeriv s f =ᶠ[nhds x] iteratedDeriv s g := by
  unfold iteratedDeriv
  induction s.toList generalizing f g with
  | nil => exact h
  | cons μ l ih => exact ih (deriv_eventuallyEq μ h)

/-- Shifting the argument by a constant commutes with iterated spacetime differentiation. -/
lemma iteratedDeriv_comp_sub {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) (f : SpaceTime d → M) (x₀ : SpaceTime d) :
    iteratedDeriv s (fun x => f (x - x₀)) = fun x => iteratedDeriv s f (x - x₀) := by
  unfold iteratedDeriv
  induction s.toList generalizing f with
  | nil => rfl
  | cons μ l ih =>
    simp only [List.foldl_cons, deriv_comp_sub]
    exact ih (∂_ μ f)

/-- Iterated spacetime derivatives commute with an infinite sum of smooth functions when each
  order of iterated Fréchet derivative has a uniform summable bound. -/
lemma iteratedDeriv_tsum {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {d : ℕ} (s : Multiset (Fin 1 ⊕ Fin d)) {G : ℕ → SpaceTime d → M}
    (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (hb : ∀ j : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, ‖iteratedFDeriv ℝ j (G k) x‖ ≤ u k)
    (x : SpaceTime d) :
    iteratedDeriv s (fun y => ∑' k, G k y) x = ∑' k, iteratedDeriv s (G k) x := by
  unfold iteratedDeriv
  induction s.toList generalizing G with
  | nil => rfl
  | cons μ l ih =>
    obtain ⟨u₀, hu₀, hb₀⟩ := hb 0
    obtain ⟨u₁, hu₁, hb₁⟩ := hb 1
    have hstep : ∂_ μ (fun y => ∑' k, G k y) = fun y => ∑' k, ∂_ μ (G k) y := by
      ext y
      refine deriv_tsum μ hu₁ (fun k => (hG k).differentiable (by simp))
        (fun k z => by simpa only [norm_iteratedFDeriv_one] using hb₁ k z)
        (.of_norm_bounded hu₀ fun k => by simpa only [norm_iteratedFDeriv_zero] using hb₀ k 0) y
    simp only [List.foldl_cons, hstep]
    refine ih (fun k => contDiff_deriv μ (G k) (by simpa using hG k)) fun j => ?_
    obtain ⟨u, hu, hbu⟩ := hb (j + 1)
    refine ⟨fun k => ‖ContinuousLinearMap.apply ℝ M (Lorentz.Vector.basis μ)‖ * u k,
      hu.mul_left _, fun k z => (norm_iteratedFDeriv_deriv_le μ (hG k) j z).trans
        (mul_le_mul_of_nonneg_left (hbu k z) (ContinuousLinearMap.opNorm_nonneg _))⟩

/-!

### A.9. The product rule

For functions valued in a normed algebra, `∂_μ (f g) = (∂_μ f) g + f (∂_μ g)`, keeping the order
of the factors. Iterating, each direction in `s` acts on either `f` or `g`, so `∂^s (f g)` is the
sum of `(∂^t₁ f) (∂^t₂ g)` over the splits `t₁ + t₂ = s` in `Multiset.antidiagonal s`, the analogue
of `SpaceTimeAlgebra.iteratedPDeriv_mul` for smooth functions.

-/

/-- The product rule for derivatives on spacetime. -/
@[to_fun]
lemma deriv_mul {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {d : ℕ} (μ : Fin 1 ⊕ Fin d)
    {f g : SpaceTime d → 𝔸} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂_ μ (f * g) = ∂_ μ f * g + f * ∂_ μ g := by
  ext x
  simp [deriv_eq, fderiv_mul' (hf x) (hg x), add_comm]

/-- The all-orders Leibniz rule for iterated derivatives of smooth functions on spacetime. -/
@[to_fun]
lemma iteratedDeriv_mul {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {d : ℕ}
    (s : Multiset (Fin 1 ⊕ Fin d)) {f g : SpaceTime d → 𝔸} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv s (f * g) =
      (s.antidiagonal.map fun p => iteratedDeriv p.1 f * iteratedDeriv p.2 g).sum := by
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp
  | cons μ t ih =>
    have hf' : ContDiff ℝ ∞ (∂_ μ f) := contDiff_deriv μ f (by simpa using hf)
    have hg' : ContDiff ℝ ∞ (∂_ μ g) := contDiff_deriv μ g (by simpa using hg)
    rw [iteratedDeriv_cons μ t (f := f * g) (hf.mul hg),
      deriv_mul μ (hf.differentiable (by simp)) (hg.differentiable (by simp)),
      iteratedDeriv_add t (f := ∂_ μ f * g) (g := f * ∂_ μ g) (hf'.mul hg) (hf.mul hg'),
      ih hf' hg, ih hf hg']
    simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [add_comm]
    congr 1
    · refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
      rw [iteratedDeriv_cons μ p.2 hg]
    · refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
      rw [iteratedDeriv_cons μ p.1 hf]

/-!

### A.10. Derivatives of maps into closed subspaces

If `f` takes values in a closed real subspace, so do its difference quotients and their limits.
At points where `f` is not differentiable, its Fréchet derivative is zero, also in the subspace.

-/

/-- Each spacetime derivative of a map valued in a closed real subspace remains in that subspace. -/
lemma deriv_mem_of_isClosed {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    {S : Submodule ℝ M} (hS : IsClosed (S : Set M)) (μ : Fin 1 ⊕ Fin d)
    {f : SpaceTime d → M} (hmem : ∀ x, f x ∈ S) (x : SpaceTime d) :
    ∂_ μ f x ∈ S := by
  by_cases hf : DifferentiableAt ℝ f x
  · apply hS.mem_of_tendsto
      (hf.hasFDerivAt.hasLineDerivAt (Lorentz.Vector.basis μ)).tendsto_slope_zero
    exact Filter.Eventually.of_forall fun t => S.smul_mem t⁻¹ (S.sub_mem (hmem _) (hmem x))
  · simp [deriv_eq, fderiv_zero_of_not_differentiableAt hf]

/-- All iterated derivatives of a map valued in a closed real subspace remain in that
  subspace. -/
lemma iteratedDeriv_mem_of_isClosed {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ℕ}
    {S : Submodule ℝ M} (hS : IsClosed (S : Set M)) (s : Multiset (Fin 1 ⊕ Fin d))
    {f : SpaceTime d → M} (hmem : ∀ x, f x ∈ S) (x : SpaceTime d) :
    iteratedDeriv s f x ∈ S := by
  unfold iteratedDeriv
  induction s.toList generalizing f with
  | nil => exact hmem x
  | cons μ l ih => exact ih (deriv_mem_of_isClosed hS μ hmem)

/-!

## B. Derivatives of distributions

-/

open Distribution SchwartzMap

/-- Given a tempered distribution (function) `f : SpaceTime d →d[ℝ] M` the derivative
  of `f` in direction `μ`. -/
noncomputable def derivOfTempDist {M d} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) : ((SpaceTime d) →d[ℝ] M) →ₗ[ℝ] (SpaceTime d) →d[ℝ] M where
  toFun f :=
    let ev : (SpaceTime d →L[ℝ] M) →L[ℝ] M := {
      toFun v := v (Lorentz.Vector.basis μ)
      map_add' v1 v2 := by
        simp only [_root_.add_apply]
      map_smul' a v := by
        simp
    }
    ev.comp (Distribution.fderivD ℝ f)
  map_add' f1 f2 := by
    simp
  map_smul' a f := by simp

lemma derivOfTempDist_apply {M d} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (f : (SpaceTime d) →d[ℝ] M) (ε : 𝓢(SpaceTime d, ℝ)) :
    derivOfTempDist μ f ε = fderivD ℝ f ε (Lorentz.Vector.basis μ) := by
  simp [derivOfTempDist, Distribution.fderivD]

lemma derivOfTempDist_apply' {M d} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (f : (SpaceTime d) →d[ℝ] M) (ε : 𝓢(SpaceTime d, ℝ)) :
    derivOfTempDist μ f ε =
    - f ((SchwartzMap.evalCLM ℝ (SpaceTime d) ℝ (Lorentz.Vector.basis μ))
    ((fderivCLM ℝ (SpaceTime d) ℝ) ε)) := by
  simp [derivOfTempDist_apply, Distribution.fderivD]

lemma apply_fderiv_eq_derivOfTempDist {M d} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (f : (SpaceTime d) →d[ℝ] M) (ε : 𝓢(SpaceTime d, ℝ)) :
    f ((SchwartzMap.evalCLM ℝ (SpaceTime d) ℝ (Lorentz.Vector.basis μ))
    ((fderivCLM ℝ (SpaceTime d) ℝ) ε)) =
    - derivOfTempDist μ f ε := by
  simp [derivOfTempDist_apply']

/-!

### B.1. Commutation of derivatives of distributions

-/

open ContDiff
lemma derivOfTempDist_commute {M d} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ ν : Fin 1 ⊕ Fin d) (f : (SpaceTime d) →d[ℝ] M) :
    derivOfTempDist μ (derivOfTempDist ν f) = derivOfTempDist ν (derivOfTempDist μ f) := by
  ext κ
  simp only [derivOfTempDist_apply, fderivD_apply, neg_neg]
  congr 1
  ext x
  exact congrFun (deriv_commute ν μ ⇑κ (smooth κ 2)) x

/-!

### B.2. Lorentz group action on derivatives of distributions

We now show how the Lorentz group action on distributions interacts with derivatives.

-/

lemma derivOfTempDist_comp_lorentz_action {μ : Fin 1 ⊕ Fin d} (Λ : LorentzGroup d)
    (f : (SpaceTime d) →d[ℝ] M) :
    derivOfTempDist μ (Λ • f) = ∑ ν, Λ⁻¹.1 ν μ • (Λ • derivOfTempDist ν f) := by
  symm
  trans (∑ ν, Λ • Λ⁻¹.1 ν μ • (derivOfTempDist ν) f)
  · congr
    funext i
    rw [SMulCommClass.smul_comm]
  trans Λ • (∑ ν, Λ⁻¹.1 ν μ • (derivOfTempDist ν) f)
  · exact Eq.symm Finset.smul_sum
  ext η
  rw [lorentzGroup_smul_dist_apply, derivOfTempDist_apply, fderivD_apply,
    lorentzGroup_smul_dist_apply]
  rw [← smul_neg]
  congr
  rw [_root_.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  conv_lhs =>
    enter [2, x]
    rw [derivOfTempDist_apply, fderivD_apply]
    simp only [smul_neg]
    rw [← map_smul]
  rw [Finset.sum_neg_distrib]
  congr
  rw [← map_sum]
  congr
  /- Reduced to Schwartz maps -/
  ext x
  rw [_root_.sum_apply]
  symm
  simp [schwartzAction_apply]
  change ∂_ μ η (Λ • x) = ∑ ν, Λ⁻¹.1 ν μ • ∂_ ν (schwartzAction Λ⁻¹ η) (x)
  obtain ⟨η, rfl⟩ := schwartzAction_surjective Λ η
  simp only [smul_eq_mul]
  rw [schwartzAction_mul_apply]
  simp only [inv_mul_cancel, map_one, one_apply_eq_self]
  change ∂_ μ (fun x => η (Λ⁻¹ • x)) (Λ • x) = _
  rw [deriv_comp_lorentz_action]
  simp only [inv_smul_smul, smul_eq_mul]
  exact SchwartzMap.differentiable η

/-!

## C. Derivatives of tensors

Given a function `f : SpaceTime d → M` where `M` is a tensor space, we can define the
derivative of `f` as a tensor. In particular this is `∂_μ f` viewed as a tensor in
`Lorentz.CoVector d ⊗[ℝ] M`.

-/
open TensorProduct

/-- The derivative of a tensor, as a tensor. -/
def derivOfTensor (f : SpaceTime d → M) :
    SpaceTime d → Lorentz.CoVector d ⊗[ℝ] M := fun x =>
  ∑ μ, (Lorentz.CoVector.basis μ) ⊗ₜ (∂_ μ f x)

lemma derivOfTensor_equivariant (f : SpaceTime d → M) (Λ : LorentzGroup d) (x : SpaceTime d)
    (hf : Differentiable ℝ f) :
    derivOfTensor (fun x => Λ • f (Λ⁻¹ • x)) x =
    Λ • derivOfTensor f (Λ⁻¹ • x) := by
  simp [derivOfTensor]
  conv_lhs =>
    enter [2, μ]
    rw [deriv_equivariant f Λ x hf μ, tmul_sum]
    enter [2, ν]
    rw [← smul_tmul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, ν]
    rw [← sum_tmul, ← Lorentz.CoVector.smul_basis, ← Tensorial.smul_prod]
  change _ = (TensorSpecies.Tensorial.smulLinearMap Λ) _
  simp [TensorSpecies.Tensorial.smulLinearMap_apply, map_sum]

open TensorSpecies.Tensorial Lorentz Tensor

lemma derivOfTensor_toTensor_basis_repr
    {f : SpaceTime d → M}
    (hf : Differentiable ℝ f) (x : SpaceTime d)
    (b : Tensor.ComponentIdx (Fin.append ![realLorentzTensor.Color.down] c)) :
    (Tensor.basis _).repr (Tensorial.toTensor (derivOfTensor f x)) b =
    ∂_ (Lorentz.CoVector.indexEquiv (ComponentIdx.prod b).1)
      (fun x => (Tensor.basis _).repr (Tensorial.toTensor (f x))
        (ComponentIdx.prod b).2) x := by
  simp [derivOfTensor]
  conv_lhs =>
    enter [2, μ]
    rw [Tensorial.toTensor_tprod, Tensor.prodT_basis_repr_apply]
    simp [Lorentz.CoVector.toTensor_basis_eq_tensor_basis, Finsupp.single_apply]
  rw [Finset.sum_eq_single (Lorentz.CoVector.indexEquiv (ComponentIdx.prod b).1)]
  · simp
    generalize (Lorentz.CoVector.indexEquiv (ComponentIdx.prod b).1) = μ at *
    generalize (ComponentIdx.prod b).2 = ν at *
    have h1 (x : SpaceTime d) : ((Tensor.basis c).repr (Tensorial.toTensor (f x))) ν =
        (ContinuousLinearMap.proj ν ∘L ((Tensor.basis c).map
        (Tensorial.toTensor).symm).equivFunL.toContinuousLinearMap) (f x) := by
      simp
    conv_rhs =>
      enter [2, x]
      rw [h1 x]
    conv_rhs =>
      rw [deriv_eq, fderiv_fun_comp _ (by fun_prop) (by fun_prop)]
    rw [ContinuousLinearMap.fderiv]
    simp [deriv_eq]
  · intro b' _ hb
    simp only [ite_eq_right_iff]
    intro hx
    exact absurd (CoVector.indexEquiv.eq_symm_apply.mp hx).symm hb
  · simp

/-- The expansion of `tensorDeriv` in terms of the tensor basis vector. -/
lemma derivOfTensor_eq_sum_tensor_basis
    {f : SpaceTime d → M} (hf : Differentiable ℝ f) (x : SpaceTime d) :
    derivOfTensor f x = ∑ b, ∂_ (CoVector.indexEquiv (ComponentIdx.prod b).1)
      (fun x => (Tensor.basis _).repr (toTensor (f x)) (ComponentIdx.prod b).2) x •
    toTensor.symm (Tensor.basis _ b) := by
  apply Tensorial.toTensor.injective
  apply (Tensor.basis (Fin.append _ _)).repr.injective
  ext b
  simp [Finsupp.single_apply, derivOfTensor_toTensor_basis_repr hf]

/-!

### C.1. Derivatives of tensors for distributions

-/
open InnerProductSpace
/-- The derivative of a tensor, as a tensor for distributions. -/
def derivOfDistTensor {M d} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] :
    ((SpaceTime d) →d[ℝ] M) →ₗ[ℝ] ((SpaceTime d) →d[ℝ] Lorentz.CoVector d ⊗[ℝ] M) where
  toFun f := {
    toFun ε := ∑ μ, (Lorentz.CoVector.basis μ) ⊗ₜ derivOfTempDist μ f ε
    map_add' ε1 ε2 := by
      simp [← Finset.sum_add_distrib, tmul_add]
    map_smul' a ε := by
      simp [← Finset.smul_sum, tmul_smul]
    cont := by
      refine continuous_finsetSum Finset.univ (fun μ _ => ?_)
      refine Continuous.comp' ?_ ?_
      · change Continuous (fun y => (Lorentz.CoVector.basis μ) ⊗ₜ y)
        obtain ⟨w,b,hb1⟩ := exists_orthonormalBasis ℝ M
        have h1 : ∀ (y : M), (Lorentz.CoVector.basis μ) ⊗ₜ y =
            ∑ i, ⟪b i, y⟫_ℝ • ((Lorentz.CoVector.basis μ) ⊗ₜ[ℝ] (b i)) := by
          intro y
          conv_lhs => rw [← OrthonormalBasis.sum_repr' b y]
          simp [tmul_sum]
        conv => enter [1, y]; rw [h1]
        fun_prop
      · fun_prop
  }
  map_add' f1 f2 := by
    ext ε
    simp [tmul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext ε
    simp [tmul_smul, Finset.smul_sum]

lemma derivOfDistTensor_apply {M d} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] (f : (SpaceTime d) →d[ℝ] M)
    (ε : 𝓢(SpaceTime d, ℝ)) :
    derivOfDistTensor f ε = ∑ μ, (Lorentz.CoVector.basis μ) ⊗ₜ derivOfTempDist μ f ε := by
  simp [derivOfDistTensor]

lemma derivOfDistTensor_equivariant {M : Type} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] [(realLorentzTensor d).Tensorial c M]
    (f : (SpaceTime d) →d[ℝ] M) (Λ : LorentzGroup d) :
    derivOfDistTensor (Λ • f) = Λ • derivOfDistTensor f := by
  ext ε
  rw [derivOfDistTensor_apply]
  conv_lhs =>
    enter [2, μ]
    rw [derivOfTempDist_comp_lorentz_action]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply]
    rw [tmul_sum]
    enter [2, ν]
    rw [← smul_tmul, lorentzGroup_smul_dist_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, ν]
    rw [← sum_tmul, ← Lorentz.CoVector.smul_basis, ← Tensorial.smul_prod]
  change _ = (TensorSpecies.Tensorial.smulLinearMap Λ) _
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, Function.comp_apply]
  rw [derivOfDistTensor_apply]
  simp [TensorSpecies.Tensorial.smulLinearMap_apply, map_sum]

lemma derivOfDistTensor_toTensor_basis_repr {M : Type} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] [(realLorentzTensor d).Tensorial c M]
    {f : (SpaceTime d) →d[ℝ] M}
    (ε : 𝓢(SpaceTime d, ℝ))
    (b : Tensor.ComponentIdx (Fin.append ![realLorentzTensor.Color.down] c)) :
    (Tensor.basis _).repr (Tensorial.toTensor (derivOfDistTensor f ε)) b =
    (Tensor.basis _).repr (Tensorial.toTensor
    (derivOfTempDist (Lorentz.CoVector.indexEquiv (ComponentIdx.prod b).1) f ε))
    (ComponentIdx.prod b).2 := by
  simp [derivOfDistTensor]
  conv_lhs =>
    enter [2, μ]
    rw [Tensorial.toTensor_tprod, Tensor.prodT_basis_repr_apply]
    simp [Lorentz.CoVector.toTensor_basis_eq_tensor_basis, Finsupp.single_apply]
  rw [Finset.sum_eq_single (Lorentz.CoVector.indexEquiv (ComponentIdx.prod b).1)]
  · simp
  · intro b' _ hb
    simp only [ite_eq_right_iff]
    intro hx
    exact absurd (CoVector.indexEquiv.eq_symm_apply.mp hx).symm hb
  · simp

/-!

## D. Pointwise and neighborhood rules for spacetime derivatives

Local algebraic, regularity, and symmetry properties of `SpaceTime.deriv` (`∂_ μ`) at a spacetime
point.

-/

/-- Two scalar fields that agree in a neighborhood of a spacetime point have equal partial
derivatives there. -/
lemma deriv_congr_nhds {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ}
    {x : SpaceTime d} (hfg : f =ᶠ[nhds x] g) :
    ∂_ μ f x = ∂_ μ g x := by
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, hfg.fderiv_eq]

/-- The spacetime partial derivative of a constant scalar field vanishes at every point. -/
lemma deriv_const_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) (x : SpaceTime d) :
    ∂_ μ (fun _ : SpaceTime d => c) x = 0 := by
  simp [SpaceTime.deriv_eq]

/-- Pointwise additivity of spacetime partial derivatives for differentiable scalar fields. -/
lemma deriv_add_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y + g y) x = ∂_ μ f x + ∂_ μ g x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_add hf hg, add_apply]

/-- Pointwise Leibniz product rule for spacetime partial derivatives on differentiable scalar
fields. -/
lemma deriv_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y * g y) x = ∂_ μ f x * g x + f x * ∂_ μ g x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Pointwise constant-multiple rule for spacetime partial derivatives on scalar fields. -/
lemma deriv_const_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : DifferentiableAt ℝ f x) :
    ∂_ μ (fun y => c * f y) x = c * ∂_ μ f x := by
  have h : HasFDerivAt (fun y : SpaceTime d => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [SpaceTime.deriv_eq, h.fderiv, SpaceTime.deriv_eq]
  simp

/-- Pointwise negation rule for spacetime partial derivatives on scalar fields. -/
lemma deriv_neg_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) (x : SpaceTime d) :
    ∂_ μ (fun y => -f y) x = -∂_ μ f x := by
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq]
  have hfun : (fun y : SpaceTime d => -f y) = -f := rfl
  rw [hfun, fderiv_neg]
  simp

/-- Pointwise linearity of spacetime partial derivatives over finite sums of differentiable scalar
fields. -/
lemma deriv_sum_at {d : ℕ} {ι : Type*} [Fintype ι] (μ : Fin 1 ⊕ Fin d)
    (F : ι → SpaceTime d → ℝ) {x : SpaceTime d}
    (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    ∂_ μ (fun y => ∑ i, F i y) x = ∑ i, ∂_ μ (F i) x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_sum (fun i _ => hF i), sum_apply]

/-- Chain rule along a single spacetime coordinate for a scalar field depending on one
coordinate. -/
lemma deriv_comp_coord {d : ℕ} (φ : ℝ → ℝ) (φ' : ℝ) (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d)
    (hφ : HasDerivAt φ φ' (x ν)) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y : SpaceTime d => φ (y ν)) x = φ' * (if μ = ν then 1 else 0) := by
  have hcoord : HasFDerivAt (fun y : SpaceTime d => y ν) (Lorentz.Vector.coordCLM ν) x :=
    (Lorentz.Vector.coordCLM ν).hasFDerivAt
  have h := hφ.hasFDerivAt.comp x hcoord
  have hfderiv : fderiv ℝ (fun y : SpaceTime d => φ (y ν)) x
      = ContinuousLinearMap.toSpanSingleton ℝ φ' ∘SL Lorentz.Vector.coordCLM ν := by
    simpa [Function.comp_def] using h.fderiv
  rw [SpaceTime.deriv_eq, hfderiv]
  have hb : (Lorentz.Vector.coordCLM ν) (Lorentz.Vector.basis μ) =
      if μ = ν then (1 : ℝ) else 0 := by
    rw [Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
  simp [hb]

/-- A spacetime coordinate function differentiates to the Kronecker delta in its own slot. -/
lemma deriv_apply_self {d : ℕ} (ν μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    ∂_ μ (fun y : SpaceTime d => y ν) x = if μ = ν then 1 else 0 := by
  have h := deriv_comp_coord (fun s : ℝ => s) 1 ν x (hasDerivAt_id (x ν)) μ
  simpa using h

/-- Two-coordinate chain rule: a scalar field depending on two spacetime coordinates differentiates
to the sum of its one-variable partial derivatives along those two directions. -/
lemma deriv_comp_coord_pair {d : ℕ} (F : ℝ → ℝ → ℝ) (ν ν' : Fin 1 ⊕ Fin d) (x : SpaceTime d)
    (hνν' : ν ≠ ν')
    (hf : DifferentiableAt ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x)
    (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y : SpaceTime d => F (y ν) (y ν')) x =
      (if μ = ν then _root_.deriv (fun s : ℝ => F s (x ν')) (x ν) else 0) +
        (if μ = ν' then _root_.deriv (fun t : ℝ => F (x ν) t) (x ν') else 0) := by
  have hcoord : ∀ t : ℝ, (x + t • Lorentz.Vector.basis μ) ν =
      x ν + t * (if μ = ν then 1 else 0) := by
    intro t
    simp [Lorentz.Vector.basis_apply]
  have hcoord' : ∀ t : ℝ, (x + t • Lorentz.Vector.basis μ) ν' =
      x ν' + t * (if μ = ν' then 1 else 0) := by
    intro t
    simp [Lorentz.Vector.basis_apply]
  have hline : fderiv ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x
        (Lorentz.Vector.basis μ) =
      _root_.deriv (fun t : ℝ =>
        F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) 0 := by
    have hpathD : HasDerivAt (fun t : ℝ => x + t • Lorentz.Vector.basis μ)
        (Lorentz.Vector.basis μ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Lorentz.Vector.basis μ)).const_add x
    have hfx : HasFDerivAt (fun y : SpaceTime d => F (y ν) (y ν'))
        (fderiv ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x)
        (x + (0 : ℝ) • Lorentz.Vector.basis μ) := by
      simpa using hf.hasFDerivAt
    have hline_deriv := (hfx.comp_hasDerivAt 0 hpathD).deriv
    have hfun : ((fun y : SpaceTime d => F (y ν) (y ν')) ∘
        fun t : ℝ => x + t • Lorentz.Vector.basis μ) =
        fun t : ℝ => F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0) := by
      funext t
      simp [hcoord t, hcoord']
    rw [hfun] at hline_deriv
    exact hline_deriv.symm
  rw [SpaceTime.deriv_eq, hline]
  by_cases h1 : μ = ν
  · have h2 : ¬ (μ = ν') := fun h => hνν' (h1.symm.trans h)
    rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    have hfun : (fun t : ℝ =>
        F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
        fun t : ℝ => F (x ν + t) (x ν') := by
      funext t
      simp [h1, hνν']
    rw [hfun]
    have hshift : (fun t : ℝ => F (x ν + t) (x ν')) =
        fun t : ℝ => F (t + x ν) (x ν') := by
      funext t
      rw [add_comm]
    rw [hshift]
    simpa using _root_.deriv_comp_add_const (f := fun y : ℝ => F y (x ν'))
      (a := x ν) (x := (0 : ℝ))
  · by_cases h2 : μ = ν'
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      have hfun : (fun t : ℝ =>
          F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
          fun t : ℝ => F (x ν) (x ν' + t) := by
        funext t
        simp [h2, Ne.symm hνν']
      rw [hfun]
      have hshift : (fun t : ℝ => F (x ν) (x ν' + t)) =
          fun t : ℝ => F (x ν) (t + x ν') := by
        funext t
        rw [add_comm]
      rw [hshift]
      simpa using _root_.deriv_comp_add_const (f := fun y : ℝ => F (x ν) y)
        (a := x ν') (x := (0 : ℝ))
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      have hfun : (fun t : ℝ =>
          F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
          fun _ : ℝ => F (x ν) (x ν') := by
        funext t
        simp [h1, h2]
      rw [hfun]
      simp

/-- A scalar field that is `C²` at a spacetime point has differentiable first partial derivatives
there. -/
lemma deriv_differentiableAt {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (∂_ μ f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

/-- Adding two locally `C²` scalar fields commutes with a repeated spacetime partial
derivative. -/
lemma deriv_deriv_add_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∂_ μ (∂_ μ (fun y => f y + g y)) x = ∂_ μ (∂_ μ f) x + ∂_ μ (∂_ μ g) x := by
  have hcongr : ∂_ μ (fun y => f y + g y) =ᶠ[nhds x]
      fun y => ∂_ μ f y + ∂_ μ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact deriv_add_at μ (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  rw [deriv_congr_nhds μ hcongr,
    deriv_add_at μ (deriv_differentiableAt μ hf) (deriv_differentiableAt μ hg)]

/-- Mixed second spacetime partial derivatives of a locally `C²` scalar field commute at a point
(local Schwarz symmetry). -/
lemma deriv_comm_at {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : ContDiffAt ℝ 2 f x) :
    ∂_ μ (∂_ ν f) x = ∂_ ν (∂_ μ f) x := by
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∂_ ν f = fun y => fderiv ℝ f y (Lorentz.Vector.basis ν) := rfl
  have h2 : ∂_ μ f = fun y => fderiv ℝ f y (Lorentz.Vector.basis μ) := rfl
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, h1, h2]
  rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv,
    (hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
  simp only [ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Pointwise difference rule for spacetime partial derivatives on differentiable scalar fields. -/
lemma deriv_sub_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y - g y) x = ∂_ μ f x - ∂_ μ g x := by
  have h : (fun y => f y - g y) = fun y => f y + -g y := by
    funext y
    ring
  rw [h, deriv_add_at (μ := μ) (f := f) (g := fun y => -g y) hf hg.neg, SpaceTime.deriv_neg_at]
  ring

/-- Pointwise cube rule for spacetime partial derivatives on differentiable scalar fields. -/
lemma deriv_cube_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {φ : SpaceTime d → ℝ} {x : SpaceTime d}
    (hφD : DifferentiableAt ℝ φ x) :
    ∂_ μ (fun y => φ y ^ 3) x = 3 * φ x ^ 2 * ∂_ μ φ x := by
  have hsq : DifferentiableAt ℝ (fun y => φ y * φ y) x := hφD.mul hφD
  have hfun : (fun y => φ y ^ 3) = fun y => φ y * (φ y * φ y) := by
    funext y
    ring
  rw [hfun, deriv_mul_at μ hφD hsq, deriv_mul_at μ hφD hφD]
  ring

/-- Pointwise reciprocal rule for spacetime partial derivatives of a nonvanishing differentiable
scalar field. -/
lemma deriv_inv_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {φ : SpaceTime d → ℝ} {x : SpaceTime d}
    (hφD : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) :
    ∂_ μ (fun y => (φ y)⁻¹) x = -∂_ μ φ x * (φ x)⁻¹ * (φ x)⁻¹ := by
  have hinvD : DifferentiableAt ℝ (fun y => (φ y)⁻¹) x := hφD.inv hφ
  have hne : ∀ᶠ y in nhds x, φ y ≠ 0 := hφD.continuousAt.eventually_ne hφ
  have hone : (fun y => φ y * (φ y)⁻¹) =ᶠ[nhds x] fun _ => (1 : ℝ) :=
    hne.mono fun y hy => mul_inv_cancel₀ hy
  have hzero : ∂_ μ (fun y => φ y * (φ y)⁻¹) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds μ hone]
    exact SpaceTime.deriv_const_at μ 1 x
  rw [SpaceTime.deriv_mul_at μ hφD hinvD] at hzero
  field_simp at hzero ⊢
  linarith

/-- Pointwise quotient rule for spacetime partial derivatives of differentiable scalar fields with
a nonvanishing denominator. -/
lemma deriv_div_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    ∂_ μ (fun y => f y / g y) x = (∂_ μ f x * g x - f x * ∂_ μ g x) / g x ^ 2 := by
  have hdiv : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by
    funext y
    rw [div_eq_mul_inv]
  rw [hdiv]
  rw [SpaceTime.deriv_mul_at (g := fun y => (g y)⁻¹) μ hf (hg.inv hgx)]
  rw [SpaceTime.deriv_inv_at μ hg hgx]
  rw [div_eq_mul_inv, pow_two]
  field_simp
  ring

/-!

## E. The coordinates of a spacetime as smooth functions

A coordinate is the evaluation functional of the module `SpaceTime d`, which is a continuous linear
map, so its differentiability and smoothness hold everywhere without extra hypotheses.

-/

/-- Every coordinate of a spacetime is differentiable everywhere. -/
lemma differentiableAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    DifferentiableAt ℝ (fun y : SpaceTime d => y ν) x :=
  (Lorentz.Vector.coordCLM ν).differentiableAt

/-- Every coordinate of a spacetime is smooth to every order. -/
lemma contDiff_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) :
    ContDiff ℝ n (fun y : SpaceTime d => y ν) :=
  (Lorentz.Vector.coordCLM ν).contDiff

/-- Every coordinate of a spacetime is smooth to every order at every point. -/
lemma contDiffAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) (x : SpaceTime d) :
    ContDiffAt ℝ n (fun y : SpaceTime d => y ν) x :=
  (contDiff_coord ν n).contDiffAt

end SpaceTime

end
