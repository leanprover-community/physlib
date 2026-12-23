/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Flat
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality

/-!
# Pseudo-Riemannian metrics and curvature: definitions

This file defines the curvature tensor of a connection on a vector bundle; on a manifold whose
tangent spaces carry a pseudo-inner product, the Ricci, sectional and scalar curvatures, constant
curvature and the Einstein tensor of a connection; the connections compatible with a
pseudo-Riemannian bundle metric, the Levi-Civita connections of a pseudo-Riemannian manifold and a
choice of one; and Einstein's equation and the Einstein condition of the metric, read on its
Levi-Civita connection.

## i. Overview

Positivity is assumed nowhere: the metric is a fibrewise
`PseudoInnerProductSpace`, and Riemannian metrics are the special case. The theory is in the files
that import it.

* `CovariantDerivative.curvatureTensor`: the continuous trilinear map through which `R(X, Y)σ`
  factors at a point.
* `CovariantDerivative.ricci`: `Ric(u, v) = tr (w ↦ R(w, u)v)`.
* `CovariantDerivative.sectionalCurvature`: `⟪R(v, w)w, v⟫ / (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)`.
* `CovariantDerivative.HasConstantCurvatureAt`, `CovariantDerivative.HasConstantCurvature`:
  every nondegenerate plane has sectional curvature `K`, at a point and at every point.
* `CovariantDerivative.scalarCurvature`: the metric trace of the Ricci curvature.
* `CovariantDerivative.einsteinTensor`: `G = Ric - (scal / 2) g`.
* `CovariantDerivative.derivPseudoMetricTensor`: the tensor
  `(X, σ, τ) ↦ X ⟪σ, τ⟫ - ⟪∇_X σ, τ⟫ - ⟪σ, ∇_X τ⟫` of a connection on a pseudo-Riemannian bundle.
* `CovariantDerivative.IsPseudoMetricCompatible`: the connection is compatible with the metric,
  its `derivPseudoMetricTensor` vanishes.
* `CovariantDerivative.IsPseudoLeviCivitaConnection`: a connection on `TM` is compatible with the
  metric and torsion-free.
* `CovariantDerivative.pseudoLeviCivitaConnection`: a Levi-Civita connection, constructed from the
  Koszul formula through `PseudoInnerProductSpace.sharpL`.
* `PseudoRiemannian.SatisfiesEinstein`: Einstein's equation `G + Λ g = κ T` of the metric.
* `PseudoRiemannian.IsEinstein`: the Einstein condition `Ric = c g` of the metric.

**Implementation notes**

These definitions share one module, in dependency order, so that the module states Einstein's
equation of a metric by itself; the lemmas about them are in the files that import it. Indices are
raised with `PseudoInnerProductSpace.sharpL`.

**Conventions**

`R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`, the negative of O'Neill's `R_{XY}`; the Ricci and
scalar curvatures agree with his.

## ii. Key results

* `curvatureTensor`
* `pseudoLeviCivitaConnection`
* `SatisfiesEinstein`
* `IsEinstein`

## iii. Table of contents

- A. Curvature
- B. Metric connections
- C. The Levi-Civita connection
- D. Einstein's equation of the metric

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3 and Chapter 12.
-/

@[expose] public section

/-!
## A. Curvature
-/

section Curvature

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

/-- The *curvature tensor* at `x`, the continuous trilinear map through which the commutator
`R(X, Y)σ` factors at `x`. -/
noncomputable def curvatureTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x := by
  refine TensorialAt.mkHom₃OfContMDiff (I := I) (F := E) (F' := E) (F'' := F)
    (n := 1) (m := 1) (k := 2) (fun X Y σ ↦ cov.curvature X Y σ x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro Y σ hY hσ f X hf hX
    exact cov.curvature_smul_left
      (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hσ
  · intro Y σ hY hσ X X' hX hX'
    exact cov.curvature_add_left
      (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ f Y hf hY
    exact cov.curvature_smul_right
      (hf.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ Y Y' hY hY'
    exact cov.curvature_add_right
      (hY.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp)) hσ
  · intro X Y hX hY f σ hf hσ
    exact cov.curvature_smul_section hf hσ
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  · intro X Y hX hY σ σ' hσ hσ'
    exact cov.curvature_add_section hσ hσ'
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))

end Tensor

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *Ricci curvature* `Ric(u, v) = tr (w ↦ R(w, u)v)`, the trace in the first and output
slots of the curvature tensor: O'Neill's Definition 3.51, with his sign. -/
noncomputable def ricci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let R₂ := ContinuousLinearMap.coeLM ℝ ∘ₗ (cov.curvatureTensor x).toLinearMap
  let R₃ := R₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  let perm := LinearMap.lflip.toLinearMap ∘ₗ R₃.flip
  let ric := perm.compr₂ (LinearMap.trace ℝ (TangentSpace I x))
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ric).toContinuousLinearMap

end Ricci

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *sectional curvature* `⟪R(v, w)w, v⟫ / (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)` of two tangent vectors
(O'Neill, Lemma 3.39). It depends only on the plane spanned by `v, w` for a metric connection;
on a degenerate pair it takes the junk value `0`. -/
noncomputable def sectionalCurvature (x : M) (v w : TangentSpace I x) : ℝ :=
  pseudoInner ℝ (cov.curvatureTensor x v w w) v /
    (pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2)

/-- The connection has *constant curvature `K` at `x`*: every nondegenerate tangent plane at `x`
has sectional curvature `K` (O'Neill, Chapter 3, before Corollary 3.43). Any connection with
`R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at `x` has it
(`CovariantDerivative.hasConstantCurvatureAt_of_curvatureTensor_eq`); for a torsion-free metric
connection it is that formula
(`CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvatureAt_iff_curvatureTensor_eq`). -/
def HasConstantCurvatureAt (K : ℝ) (x : M) : Prop :=
  ∀ v w : TangentSpace I x, pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2 ≠ 0 →
    cov.sectionalCurvature x v w = K

/-- *Constant curvature `K`*: every nondegenerate tangent plane has sectional curvature `K`. -/
def HasConstantCurvature (K : ℝ) : Prop :=
  ∀ x, cov.HasConstantCurvatureAt K x

/-- The *scalar curvature*, the metric trace of Ricci curvature through the inverse metric. -/
noncomputable def scalarCurvature (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap

/-- The _Einstein tensor_ `G = Ric - (scal / 2) g` (O'Neill, Definition 12.1), a field of
bilinear forms of the same type as `ricci`. -/
noncomputable def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.ricci x - ((cov.scalarCurvature x / 2) • PseudoInnerProductSpace.pseudoInnerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

end Metric

end CovariantDerivative

end Curvature

open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff

/-!
## B. Metric connections
-/

section Metric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V]

local notation "⟪" σ ", " τ "⟫" => fun x ↦ pseudoInner ℝ (σ x) (τ x)

namespace CovariantDerivative

variable (cov : CovariantDerivative I F V)

/-- The function defining the compatibility tensor for `∇` w.r.t. `g`:
prefer using `derivPseudoMetricTensor` instead -/
noncomputable def derivPseudoMetricTensorAux (σ τ : Π x : M, V x) (x : M) : TangentSpace I
    x →L[ℝ] ℝ :=
  d% ⟪σ, τ⟫ x - pseudoInnerSL (E := (V x)) (τ x) ∘L cov σ x - pseudoInnerSL (E := (V x)) (σ x) ∘L
    cov τ x

/-- `derivPseudoMetricTensorAux` evaluated on a tangent vector. -/
@[simp]
lemma derivPseudoMetricTensorAux_apply (σ τ : Π x : M, V x) {x : M} (X₀ : TangentSpace I x) :
    derivPseudoMetricTensorAux I cov σ τ x X₀ =
      d% ⟪σ, τ⟫ x X₀ - pseudoInner ℝ (cov σ x X₀) (τ x) - pseudoInner ℝ (σ x) (cov τ x X₀) := by
  rw [real_pseudoInner_comm (τ x) (cov σ x X₀)]
  simp [derivPseudoMetricTensorAux, ← PseudoInnerProductSpace.pseudoInnerSL_apply]

variable [VectorBundle ℝ F V] [IsContMDiffPseudoRiemannianBundle I 1 F V] {x : M}

/-- `derivPseudoMetricTensorAux` is tensorial in the first section. -/
lemma tensorial_derivPseudoMetricTensorAux₁ (τ : Π x, V x) (hτ : MDiffAt (T% τ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov · τ x) x where
  smul hf hσ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hσ hf, pseudoInner_add_left]
    ring
  add hσ hσ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ'.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.add hσ hσ', pseudoInner_add_left]
    ring

/-- `derivPseudoMetricTensorAux` is tensorial in the second section. -/
lemma tensorial_derivPseudoMetricTensorAux₂ (σ : Π x, V x) (hσ : MDiffAt (T% σ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov σ · x) x where
  smul hf hτ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hτ hf, pseudoInner_add_right,
      pseudoInner_smul_right]
    ring
  add hτ hτ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ.pseudoInner_bundle hτ'),
      cov.isCovariantDerivativeOnUniv.add hτ hτ', pseudoInner_add_right]
    ring

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- The tensor `(X, σ, τ) ↦ X g(σ, τ) - g(∇_X σ, τ) - g(σ, ∇_X τ)` defining when a connection
`∇` on a pseudo-Riemannian bundle `(M, V)` is compatible with the metric `g`. -/
noncomputable def derivPseudoMetricTensor [FiniteDimensional ℝ F] (x : M) :
    V x →L[ℝ] V x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  TensorialAt.mkHom₂ (derivPseudoMetricTensorAux I cov · · x) _
    (tensorial_derivPseudoMetricTensorAux₁ I cov) (tensorial_derivPseudoMetricTensorAux₂ I cov)

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- Predicate saying that a connection `∇` on a pseudo-Riemannian bundle `(V, g)` is compatible
with the ambient metric, i.e. for all differentiable vector fields `X` on `M` and sections `σ` and
`τ` of `V`, we have `X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩`. -/
def IsPseudoMetricCompatible [FiniteDimensional ℝ F] : Prop :=
  derivPseudoMetricTensor cov = fun _ ↦ 0

end CovariantDerivative

end Metric

/-!
## C. The Levi-Civita connection
-/

section funpropsetup
-- In the medium term, `fun_prop` should support `MDifferentiable`, `ContMDiff` and friends fully.
-- This will require adding a custom discharger for models with corners.
-- In the mean-time, add the following attributes in this file, as they are too useful to not use.

attribute [fun_prop] MDifferentiable MDifferentiableAt
  MDifferentiable.add MDifferentiableAt.add
  mdifferentiableAt_fun_add_section MDifferentiableAt.fun_smul_section

end funpropsetup

section LeviCivita

open FiberBundle Function VectorField

section Injective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A tangent vector at `x` is uniquely determined by its pairing with differentiable
vector fields -/
lemma injective_inner_mdifferentiableAt_vectorField (x : M) :
    Function.Injective
      (fun X₀ : TangentSpace I x ↦
        fun (Z : Π x, TangentSpace I x) (_ : MDiffAt (T% Z) x) ↦ pseudoInner ℝ X₀ (Z x)) :=
  injective_inner_mdifferentiableAt_section (E := TangentSpace I) I E x

end Injective

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

variable
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {X X' X'' Y Y' Y'' Z Z' : Π x : M, TangentSpace I x}

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

variable [IsContMDiffPseudoRiemannianBundle I 1 E (fun (x : M) ↦ TangentSpace I x)]

local notation "⟪" X ", " Y "⟫" => fun x ↦ pseudoInner ℝ (X x) (Y x)

/- TODO: The next two lemmas are workarounds for some version of
https://github.com/leanprover/lean4/issues/9077 (Instance synthesis sees through type synonyms).
They should be removed when that issue will be fully solved. -/

variable {I} in
/-- The pairing of two differentiable vector fields is differentiable. -/
@[fun_prop] lemma _root_.MDifferentiable.pseudoInner_bundle' {X Y : Π x : M, TangentSpace I x}
    (hX : MDiff (T% X)) (hY : MDiff (T% Y)) : MDiff ⟪X, Y⟫ :=
  MDifferentiable.pseudoInner_bundle hX hY

variable {I} in
/-- The pairing of two vector fields differentiable at `x` is differentiable at `x`. -/
@[fun_prop] lemma _root_.MDifferentiableAt.pseudoInner_bundle' {x : M}
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt ⟪X, Y⟫ x :=
  MDifferentiableAt.pseudoInner_bundle hX hY

namespace CovariantDerivative

variable {x : M}

/-- A covariant derivative on the tangent bundle `TM` of a pseudo-Riemannian manifold is called a
**Levi-Civita connection** if it is torsion-free and compatible with `g`.
Note that the bundle metric on `TM` is implicitly hidden in this definition.
-/
structure IsPseudoLeviCivitaConnection [FiniteDimensional ℝ E] : Prop where
  isPseudoMetricCompatible : cov.IsPseudoMetricCompatible (M := M) (V := TangentSpace I)
  torsion : cov.torsion = 0

variable [FiniteDimensional ℝ E]

variable (X Y Z) in
/-- Auxiliary quantity for the construction of the Levi-Civita connection:
If `∇` is the Levi-Civita connection on `TM`, this formula will express `⟨∇ X Y, Z⟩`. -/
noncomputable def leviCivitaAuxInner (x : M) : ℝ :=
  (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
  - ⟪Y, VectorField.mlieBracket I X Z⟫ x
  - ⟪Z, VectorField.mlieBracket I Y X⟫ x
  + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2

/-- `leviCivitaAuxInner` is tensorial with respect to its first argument. -/
lemma tensorialAt_leviCivitaAuxInner₁
    (x : M) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (leviCivitaAuxInner I · Y Z x) x where
  smul hf hX := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      real_pseudoInner_comm]
    ring
  add hX₁ hX₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mlieBracket_add_right, mlieBracket_add_left,
      mvfderiv_fun_add]
    ring

/-- `leviCivitaAuxInner` is tensorial with respect to its third argument. -/
lemma tensorialAt_leviCivitaAuxInner₃
    (x : M) (hY : MDiffAt (T% Y) x) (hX : MDiffAt (T% X) x) :
    TensorialAt I E (leviCivitaAuxInner I X Y · x) x where
  smul hf hZ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_smul_right, mlieBracket_smul_left,
      mvfderiv_fun_mul,
      real_pseudoInner_comm]
    ring
  add hZ₁ hZ₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_add_right, mlieBracket_add_left,
      mvfderiv_fun_add]
    ring

/-- Almost the function underlying our construction of the Levi-Civita connection:
this is the desired `(1,1)`-tensor, but without considerations to the junk value when
applied to non-differentiable vector fields. -/
noncomputable def leviCivitaAuxOfMDiffAt (hY : MDiffAt (T% Y) x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -- Use the musical isomorphism `♯` to produce a candidate `∇ Y` as a `(1,1)`-tensor
  -- (rather than a `2`-tensor). Only nondegeneracy of the form is used, through
  -- `sharpL`.
  sharpL (TangentSpace I x) ∘L
    (TensorialAt.mkHom₂ _ (x := x)
      (fun _Z hZ ↦ tensorialAt_leviCivitaAuxInner₁ _ _ hY hZ)
      (fun _X hX ↦ tensorialAt_leviCivitaAuxInner₃ _ _ hY hX))

open scoped Classical in
/-- The function underlying our construction of the Levi-Civita connection on `(M,g)` -/
noncomputable def leviCivitaAux
    (Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  if hY : MDiffAt (T% Y) x then leviCivitaAuxOfMDiffAt I hY else 0

/-- `leviCivitaAux` is a covariant derivative on `TM`. -/
lemma isCovariantDerivativeOn_leviCivitaAux :
    IsCovariantDerivativeOn E (leviCivitaAux I (M := M)) where
  add {Y Y'} x hY hY' _ := by
    apply injective_eval_mdifferentiableAt_vectorField; ext X hX
    apply injective_inner_mdifferentiableAt_vectorField; ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, TensorialAt.mkHom₂_apply,
      leviCivitaAuxOfMDiffAt, leviCivitaAuxInner, mvfderiv_fun_add,
      mlieBracket_add_left, mlieBracket_add_right]
    ring
  leibniz {Y f x} hY hf _ := by
    apply injective_eval_mdifferentiableAt_vectorField; ext X hX
    apply injective_inner_mdifferentiableAt_vectorField; ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, leviCivitaAuxOfMDiffAt,
      TensorialAt.mkHom₂_apply, leviCivitaAuxInner, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      real_pseudoInner_comm]
    ring

variable (M) in
/-- A choice of Levi-Civita connection on the tangent bundle `TM` of a pseudo-Riemannian manifold
`(M, g)`: this is unique up to the value on non-differentiable vector fields.
If you know the Levi-Civita connection already, you can use `IsPseudoLeviCivitaConnection` instead.
-/
noncomputable def pseudoLeviCivitaConnection :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun := leviCivitaAux I
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_leviCivitaAux I

end CovariantDerivative

end LeviCivita

/-!
## D. Einstein's equation of the metric
-/

namespace PseudoRiemannian

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- _Einstein's equation of the metric_ `G + Λ g = κ T` (O'Neill 12.3, with `Λ`), for a field `T`
of bilinear forms (the stress-energy tensor), a cosmological constant `Λ` and a coupling `κ`
(`κ = 8πG` in physical units): the equation of its Levi-Civita connection. Every
metric-compatible torsion-free connection has the same Einstein tensor
(`CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq`). The binder is the weakest
that names it, a `C¹` Levi-Civita connection; instances supply it for a `C²` metric on a `C³`
manifold and for smooth data. The vacuum equation is the case `T = 0`, where `κ` plays no role
(`PseudoRiemannian.satisfiesEinstein_zero_iff`). -/
def SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, (pseudoLeviCivitaConnection I M).einsteinTensor x +
    (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • T x

variable (I M) in
/-- An _Einstein metric_ with Einstein constant `c` (O'Neill, Exercise 3.21; Besse, *Einstein
Manifolds*, Definition 1.95): its Ricci curvature is `c g` everywhere. It gives the vacuum
equation with `Λ = (n - 2) c / 2` (`PseudoRiemannian.IsEinstein.satisfiesEinstein`), and outside
dimension two is equivalent to it (`PseudoRiemannian.satisfiesEinstein_zero_iff_isEinstein`). -/
def IsEinstein (c : ℝ) : Prop :=
  ∀ x : M, (pseudoLeviCivitaConnection I M).ricci x = c • PseudoInnerProductSpace.pseudoInnerSL

end PseudoRiemannian
