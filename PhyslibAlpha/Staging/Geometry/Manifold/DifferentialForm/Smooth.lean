module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Staging.LinearAlgebra.BilinearMap.Multilinear
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Staging.Topology.VectorBundle.ContinuousAlternatingMap
import PhyslibAlpha.Staging.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.FiberBundle.Basic
public import PhyslibAlpha.Staging.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import PhyslibAlpha.Staging.Topology.Algebra.Module.FiniteDimension

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {k : ℕ}

/-- A rough bundle-valued form has `C^n` regularity when its graph is a `C^n` section of the
alternating bundle with fibres `TangentSpace I x [⋀^Fin k]→L[ℝ] V x`; `n = ∞` gives smoothness. -/

def IsSmoothBundleForm (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] (n : WithTop ℕ∞) (φ : RoughBundleForm I M V k) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x))

/-- The defining characterization of `IsSmoothBundleForm`. -/

theorem isSmoothBundleForm_def [IsManifold I 1 M] (n : WithTop ℕ∞)
    (φ : RoughBundleForm I M V k) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) n φ ↔
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  Iff.rfl

private lemma smoothSection_zero [IsManifold I 1 M] :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞)
      (0 : RoughBundleForm I M V k) := by
  exact contMDiff_zeroSection ℝ (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x)

private lemma smoothSection_add [IsManifold I 1 M]
    {φ ψ : RoughBundleForm I M V k}
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ)
    (hψ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) ψ) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) (φ + ψ) := by
  let sφ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨φ, hφ⟩
  let sψ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨ψ, hψ⟩
  rw [isSmoothBundleForm_def]
  convert (sφ + sψ).contMDiff using 1

private lemma smoothSection_smul [IsManifold I 1 M] (c : ℝ)
    {φ : RoughBundleForm I M V k}
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ) :
    IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) (c • φ) := by
  let sφ : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] F) ∞
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V x) :=
    ⟨φ, hφ⟩
  rw [isSmoothBundleForm_def]
  convert (c • sφ).contMDiff using 1

/-- The submodule of smooth `V`-valued rough `k`-forms. -/

def smoothBundleForms (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] (k : ℕ) :
    Submodule ℝ (RoughBundleForm I M V k) where
  carrier := {φ | IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ}
  zero_mem' := smoothSection_zero (I := I) (V := V) (k := k)
  add_mem' := fun hφ hψ ↦ smoothSection_add (I := I) (V := V) (k := k) hφ hψ
  smul_mem' := fun c _φ hφ ↦ smoothSection_smul (I := I) (V := V) (k := k) c hφ

/-- Membership in `smoothBundleForms` is exactly smoothness of the corresponding section. -/

@[simp] theorem mem_smoothBundleForms [IsManifold I 1 M] {φ : RoughBundleForm I M V k} :
    φ ∈ smoothBundleForms (I := I) F V k ↔
      IsSmoothBundleForm (I := I) (F := F) (V := V) (k := k) (n := ∞) φ :=
  Iff.rfl

/-- A smooth bundle-valued differential `k`-form. -/

abbrev SmoothBundleForm (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] (k : ℕ) : Type _ :=
  ↥(smoothBundleForms (I := I) F V k)

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

end SmoothBundleForm

namespace SmoothBundleForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- Evaluation of a smooth bundle-valued two-form on an ordered pair of tangent vectors returns
the value in the fibre over the base point. -/

def eval₂ (φ : SmoothBundleForm I F V 2) (x : M) (v w : TangentSpace I x) : V x :=
  φ.1 x ![v, w]

@[simp]

theorem eval₂_apply (φ : SmoothBundleForm I F V 2) (x : M)
    (v w : TangentSpace I x) :
    φ.eval₂ x v w = φ.1 x ![v, w] :=
  by simp [eval₂]

section Evaluation

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

end Evaluation

end SmoothBundleForm

section FixedCoefficients

/-- A fixed-coefficient rough form is `C^n` when it is a `C^n` section of the existing
alternating tangent bundle. Degree and coefficient space are inferred from the form. -/

def IsSmoothForm (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (n : WithTop ℕ∞) (φ : RoughForm I M F k) : Prop :=
  IsSmoothBundleForm (I := I) (F := F) (V := Bundle.Trivial M F) (k := k) n φ

/-- The fixed-coefficient regularity predicate is the existing section regularity predicate. -/

theorem isSmoothForm_def [IsManifold I 1 M] (n : WithTop ℕ∞) (φ : RoughForm I M F k) :
    IsSmoothForm I n φ ↔
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  Iff.rfl

/-- A regular fixed-coefficient form is a regular section of the alternating bundle. -/

theorem IsSmoothForm.contMDiff [IsManifold I 1 M] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) :=
  (isSmoothForm_def n φ).mp hφ

/-- A smooth fixed-coefficient rough form lies in the smooth bundle-form submodule. -/

theorem IsSmoothForm.mem_smoothBundleForms [IsManifold I 1 M] {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I ∞ φ) : φ ∈ smoothBundleForms I F (Bundle.Trivial M F) k :=
  TauCeti.mem_smoothBundleForms.mpr
    ((isSmoothBundleForm_def ∞ φ).mpr ((isSmoothForm_def ∞ φ).mp hφ))

/-- A smooth fixed-coefficient differential `k`-form. -/

abbrev SmoothForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) : Type _ :=
  SmoothBundleForm I F (Bundle.Trivial M F) k

namespace SmoothForm

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- The underlying rough form of a smooth form is a smooth bundle section. -/

theorem isSmoothBundleForm (φ : SmoothForm I M F k) :
    IsSmoothBundleForm (I := I) (F := F) (V := Bundle.Trivial M F) (n := ∞) φ.1 :=
  mem_smoothBundleForms.mp φ.2

/-- The section underlying a smooth form is smooth. -/

theorem contMDiff (φ : SmoothForm I M F k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ.1 x)) :=
  (isSmoothBundleForm_def ∞ φ.1).mp φ.isSmoothBundleForm

/-- The section underlying a smooth form is differentiable at every point. -/

theorem mdifferentiableAt (φ : SmoothForm I M F k) (x : M) :
    MDiffAt (fun x ↦
      (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ.1 x) :
        TotalSpace (E [⋀^Fin k]→L[ℝ] F)
          (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Bundle.Trivial M F x))) x :=
  φ.contMDiff.mdifferentiableAt (by simp)

section Evaluation

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

end Evaluation

/-- The algebraic bilinear form represented by the value of a real degree-two smooth form.

This generalizes `SmoothTwoForm.bilinFormAt` from
`TauCeti.Geometry.Manifold.TwoForm.Basic`.  The view interoperates with APIs phrased in terms of
`LinearMap.BilinForm`, including the symplectic constructions. -/

def bilinFormAt (φ : SmoothForm I M ℝ 2) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  MultilinearMap.toBilinMap (φ.1 x).toMultilinearMap

@[simp]

theorem bilinFormAt_apply (φ : SmoothForm I M ℝ 2) (x : M) (v w : TangentSpace I x) :
    φ.bilinFormAt x v w = φ.eval₂ x v w :=
  by simp [bilinFormAt, SmoothBundleForm.eval₂]

/-- The bilinear form represented by a degree-two smooth form is alternating. -/

theorem isAlt_bilinFormAt (φ : SmoothForm I M ℝ 2) (x : M) :
    (φ.bilinFormAt x).IsAlt := by
  apply MultilinearMap.isAlt_toBilinMap
  intro v
  exact (φ.1 x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one

section SectionView

variable {k : ℕ}

end SectionView

end SmoothForm

end FixedCoefficients

end TauCeti

end
