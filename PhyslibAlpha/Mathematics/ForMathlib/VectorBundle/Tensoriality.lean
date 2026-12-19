/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.Notation

/-!
# Tensoriality on sections of prescribed regularity

Over a complete field, an operation on sections of a finite-rank vector bundle which is additive
and linear over scalar functions on `C^n` section germs at `x` depends only on the value of the
section at `x`, and factors uniquely through a continuous linear map on the fibre.

## i. Overview

The regularity
`n : ℕ∞ω` is arbitrary, `0`, `∞` and `ω` included. Neither the bundle nor the manifold needs any
regularity: everything is computed in the preferred trivialization at the point. Operations of two
and three arguments, with a regularity for each argument, factor in the same way.

* `TensorialAt.mkHomOfContMDiff`: the continuous linear map on the fibre defined by an operation
  tensorial on `C^n` germs.
* `TensorialAt.mkHom₂OfContMDiff`, `TensorialAt.mkHom₃OfContMDiff`: the same for operations of two
  and three arguments.

**Implementation notes**

`TensorialAt` asks the two laws on all differentiable germs and `TensorialAt.pointwise` asks for a
`C¹` bundle; here the laws are asked only on `C^n` germs, which is what curvature satisfies, and the
bundle need not be smooth.

## ii. Key results

* `TensorialAt.pointwise_of_contMDiff`: an operation tensorial on `C^n` germs depends only on the
  value of the section at the point.
* `TensorialAt.mkHomOfContMDiff_apply`, `TensorialAt.eq_mkHomOfContMDiff`: the factorization
  agrees with the operation on `C^n` germs, and is unique.
* `TensorialAt.mkHomOfContMDiff_eq_mkHom`: for an operation satisfying `TensorialAt`, it is
  `TensorialAt.mkHom`.

## iii. Table of contents

- A. Tensoriality on sections of prescribed regularity

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Tensoriality on sections of prescribed regularity
-/

public section

open Bundle FiberBundle Module
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {A : Type*} [AddCommGroup A] [Module 𝕜 A]
  {n : ℕ∞ω} {Φ : (Π x : M, V x) → A} {x : M}

namespace TensorialAt

variable
  (hsmul : ∀ {f : M → 𝕜} {σ : Π x : M, V x},
    CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) = f x • Φ σ)
  (hadd : ∀ {σ τ : Π x : M, V x},
    CMDiffAt n (T% σ) x → CMDiffAt n (T% τ) x → Φ (σ + τ) = Φ σ + Φ τ)

omit [VectorBundle 𝕜 F V] in
include hsmul in
/-- Linearity over scalar germs already forces locality. -/
lemma local_of_contMDiff {σ τ : Π x : M, V x}
    (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt n (T% τ) x)
    (hστ : ∀ᶠ y in 𝓝 x, σ y = τ y) : Φ σ = Φ τ := by
  classical
  let f (y : M) : 𝕜 := if σ y = τ y then 1 else 0
  have hfx : f x = 1 := by simp [f, hστ.self_of_nhds]
  have hf : CMDiffAt n f x :=
    (contMDiffAt_const (c := (1 : 𝕜))).congr_of_eventuallyEq
      (hστ.mono fun y hy ↦ by simp [f, hy])
  have heq : f • σ = f • τ := by
    funext y
    dsimp [f]
    split_ifs with hy <;> simp [hy]
  calc
    Φ σ = Φ (f • σ) := by rw [hsmul hf hσ, hfx, one_smul]
    _ = Φ (f • τ) := congrArg Φ heq
    _ = Φ τ := by rw [hsmul hf hτ, hfx, one_smul]

include hsmul in
/-- Scalar linearity on regular germs forces preservation of zero. -/
lemma zero_of_contMDiff : Φ 0 = 0 := by
  have h := hsmul (f := 0) (σ := 0) contMDiffAt_const
    (contMDiff_zeroSection 𝕜 V).contMDiffAt
  simpa using h

include hsmul hadd in
/-- Additivity on regular germs extends to finite sums. -/
lemma sum_of_contMDiff {ι : Type*} {s : Finset ι} (σ : ι → Π x : M, V x)
    (hσ : ∀ i ∈ s, CMDiffAt n (T% (σ i)) x) :
    Φ (fun y ↦ ∑ i ∈ s, σ i y) = ∑ i ∈ s, Φ (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_of_contMDiff hsmul
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hσ
    simp only [Finset.sum_insert ha, ← ih hσ.2]
    exact hadd hσ.1 (.sum_section hσ.2)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

include hsmul hadd in
/-- Finite-rank tensoriality on `C^n` germs forces dependence only on the value at the point. -/
lemma pointwise_of_contMDiff {σ τ : Π x : M, V x}
    (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt n (T% τ) x) (hστ : σ x = τ x) :
    Φ σ = Φ τ := by
  classical
  let t := trivializationAt F V x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt F V x
  let b := finBasis 𝕜 F
  let s (i : Fin (finrank 𝕜 F)) (y : M) := t.symmL 𝕜 y (b i)
  let c (σ : Π x : M, V x) (i : Fin (finrank 𝕜 F)) (y : M) :=
    b.equivFun (t ⟨y, σ y⟩).2 i
  have hc {σ : Π x : M, V x} (hσ : CMDiffAt n (T% σ) x) (i) :
      CMDiffAt n (c σ i) x :=
    (ContinuousLinearMap.proj i ∘L
      b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).contMDiffAt.comp x
      ((contMDiffAt_section_iff x).1 hσ)
  have hs (i) : CMDiffAt n (T% (s i)) x := by
    refine (contMDiffAt_section_iff x).2 ((contMDiffAt_const :
      ContMDiffAt I 𝓘(𝕜, F) n (fun _ : M ↦ b i) x).congr_of_eventuallyEq ?_)
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    change (t ⟨y, t.symmL 𝕜 y (b i)⟩).2 = b i
    rw [t.symmL_apply hy, t.apply_mk_symm hy]
  have hexpand {σ : Π x : M, V x} (hσ : CMDiffAt n (T% σ) x) :
      Φ σ = ∑ i, c σ i x • Φ (s i) := by
    calc
      Φ σ = Φ (fun y ↦ ∑ i, c σ i y • s i y) := by
        apply local_of_contMDiff hsmul hσ
          (.sum_section fun i _ ↦ (hc hσ i).smul_section (hs i))
        filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
        calc
          σ y = t.symmL 𝕜 y (t ⟨y, σ y⟩).2 := by
            rw [t.symmL_apply hy, t.symm_apply_apply_mk hy]
          _ = _ := by
            conv_lhs => rw [← b.sum_equivFun (t ⟨y, σ y⟩).2]
            simp only [map_sum, map_smul]
            rfl
      _ = ∑ i, Φ (c σ i • s i) :=
        sum_of_contMDiff hsmul hadd _ fun i _ ↦ (hc hσ i).smul_section (hs i)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ hsmul (hc hσ i) (hs i)
  rw [hexpand hσ, hexpand hτ]
  simp only [c, hστ]

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]

@[expose] public section

/-- The continuous linear map on the fibre through which an operation tensorial on `C^n` germs
factors, evaluated on the extensions `FiberBundle.extend`. -/
noncomputable def mkHomOfContMDiff (Φ : (Π x : M, V x) → A) (x : M)
    (hsmul : ∀ {f : M → 𝕜} {σ : Π x : M, V x},
      CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) = f x • Φ σ)
    (hadd : ∀ {σ τ : Π x : M, V x},
      CMDiffAt n (T% σ) x → CMDiffAt n (T% τ) x → Φ (σ + τ) = Φ σ + Φ τ) :
    V x →L[𝕜] A :=
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  LinearMap.toContinuousLinearMap {
    toFun v := Φ (extend F v)
    map_add' v w := by
      rw [← hadd (contMDiffAt_extend ..) (contMDiffAt_extend ..)]
      apply pointwise_of_contMDiff hsmul hadd (contMDiffAt_extend ..)
        ((contMDiffAt_extend ..).add_section (contMDiffAt_extend ..))
      simp
    map_smul' a v := by
      dsimp
      rw [← hsmul (f := fun _ ↦ a) contMDiffAt_const (contMDiffAt_extend ..)]
      apply pointwise_of_contMDiff hsmul hadd (contMDiffAt_extend ..)
        (contMDiffAt_const.smul_section (contMDiffAt_extend ..))
      simp }

end

/-- The factorization agrees with the original operation on every `C^n` germ. -/
lemma mkHomOfContMDiff_apply {σ : Π x : M, V x} (hσ : CMDiffAt n (T% σ) x) :
    mkHomOfContMDiff Φ x hsmul hadd (σ x) = Φ σ :=
  pointwise_of_contMDiff hsmul hadd (contMDiffAt_extend ..) hσ (by simp)

lemma mkHomOfContMDiff_apply_eq_extend (v : V x) :
    mkHomOfContMDiff Φ x hsmul hadd v = Φ (extend F v) := rfl

/-- Values on regular section germs characterize the fibre map uniquely. -/
lemma eq_mkHomOfContMDiff (L : V x →L[𝕜] A)
    (hL : ∀ σ : Π x : M, V x, CMDiffAt n (T% σ) x → L (σ x) = Φ σ) :
    L = mkHomOfContMDiff Φ x hsmul hadd := by
  ext v
  simpa only [extend_apply_self, mkHomOfContMDiff_apply_eq_extend] using
    hL (extend F v) (contMDiffAt_extend ..)

/-- For an operation satisfying `TensorialAt`, the factorization is `TensorialAt.mkHom`. -/
lemma mkHomOfContMDiff_eq_mkHom [ContMDiffVectorBundle 1 F V I]
    (hΦ : TensorialAt I F Φ x) :
    mkHomOfContMDiff Φ x hsmul hadd = mkHom Φ x hΦ := by
  ext v
  rfl

end TensorialAt

section Bilinear

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
  {m : ℕ∞ω} (Φ : (Π x : M, V x) → (Π x : M, V' x) → A)
  (hsmul₁ : ∀ τ, CMDiffAt m (T% τ) x → ∀ {f : M → 𝕜} {σ : Π x : M, V x},
    CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) τ = f x • Φ σ τ)
  (hadd₁ : ∀ τ, CMDiffAt m (T% τ) x → ∀ {σ σ' : Π x : M, V x},
    CMDiffAt n (T% σ) x → CMDiffAt n (T% σ') x → Φ (σ + σ') τ = Φ σ τ + Φ σ' τ)
  (hsmul₂ : ∀ σ, CMDiffAt n (T% σ) x → ∀ {f : M → 𝕜} {τ : Π x : M, V' x},
    CMDiffAt m f x → CMDiffAt m (T% τ) x → Φ σ (f • τ) = f x • Φ σ τ)
  (hadd₂ : ∀ σ, CMDiffAt n (T% σ) x → ∀ {τ τ' : Π x : M, V' x},
    CMDiffAt m (T% τ) x → CMDiffAt m (T% τ') x → Φ σ (τ + τ') = Φ σ τ + Φ σ τ')

namespace TensorialAt

@[expose] public section

/-- Factor an operation tensorial on regular germs in each argument. The two regularities may
differ, as they do for differential operators acting on sections and vector fields. -/
noncomputable def mkHom₂OfContMDiff : V x →L[𝕜] V' x →L[𝕜] A := by
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  have : T2Space (V' x) := FiberBundle.t2Space F' V' x
  have : FiniteDimensional 𝕜 (V' x) := VectorBundle.finiteDimensional 𝕜 F' V' x
  have : IsTopologicalAddGroup (V' x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F' V' x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V' x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F' V' x).continuousSMul
  let L₁ (w : V' x) := mkHomOfContMDiff (Φ · (extend F' w)) x
    (hsmul₁ _ (contMDiffAt_extend ..)) (hadd₁ _ (contMDiffAt_extend ..))
  let L₂ (v : V x) := mkHomOfContMDiff (Φ (extend F v)) x
    (hsmul₂ _ (contMDiffAt_extend ..)) (hadd₂ _ (contMDiffAt_extend ..))
  have hb : IsBilinearMap 𝕜 (fun v w ↦ Φ (extend F v) (extend F' w)) := {
    add_left v v' w := (L₁ w).map_add v v'
    smul_left a v w := (L₁ w).map_smul a v
    add_right v w w' := (L₂ v).map_add w w'
    smul_right a v w := (L₂ v).map_smul a w }
  exact hb.toContinuousBilinearMap

end

/-- Evaluation of the bilinear factorization on the chosen section extensions. -/
lemma mkHom₂OfContMDiff_apply_eq_extend (v : V x) (w : V' x) :
    mkHom₂OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ v w =
      Φ (extend F v) (extend F' w) := rfl

/-- The bilinear factorization evaluates the original operation on arbitrary regular germs. -/
lemma mkHom₂OfContMDiff_apply {σ : Π x : M, V x} {τ : Π x : M, V' x}
    (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt m (T% τ) x) :
    mkHom₂OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ (σ x) (τ x) = Φ σ τ := by
  rw [mkHom₂OfContMDiff_apply_eq_extend]
  calc
    Φ (extend F (σ x)) (extend F' (τ x)) = Φ σ (extend F' (τ x)) :=
      pointwise_of_contMDiff (Φ := fun σ ↦ Φ σ (extend F' (τ x)))
        (hsmul₁ (extend F' (τ x)) (contMDiffAt_extend ..))
        (hadd₁ (extend F' (τ x)) (contMDiffAt_extend ..))
        (contMDiffAt_extend I F (σ x)) hσ (by simp)
    _ = Φ σ τ := pointwise_of_contMDiff (hsmul₂ σ hσ) (hadd₂ σ hσ)
      (contMDiffAt_extend I F' (τ x)) hτ (by simp)

/-- Values on regular section germs characterize the bilinear factorization. -/
lemma eq_mkHom₂OfContMDiff (L : V x →L[𝕜] V' x →L[𝕜] A)
    (hL : ∀ σ τ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x → L (σ x) (τ x) = Φ σ τ) :
    L = mkHom₂OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ := by
  ext v w
  simpa only [extend_apply_self, mkHom₂OfContMDiff_apply_eq_extend] using
    hL (extend F v) (extend F' w) (contMDiffAt_extend ..) (contMDiffAt_extend ..)

end TensorialAt
end Bilinear

section Trilinear

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F''] [FiniteDimensional 𝕜 F'']
  {V'' : M → Type*} [TopologicalSpace (TotalSpace F'' V'')]
  [∀ x, AddCommGroup (V'' x)] [∀ x, Module 𝕜 (V'' x)] [∀ x, TopologicalSpace (V'' x)]
  [FiberBundle F'' V''] [VectorBundle 𝕜 F'' V'']
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
  {m k : ℕ∞ω} (Φ : (Π x : M, V x) → (Π x : M, V' x) → (Π x : M, V'' x) → A)
  (hsmul₁ : ∀ τ υ, CMDiffAt m (T% τ) x → CMDiffAt k (T% υ) x →
    ∀ {f : M → 𝕜} {σ : Π x : M, V x}, CMDiffAt n f x → CMDiffAt n (T% σ) x →
      Φ (f • σ) τ υ = f x • Φ σ τ υ)
  (hadd₁ : ∀ τ υ, CMDiffAt m (T% τ) x → CMDiffAt k (T% υ) x →
    ∀ {σ σ' : Π x : M, V x}, CMDiffAt n (T% σ) x → CMDiffAt n (T% σ') x →
      Φ (σ + σ') τ υ = Φ σ τ υ + Φ σ' τ υ)
  (hsmul₂ : ∀ σ υ, CMDiffAt n (T% σ) x → CMDiffAt k (T% υ) x →
    ∀ {f : M → 𝕜} {τ : Π x : M, V' x}, CMDiffAt m f x → CMDiffAt m (T% τ) x →
      Φ σ (f • τ) υ = f x • Φ σ τ υ)
  (hadd₂ : ∀ σ υ, CMDiffAt n (T% σ) x → CMDiffAt k (T% υ) x →
    ∀ {τ τ' : Π x : M, V' x}, CMDiffAt m (T% τ) x → CMDiffAt m (T% τ') x →
      Φ σ (τ + τ') υ = Φ σ τ υ + Φ σ τ' υ)
  (hsmul₃ : ∀ σ τ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x →
    ∀ {f : M → 𝕜} {υ : Π x : M, V'' x}, CMDiffAt k f x → CMDiffAt k (T% υ) x →
      Φ σ τ (f • υ) = f x • Φ σ τ υ)
  (hadd₃ : ∀ σ τ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x →
    ∀ {υ υ' : Π x : M, V'' x}, CMDiffAt k (T% υ) x → CMDiffAt k (T% υ') x →
      Φ σ τ (υ + υ') = Φ σ τ υ + Φ σ τ υ')

namespace TensorialAt

@[expose] public section

/-- The trilinear tensor determined by an operation on regular section germs. Each argument
has its own regularity; no smoothness assumption is imposed on the bundle transitions. -/
noncomputable def mkHom₃OfContMDiff : V x →L[𝕜] V' x →L[𝕜] V'' x →L[𝕜] A := by
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  let L (v : V x) := mkHom₂OfContMDiff (Φ (extend F v))
    (fun υ hυ ↦ hsmul₂ _ υ (contMDiffAt_extend ..) hυ)
    (fun υ hυ ↦ hadd₂ _ υ (contMDiffAt_extend ..) hυ)
    (fun τ hτ ↦ hsmul₃ _ τ (contMDiffAt_extend ..) hτ)
    (fun τ hτ ↦ hadd₃ _ τ (contMDiffAt_extend ..) hτ)
  let L₁ (w : V' x) (z : V'' x) := mkHomOfContMDiff (Φ · (extend F' w) (extend F'' z)) x
    (hsmul₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
    (hadd₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
  exact LinearMap.toContinuousLinearMap {
    toFun := L
    map_add' v v' := by
      ext w z
      exact (L₁ w z).map_add v v'
    map_smul' a v := by
      ext w z
      exact (L₁ w z).map_smul a v }

end

lemma mkHom₃OfContMDiff_apply_eq_extend (v : V x) (w : V' x) (z : V'' x) :
    mkHom₃OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ hsmul₃ hadd₃ v w z =
      Φ (extend F v) (extend F' w) (extend F'' z) := rfl

/-- The trilinear tensor evaluates the original operation on arbitrary regular section germs. -/
lemma mkHom₃OfContMDiff_apply {σ : Π x : M, V x} {τ : Π x : M, V' x}
    {υ : Π x : M, V'' x} (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt m (T% τ) x)
    (hυ : CMDiffAt k (T% υ) x) :
    mkHom₃OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ hsmul₃ hadd₃ (σ x) (τ x) (υ x) =
      Φ σ τ υ := by
  rw [mkHom₃OfContMDiff_apply_eq_extend]
  calc
    Φ (extend F (σ x)) (extend F' (τ x)) (extend F'' (υ x)) =
        Φ σ (extend F' (τ x)) (extend F'' (υ x)) :=
      pointwise_of_contMDiff
        (Φ := fun σ ↦ Φ σ (extend F' (τ x)) (extend F'' (υ x)))
        (hsmul₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
        (hadd₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
        (contMDiffAt_extend I F (σ x)) hσ (by simp)
    _ = Φ σ τ (extend F'' (υ x)) := pointwise_of_contMDiff
      (Φ := fun τ ↦ Φ σ τ (extend F'' (υ x)))
      (hsmul₂ σ (extend F'' (υ x)) hσ (contMDiffAt_extend ..))
      (hadd₂ σ (extend F'' (υ x)) hσ (contMDiffAt_extend ..))
      (contMDiffAt_extend I F' (τ x)) hτ (by simp)
    _ = Φ σ τ υ := pointwise_of_contMDiff (hsmul₃ σ τ hσ hτ) (hadd₃ σ τ hσ hτ)
      (contMDiffAt_extend I F'' (υ x)) hυ (by simp)

/-- Values on regular section germs characterize the trilinear tensor. -/
lemma eq_mkHom₃OfContMDiff (L : V x →L[𝕜] V' x →L[𝕜] V'' x →L[𝕜] A)
    (hL : ∀ σ τ υ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x → CMDiffAt k (T% υ) x →
      L (σ x) (τ x) (υ x) = Φ σ τ υ) :
    L = mkHom₃OfContMDiff Φ hsmul₁ hadd₁ hsmul₂ hadd₂ hsmul₃ hadd₃ := by
  ext v w z
  simpa only [extend_apply_self, mkHom₃OfContMDiff_apply_eq_extend] using
    hL (extend F v) (extend F' w) (extend F'' z)
      (contMDiffAt_extend ..) (contMDiffAt_extend ..) (contMDiffAt_extend ..)

end TensorialAt
end Trilinear
