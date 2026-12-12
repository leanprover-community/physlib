/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import PhyslibAlpha.Mathematics.LinearAlgebra.SymplecticForm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearMap
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Pullback
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.ExtDeriv
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Submersion
public import PhyslibAlpha.Mathematics.Geometry.Manifold.SymplecticForm.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!

# The Liouville form and the canonical symplectic form

The canonical one-form and two-form on linear cotangent spaces and on the cotangent bundle of a
manifold.

## i. Overview

For a real vector space `V` the product `V × V*` is the linear model of phase space. It carries the
canonical symplectic form `ω((v, α), (w, β)) = β(v) - α(w)`. For a real normed space `V` the same
formula gives the symplectic form `strongDualCotangentSymplecticForm` on `V × StrongDual ℝ V`,
which uses the continuous dual.

The Liouville form `cotangentLiouvilleForm` on `V × V'` sends a tangent vector `(δq, δp)` at
`(q, p)` to `p(δq)`, that is `Σ pᵢ dqᵢ`. It is smooth and the canonical symplectic form is minus its
exterior derivative.

The cotangent bundle `T*M` of a manifold carries the Liouville form `CotangentBundle.liouvilleForm`.
At a covector `p` it evaluates a tangent vector `v` of `T*M` by `p (dπ v)`, where `π` is the bundle
projection. Its canonical symplectic form `CotangentBundle.symplecticForm` is `ω = -dλ`. In every
bundle chart these forms are the linear ones, so `ω` is closed and nondegenerate.

## ii. Key results

- `cotangentSymplecticForm` : the canonical symplectic form on `V × V*`.
- `strongDualCotangentSymplecticForm` : the canonical symplectic form on `V × StrongDual ℝ V`.
- `cotangentLiouvilleForm` : the Liouville form on the linear cotangent space.
- `neg_extDeriv_cotangentLiouvilleForm_apply` : the canonical symplectic form is minus the
  exterior derivative of the Liouville form.
- `CotangentBundle.liouvilleForm` : the Liouville form of the cotangent bundle.
- `CotangentBundle.symplecticForm` : the canonical symplectic form `ω = -dλ` of the cotangent
  bundle.
- `CotangentBundle.inChartAt_symplecticForm_apply` : in every preferred chart the canonical
  symplectic form is the linear one.
- `CotangentBundle.isSymplectic_symplecticForm` : the canonical symplectic form is closed and
  nondegenerate.

## iii. Table of contents

- A. The canonical symplectic form on a cotangent space
- B. The canonical symplectic form on a continuous-dual cotangent space
- C. The Liouville form on a linear cotangent space
- D. The Liouville form and the canonical symplectic form of a cotangent bundle

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.Cotangent.Basic`,
  `TauCeti.Geometry.Symplectic.Cotangent.StrongDual`,
  `TauCeti.Geometry.Symplectic.Cotangent.Liouville` and
  `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville`.

-/

/-! ## A. The canonical symplectic form on a cotangent space -/

public section

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The bilinear form `((v, α), (w, β)) ↦ β(v) - α(w)` underlying the canonical
symplectic form on `V × V*`. -/
private def cotangentBilinForm : LinearMap.BilinForm ℝ (V × Module.Dual ℝ V) :=
  (Module.Dual.eval ℝ V).compl₁₂ (LinearMap.fst ℝ V (Module.Dual ℝ V))
      (LinearMap.snd ℝ V (Module.Dual ℝ V)) -
    (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V).compl₁₂
      (LinearMap.snd ℝ V (Module.Dual ℝ V)) (LinearMap.fst ℝ V (Module.Dual ℝ V))

@[simp]
private lemma cotangentBilinForm_apply (x y : V × Module.Dual ℝ V) :
    cotangentBilinForm x y = y.2 x.1 - x.2 y.1 := by
  rfl

private lemma cotangentBilinForm_isAlt :
    (cotangentBilinForm (V := V)).IsAlt := by
  intro x
  simp

private lemma cotangentBilinForm_nondegenerate :
    (cotangentBilinForm (V := V)).Nondegenerate := by
  refine (LinearMap.IsAlt.isRefl cotangentBilinForm_isAlt).nondegenerate_iff_separatingLeft.mpr ?_
  rintro ⟨v, α⟩ h
  have hα : α = 0 := by
    apply LinearMap.ext
    intro w
    have := h (w, 0)
    simpa using this
  have hv : v = 0 := by
    exact (Module.forall_dual_apply_eq_zero_iff ℝ v).mp fun β => by
      have := h (0, β)
      simpa using this
  exact Prod.ext hv hα

/-- The canonical symplectic form on the linear cotangent space `V × V*`, with formula
`ω((v, α), (w, β)) = β(v) - α(w)`. -/
noncomputable def cotangentSymplecticForm : SymplecticForm (V × Module.Dual ℝ V) where
  toBilinForm := cotangentBilinForm
  isAlt := cotangentBilinForm_isAlt
  nondegenerate := cotangentBilinForm_nondegenerate

/-- Evaluation of the canonical cotangent symplectic form. -/
@[simp]
lemma cotangentSymplecticForm_apply (x y : V × Module.Dual ℝ V) :
    cotangentSymplecticForm x y = y.2 x.1 - x.2 y.1 := by
  rfl

end

/-! ## B. The canonical symplectic form on a continuous-dual cotangent space -/

public section

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bilinear form underlying the canonical symplectic form on
`V × StrongDual ℝ V`. -/
private def strongDualCotangentBilinForm :
    LinearMap.BilinForm ℝ (V × StrongDual ℝ V) :=
  (cotangentSymplecticForm (V := V)).toBilinForm.compl₁₂
    (LinearMap.prodMap LinearMap.id (ContinuousLinearMap.coeLM ℝ))
    (LinearMap.prodMap LinearMap.id (ContinuousLinearMap.coeLM ℝ))

@[simp]
private lemma strongDualCotangentBilinForm_apply (x y : V × StrongDual ℝ V) :
    strongDualCotangentBilinForm x y = y.2 x.1 - x.2 y.1 := by
  simp [strongDualCotangentBilinForm]

private lemma strongDualCotangentBilinForm_isAlt :
    (strongDualCotangentBilinForm (V := V)).IsAlt := by
  intro x
  simp

private lemma strongDualCotangentBilinForm_nondegenerate :
    (strongDualCotangentBilinForm (V := V)).Nondegenerate := by
  refine (LinearMap.IsAlt.isRefl
    strongDualCotangentBilinForm_isAlt).nondegenerate_iff_separatingLeft.mpr ?_
  rintro ⟨v, α⟩ h
  have hα : α = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have := h (w, 0)
    simpa using this
  have hv : v = 0 := by
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun β ↦ by
      have := h (0, β)
      simpa using this
  exact Prod.ext hv hα

/-- The canonical symplectic form on the normed linear cotangent space
`V × StrongDual ℝ V`. -/
noncomputable def strongDualCotangentSymplecticForm :
    SymplecticForm (V × StrongDual ℝ V) where
  toBilinForm := strongDualCotangentBilinForm
  isAlt := strongDualCotangentBilinForm_isAlt
  nondegenerate := strongDualCotangentBilinForm_nondegenerate

/-- The canonical symplectic form on the continuous-dual model has the usual evaluation formula. -/
@[simp]
lemma strongDualCotangentSymplecticForm_apply (x y : V × StrongDual ℝ V) :
    strongDualCotangentSymplecticForm x y = y.2 x.1 - x.2 y.1 := by
  exact strongDualCotangentBilinForm_apply x y

end

end

/-! ## C. The Liouville form on a linear cotangent space -/

public section

open ContinuousAlternatingMap

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Liouville form read as a continuous linear map of the base point: `(q, p)` is sent to the
one-form `(δq, δp) ↦ p(δq)`, which depends linearly and continuously on `(q, p)`. This packaging
is what gives the smoothness of `cotangentLiouvilleForm`. -/
noncomputable def cotangentLiouvilleFormCLM :
    (V × StrongDual ℝ V) →L[ℝ]
      ((V × StrongDual ℝ V) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (LinearIsometryEquiv.toContinuousLinearEquiv <|
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := V × StrongDual ℝ V) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp <|
    ((ContinuousLinearMap.compL ℝ (V × StrongDual ℝ V) V ℝ).flip
      (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))).comp <|
        ContinuousLinearMap.snd ℝ V (StrongDual ℝ V)

/-- The tautological one-form on the linear cotangent space. At `(q, p)`, it evaluates a tangent
vector `(δq, δp)` by `p(δq)`. -/
noncomputable def cotangentLiouvilleForm (x : V × StrongDual ℝ V) :
    (V × StrongDual ℝ V) [⋀^Fin 1]→L[ℝ] ℝ :=
  cotangentLiouvilleFormCLM x

/-- The Liouville form is the underlying function of the continuous linear map
`cotangentLiouvilleFormCLM`. -/
lemma cotangentLiouvilleForm_eq_coe :
    cotangentLiouvilleForm (V := V) = ⇑(cotangentLiouvilleFormCLM (V := V)) := by
  funext y
  rfl

/-- The Liouville form evaluates by pairing the covector at the base point with the horizontal
component of the tangent vector. -/
@[simp]
lemma cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 1 → V × StrongDual ℝ V) :
    cotangentLiouvilleForm x v = x.2 (v 0).1 := by
  simp [cotangentLiouvilleForm, cotangentLiouvilleFormCLM]

/-- The Liouville one-form is smooth as a form-valued function of its base point, being a
continuous linear function of that point. -/
lemma contDiff_cotangentLiouvilleForm {n : WithTop ℕ∞} :
    ContDiff ℝ n (cotangentLiouvilleForm (V := V)) := by
  rw [cotangentLiouvilleForm_eq_coe]
  exact ContinuousLinearMap.contDiff _

/-- The Liouville one-form is differentiable as a form-valued function of its base point. -/
lemma differentiable_cotangentLiouvilleForm :
    Differentiable ℝ (cotangentLiouvilleForm (V := V)) := by
  rw [cotangentLiouvilleForm_eq_coe]
  exact ContinuousLinearMap.differentiable _

/-- The Liouville one-form is differentiable at every base point. -/
lemma differentiableAt_cotangentLiouvilleForm (x : V × StrongDual ℝ V) :
    DifferentiableAt ℝ (cotangentLiouvilleForm (V := V)) x :=
  differentiable_cotangentLiouvilleForm x

/-- The scalar coefficient obtained by evaluating the Liouville form on a fixed vector has the
expected derivative: only the covector coordinate of the base point varies. -/
private lemma hasFDerivAt_cotangentLiouvilleForm_apply
    (v : Fin 1 → V × StrongDual ℝ V)
    (x : V × StrongDual ℝ V) :
    HasFDerivAt (fun y ↦ cotangentLiouvilleForm y v)
      ((ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
        (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))) x := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
    (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))
  have hfun : (fun y ↦ cotangentLiouvilleForm y v) = L := by
    funext y
    simp [L]
  rw [hfun]
  exact L.hasFDerivAt

/-- Coordinate formula for the exterior derivative of the Liouville form, evaluated on two
tangent vectors: `dλ_x(v, w) = δp_v(δq_w) - δp_w(δq_v)`. -/
@[simp]
lemma extDeriv_cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 2 → V × StrongDual ℝ V) :
    extDeriv cotangentLiouvilleForm x v =
      (v 0).2 (v 1).1 - (v 1).2 (v 0).1 := by
  rw [extDeriv_apply]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, neg_smul, one_smul]
    rw [(hasFDerivAt_cotangentLiouvilleForm_apply (Fin.removeNth 0 v) x).fderiv,
      (hasFDerivAt_cotangentLiouvilleForm_apply (Fin.removeNth 1 v) x).fderiv]
    simp [Fin.removeNth, sub_eq_add_neg]
  · exact differentiableAt_cotangentLiouvilleForm x

/-- The canonical cotangent symplectic form is minus the exterior derivative of the Liouville
form, with the identity stated in the direction of the convention `ω = -dλ`. -/
lemma neg_extDeriv_cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 2 → V × StrongDual ℝ V) :
    -extDeriv cotangentLiouvilleForm x v =
      strongDualCotangentSymplecticForm (v 0) (v 1) := by
  rw [extDeriv_cotangentLiouvilleForm_apply,
    strongDualCotangentSymplecticForm_apply]
  ring

end

end

/-! ## D. The Liouville form and the canonical symplectic form of a cotangent bundle -/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Liouville

variable [IsManifold I 2 M]

variable (I M) in
/-- The tautological one-form `z ↦ z ∘ dπ` as a rough form; `liouvilleForm` bundles its
smoothness. -/
private def liouvilleRough :
    RoughForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    (z.2 ∘L mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) z)

/-- The rough Liouville form applies the covector to the derivative of the projection. -/
private theorem liouvilleRough_apply (z : CotangentBundle I M)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    liouvilleRough I M z v =
      z.2 (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) z (v 0)) :=
  rfl

/-- In a preferred chart of the cotangent bundle, the rough Liouville form is the linear
Liouville form. -/
private theorem inChartAt_liouvilleRough (z₀ : CotangentBundle I M)
    {w : E × (E →L[ℝ] ℝ)} (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target) :
    (liouvilleRough I M).inChartAt z₀ w = cotangentLiouvilleForm w := by
  have hq : w.1 ∈ (extChartAt I z₀.proj).target := fst_mem_extChartAt_target z₀ hw
  have hx : (extChartAt I z₀.proj).symm w.1 ∈ (chartAt H z₀.proj).source := by
    simpa [extChartAt_source] using (extChartAt I z₀.proj).map_target hq
  -- The inverse tangent trivialization at the base point is the derivative of the inverse chart.
  have htriv := TangentBundle.symmL_trivializationAt (I := I) hx
  rw [(extChartAt I z₀.proj).right_inv hq] at htriv
  ext v
  -- The derivative of the projection, read in the chart, is the base-chart derivative of `δq`.
  have hv : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (π (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm w)
        (mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm
          (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w (v 0)) =
      (trivializationAt E (TangentSpace I) z₀.proj).symmL ℝ ((extChartAt I z₀.proj).symm w.1)
        (v 0).1 := by
    rw [htriv]
    exact DFunLike.congr_fun (mfderiv_proj_comp_mfderivWithin_extChartAt_symm z₀ hw) (v 0)
  rw [RoughForm.inChartAt_apply, liouvilleRough_apply, hv, extChartAt_symm_apply z₀ w.2 hq,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_symmL _ hx,
    cotangentLiouvilleForm_apply]

/-- The coordinate expression of the rough Liouville form in a preferred chart agrees with the
linear Liouville form near every point of the chart target, within the model range. -/
private theorem inChartAt_liouvilleRough_eventuallyEq (z₀ : CotangentBundle I M)
    {w : E × (E →L[ℝ] ℝ)} (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target) :
    (liouvilleRough I M).inChartAt z₀
      =ᶠ[𝓝[range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))] w] cotangentLiouvilleForm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hw] with w' hw'
  exact inChartAt_liouvilleRough z₀ hw'

/-- The rough Liouville form is `C^r` for every `r`, its chart expressions being linear. -/
private theorem isSmoothForm_liouvilleRough {r : WithTop ℕ∞} :
    IsSmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) r (liouvilleRough I M) :=
  IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun z ↦
    contDiff_cotangentLiouvilleForm.contDiffWithinAt.congr_of_eventuallyEq
      (inChartAt_liouvilleRough_eventuallyEq z (mem_extChartAt_target z))
      (inChartAt_liouvilleRough z (mem_extChartAt_target z))

variable (I M) in
/-- The Liouville form (tautological one-form) of the cotangent bundle `T*M`: at a covector
`p` over `x`, it evaluates a tangent vector `v` of `T*M` by `p (dπ v)`, where `π : T*M → M` is the
bundle projection. It is a smooth one-form on `T*M`, and in every bundle chart it is the linear
Liouville form `cotangentLiouvilleForm`, that is `Σ pᵢ dqᵢ`. -/
def liouvilleForm : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1 :=
  ⟨liouvilleRough I M, isSmoothForm_liouvilleRough.mem_smoothBundleForms⟩

/-- The underlying rough form of `liouvilleForm`. -/
private theorem coe_liouvilleForm : (liouvilleForm I M).1 = liouvilleRough I M :=
  rfl

end Liouville

section Symplectic

variable [IsManifold I ∞ M]

variable (I M) in
/-- The canonical symplectic form `ω = -dλ` of the cotangent bundle `T*M`, where `λ` is the
Liouville form `CotangentBundle.liouvilleForm`. In every bundle chart it is the linear
form `strongDualCotangentSymplecticForm`, that is `Σ dqᵢ ∧ dpᵢ`. -/
def symplecticForm : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M)

/-- The canonical symplectic form is minus the bundled exterior derivative of the Liouville
form. -/
theorem symplecticForm_eq_neg_mextDerivₗ :
    symplecticForm I M = -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (liouvilleForm I M) :=
  (rfl)

/-- The canonical symplectic form is minus the exterior derivative of the Liouville form. -/
theorem symplecticForm_eq_neg_mextDeriv :
    (symplecticForm I M).1 = -mextDeriv (liouvilleForm I M).1 := by
  rw [symplecticForm, NegMemClass.coe_neg, mextDerivₗ_apply]

/-- Chart formula for the canonical symplectic form. In every preferred chart of the cotangent
bundle, the canonical symplectic form is the linear form
`strongDualCotangentSymplecticForm`, `ω((δq, δp), (δq', δp')) = δp'(δq) - δp(δq')`. -/
theorem inChartAt_symplecticForm_apply (z₀ : CotangentBundle I M) {w : E × (E →L[ℝ] ℝ)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).target)
    (v : Fin 2 → E × (E →L[ℝ] ℝ)) :
    RoughForm.inChartAt (symplecticForm I M).1 z₀ w v =
      strongDualCotangentSymplecticForm (v 0) (v 1) := by
  have huniq : UniqueDiffWithinAt ℝ (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w :=
    (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).uniqueDiffOn w (extChartAt_target_subset_range z₀ hw)
  have hd : (mextDeriv (liouvilleRough I M)).inChartAt z₀ w =
      extDerivWithin ((liouvilleRough I M).inChartAt z₀) (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w :=
    isSmoothForm_liouvilleRough.inChartAt_mextDeriv_eq z₀ hw
  rw [symplecticForm_eq_neg_mextDeriv, coe_liouvilleForm, RoughForm.inChartAt_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, hd,
    (inChartAt_liouvilleRough_eventuallyEq z₀ hw).extDerivWithin_eq
      (inChartAt_liouvilleRough z₀ hw), extDerivWithin,
    fderivWithin_eq_fderiv huniq (differentiableAt_cotangentLiouvilleForm w),
    ← extDeriv]
  exact neg_extDeriv_cotangentLiouvilleForm_apply w v

/-- At a covector `z`, read in the preferred chart at `z` itself, where tangent vectors are their
own coordinates, the canonical symplectic form is the linear form. -/
@[simp]
theorem symplecticForm_apply (z : CotangentBundle I M)
    (v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    (symplecticForm I M).1 z v = strongDualCotangentSymplecticForm (V := E) (v 0) (v 1) := by
  have h := inChartAt_symplecticForm_apply z (mem_extChartAt_target z) v
  rw [RoughForm.inChartAt_extChartAt_self] at h
  -- Tangent vectors at `z` are their own coordinates in the chart at `z`.
  exact h

/-- The canonical symplectic form, evaluated on an ordered pair of tangent vectors at a covector
`z`, is the linear form `strongDualCotangentSymplecticForm`. -/
theorem eval₂_symplecticForm (z : CotangentBundle I M)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (symplecticForm I M) z v w =
      strongDualCotangentSymplecticForm (V := E) v w := by
  simp

/-- The canonical symplectic form of the cotangent bundle is closed and nondegenerate. -/
theorem isSymplectic_symplecticForm : (symplecticForm I M).IsSymplectic where
  isClosed := by
    rw [SmoothForm.isClosed_def, symplecticForm_eq_neg_mextDeriv, mextDeriv_neg,
      SmoothForm.mextDeriv_mextDeriv, neg_zero]
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z v hv
    exact (strongDualCotangentSymplecticForm (V := E)).nondegenerate.1 v fun w ↦
      (eval₂_symplecticForm z v w).symm.trans (hv w)

end Symplectic

end CotangentBundle

end
end
