/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating
public import PhyslibAlpha.Mathematics.ForMathlib.Data.Nat.Factorial
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.ContinuousMultilinearMap
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.LinearIsometry
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Operator.LinearIsometry

/-!

# Smooth pullback of continuous alternating maps

Pulling back continuous alternating maps along a continuous linear map depends smoothly on that
map.

## i. Overview

Pulling back a continuous alternating map along a continuous linear map on the domain is
polynomial in that linear map. For finite orders and `∞` its smoothness follows from the smooth
multilinear pullback through the closed isometric inclusion of alternating maps into multilinear
maps. At the analytic order `ω` normalized alternatization recovers the alternating output when
the factorial of the arity is nonzero. The result controls smooth coordinate changes of bundles
of alternating maps.

## ii. Key results

- `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM` : the pullback of continuous
  alternating maps is smooth as an operator-valued function of the linear map.

## iii. Table of contents

- A. Smooth pullback of continuous alternating maps

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap`.

-/

/-! ## A. Smooth pullback of continuous alternating maps -/

public section

noncomputable section

open Set
open scoped ContDiff

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

private theorem contDiff_compContinuousLinearMapCLM_coe (n : ℕ∞) :
    ContDiff 𝕜 n
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := by
  classical
  -- Cache the nested operator structures before comparing the two inclusion APIs.
  let : NormedAddCommGroup ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  let : NormedSpace 𝕜 ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  let : NormedAddCommGroup
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) := inferInstance
  let : NormedSpace 𝕜
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) := inferInstance
  let J := ContinuousAlternatingMap.toContinuousMultilinearMapLI
    (𝕜 := 𝕜) (E := E) (F := G) (ι := ι)
  let I : ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) →ₗᵢ[𝕜]
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) :=
    LinearIsometry.postcomp J
  have hI : IsClosed (range I) :=
    J.isClosed_range_postcomp
      (ContinuousAlternatingMap.isClosed_range_toContinuousMultilinearMap
        (𝕜 := 𝕜) (E := E) (F := G) (ι := ι))
  apply (LinearIsometry.comp_contDiff_iff I hI (n := n)
    (f := ContinuousAlternatingMap.compContinuousLinearMapCLM)).mp
  let K := ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    (𝕜 := 𝕜) (E := F) (F := G) (ι := ι) 𝕜
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G
  have hP : ContDiff 𝕜 n (fun f : E →L[𝕜] F ↦ P (fun _ ↦ f)) :=
    ContinuousMultilinearMap.contDiff_compContinuousLinearMapContinuousMultilinear_diagonal n
  convert hP.clm_comp (contDiff_const (c := K)) using 1
  ext f a v
  simp only [Function.comp_apply, I, LinearIsometry.postcomp_apply, J, P, K,
    ContinuousAlternatingMap.toContinuousMultilinearMapLI_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
    ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap,
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply,
    ContinuousLinearMap.comp_apply]

/-- Pullback on continuous alternating maps is smooth, as an operator-valued function of
the continuous linear map on the domain. Only the analytic order `ω` carries a factorial
hypothesis; finite orders and `∞` have no characteristic restriction. No completeness or finite
dimensionality is needed. -/
theorem ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n : WithTop ℕ∞)
    (hn : n = ω → ((Fintype.card ι).factorial : 𝕜) ≠ 0 := by
      intro h
      first | exact NeZero.ne _ | cases h) :
    ContDiff 𝕜 n
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := by
  classical
  match n with
  | ω =>
    let : NeZero ((Fintype.card ι).factorial : 𝕜) := ⟨hn rfl⟩
    let A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] E [⋀^ι]→L[𝕜] G :=
      ((Fintype.card ι).factorial : 𝕜)⁻¹ • ContinuousMultilinearMap.alternatizationCLM
    let J : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜
    let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G
    have hP : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦ P (fun _ ↦ f)) :=
      ContinuousMultilinearMap.contDiff_compContinuousLinearMapContinuousMultilinear_diagonal ω
    have h : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦ (A.comp (P (fun _ ↦ f))).comp J) :=
      (contDiff_const.clm_comp hP).clm_comp contDiff_const
    convert h using 1
    funext f
    ext φ : 1
    simp only [A, J, P, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply,
      ← ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap,
      ContinuousAlternatingMap.inv_factorial_smul_alternatizationCLM]
  | (n : ℕ∞) => exact contDiff_compContinuousLinearMapCLM_coe n
