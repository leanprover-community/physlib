/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!

# Alternatization and currying of continuous alternating maps

Alternatization as a continuous linear map and the flat map of alternating maps of two vectors.

## i. Overview

Mathlib's `ContinuousMultilinearMap.alternatization` is the signed sum over permutations. Here it
is bundled as the continuous linear map `ContinuousMultilinearMap.alternatizationCLM`, with norm at
most the factorial of the arity. Dividing by the factorial gives a retraction onto alternating maps
when the factorial is nonzero in the scalar field. This transports smoothness from multilinear maps
to alternating maps.

An alternating map `f` of two vectors gives the bilinear map `v ↦ f(v, ·)`. The flat map
`ContinuousAlternatingMap.flatL` bundles this currying in the first slot as a continuous linear
map.

## ii. Key results

- `ContinuousMultilinearMap.norm_alternatization_le` : the alternatization has norm at most the
  factorial of the arity times `‖f‖`.
- `ContinuousMultilinearMap.alternatizationCLM` : alternatization as a continuous linear map.
- `ContinuousAlternatingMap.inv_factorial_smul_alternatizationCLM` : normalized alternatization
  recovers an alternating map.
- `ContinuousAlternatingMap.flatL` : the flat map `f ↦ (v ↦ f(v, ·))` of alternating maps of two
  vectors.
- `ContinuousAlternatingMap.flatL_apply_apply` : the flat map evaluates `f` on the pair.

## iii. Table of contents

- A. Continuous linear alternatization
- B. Comparing normed and topological interior products

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Analysis.Normed.Module.Alternating.Alternatization` and
  `TauCeti.Analysis.Normed.Module.Alternating.Curry`.

-/

/-! ## A. Continuous linear alternatization -/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [DecidableEq ι]

/-- The norm of the signed permutation sum is at most the arity factorial times `‖f‖`. -/
theorem norm_alternatization_le
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    ‖ContinuousMultilinearMap.alternatization f‖ ≤ (Fintype.card ι).factorial * ‖f‖ := by
  rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  -- An alternating map and its underlying multilinear map have the same evaluation
  -- by definition. Expose alternatization itself to use its signed-sum formula.
  change ‖ContinuousMultilinearMap.alternatization f m‖ ≤ _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • f (m ∘ σ)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ‖f (m ∘ σ)‖ := by simp only [norm_units_zsmul]
    _ ≤ ∑ _σ : Equiv.Perm ι, ‖f‖ * ∏ i, ‖m i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [Function.comp_apply, Equiv.prod_comp σ (fun i ↦ ‖m i‖)] using
        f.le_opNorm (m ∘ σ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
        mul_assoc]

/-- Alternatization, the signed sum over permutations, as a continuous linear map. -/
def alternatizationCLM :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F →L[𝕜] E [⋀^ι]→L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := ContinuousMultilinearMap.alternatization
      map_add' := map_add _
      map_smul' := by
        intro c f
        ext v
        simp [ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum,
          smul_comm c] }
    (Fintype.card ι).factorial ContinuousMultilinearMap.norm_alternatization_le

/-- The continuous linear alternatization evaluates to Mathlib's signed permutation sum. -/
@[simp] theorem alternatizationCLM_apply
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    alternatizationCLM f = ContinuousMultilinearMap.alternatization f := (rfl)

/-- Normalized alternatization recovers an alternating map when the arity factorial
is nonzero in the scalar field. -/
theorem _root_.ContinuousAlternatingMap.inv_factorial_smul_alternatizationCLM
    [NeZero ((Fintype.card ι).factorial : 𝕜)] (φ : E [⋀^ι]→L[𝕜] F) :
    ((Fintype.card ι).factorial : 𝕜)⁻¹ • alternatizationCLM φ.toContinuousMultilinearMap = φ := by
  rw [alternatizationCLM_apply,
    ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap,
    ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ (NeZero.ne ((Fintype.card ι).factorial : 𝕜))]

end ContinuousMultilinearMap

end
end

/-! ## B. Comparing normed and topological interior products -/

public section

namespace ContinuousAlternatingMap

variable {E F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

section flatL

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 E F) in
/-- The flat map of continuous alternating maps of two vectors, `f ↦ (v ↦ f(v, ·))`: currying
in the first slot, then reading the resulting alternating map of one vector as a linear map. -/
noncomputable def flatL : (E [⋀^Fin 2]→L[𝕜] F) →L[𝕜] E →L[𝕜] E →L[𝕜] F :=
  ContinuousLinearMap.compL 𝕜 E (E [⋀^Fin 1]→L[𝕜] F) (E →L[𝕜] F)
      (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F) (ι := Fin 1)
        0).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := 1)).toContinuousLinearMap

/-- The flat map of `f` at `v`, read back as an alternating map of one vector, is the curried
map `f(v, ·)`. -/
@[simp]
theorem ofSubsingleton_flatL_apply (f : E [⋀^Fin 2]→L[𝕜] F) (v : E) :
    ofSubsingleton 𝕜 E F (0 : Fin 1) (flatL 𝕜 E F f v) = f.curryLeft v :=
  (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F) (ι := Fin 1) 0).apply_symm_apply _

/-- The flat map evaluates the alternating map on the pair. -/
@[simp]
theorem flatL_apply_apply (f : E [⋀^Fin 2]→L[𝕜] F) (v w : E) : flatL 𝕜 E F f v w = f ![v, w] :=
  DFunLike.congr_fun (ofSubsingleton_flatL_apply f v) ![w]

end flatL

end ContinuousAlternatingMap

end
