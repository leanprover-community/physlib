module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import PhyslibAlpha.Staging.Topology.Algebra.Module.Alternating.Basic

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
