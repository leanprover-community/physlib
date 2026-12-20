/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.FieldEnergyByParts
public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.InteractionEnergy
/-!

# The gravitational interaction energy as a field energy

## i. Overview

For Schwartz mass densities on `Space 3`, the Newtonian interaction energy
`W(ρ₁, ρ₂) = ∫ ρ₁ Φ₂` is the field energy of the potentials:
`W(ρ₁, ρ₂) = -(4πG)⁻¹ ∫ ⟪∇Φ₁, ∇Φ₂⟫`, in particular `W(ρ, ρ) = -(4πG)⁻¹ ∫ ‖∇Φ‖²`.

The proof lets `R → ∞` in the cutoff identity of `FieldEnergyByParts`: Fatou's lemma shows that
`‖∇Φ‖²` is integrable, dominated convergence identifies the limit. Polarization gives the
bilinear form.

## ii. Key results

- `integrable_norm_grad_newtonPotential_sq` : `‖∇Φ‖²` is integrable.
- `integral_norm_grad_newtonPotential_sq` : `∫ ‖∇Φ‖² = -4πG W(ρ, ρ)`.
- `interactionEnergy_self_eq_neg_integral_norm_grad_sq` : `W(ρ, ρ) = -(4πG)⁻¹ ∫ ‖∇Φ‖²`.
- `interactionEnergy_eq_neg_integral_inner_grad` : `W(ρ₁, ρ₂) = -(4πG)⁻¹ ∫ ⟪∇Φ₁, ∇Φ₂⟫`.

## iii. Table of contents

- A. The field energy
- B. Polarization

## iv. References

- R. Penrose, *On gravity's role in quantum state reduction*, General Relativity and
  Gravitation 28 (1996) 581–600. [ref: Penrose1996]

-/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.NewtonianPotential

open MeasureTheory Space Physlib Filter Topology
open scoped SchwartzMap LineDeriv Laplacian InnerProductSpace

/-!

## A. The field energy

-/

/-- `‖∇Φ‖²` is integrable and `∫ ‖∇Φ‖² = -4πG W(ρ, ρ)`. -/
lemma integrable_and_integral_norm_grad_sq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) :
    Integrable (fun x => ‖∇ (newtonPotential G ρ) x‖ ^ 2) ∧
      ∫ x, ‖∇ (newtonPotential G ρ) x‖ ^ 2 = -(4 * Real.pi * G) * interactionEnergy G ρ ρ := by
  have hR : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hid := fun n : ℕ => integral_mul_norm_grad_sq_add_eq G ρ (contDiff_cutoff (n + 1))
    (hasCompactSupport_cutoff (hR n).ne')
  obtain ⟨K, hK, hbd⟩ := exists_abs_integral_laplacian_cutoff_mul_sq_le G ρ
  have hg0 : ∀ x, 0 ≤ ‖∇ (newtonPotential G ρ) x‖ ^ 2 := fun x => sq_nonneg _
  have hgc : Continuous fun x => ‖∇ (newtonPotential G ρ) x‖ ^ 2 := by
    simp_rw [norm_grad_newtonPotential_sq]
    fun_prop
  have hcc : ∀ n : ℕ, Continuous (cutoff (d := 3) (n + 1)) := fun n => continuous_cutoff _
  have hT : ∀ x : Space 3, Tendsto (fun n : ℕ => cutoff ((n : ℝ) + 1) x) atTop (𝓝 1) :=
    fun x => (tendsto_cutoff x).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  -- the boundary term tends to zero
  have hE : Tendsto (fun n : ℕ => 2⁻¹ * ∫ x, Space.laplacian (cutoff ((n : ℝ) + 1)) x *
      newtonPotential G ρ x ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2⁻¹ * K * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2⁻¹ * K)
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), mul_assoc,
      one_div, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hbd _ (hR n)) (by norm_num)
  -- the source term tends to the interaction energy
  have hB : Tendsto (fun n : ℕ => ∫ x, cutoff (n + 1) x * (ρ x * newtonPotential G ρ x)) atTop
      (𝓝 (interactionEnergy G ρ ρ)) := by
    rw [interactionEnergy_apply]
    refine tendsto_integral_of_dominated_convergence (fun x => |ρ x * newtonPotential G ρ x|)
      (fun n => ((hcc n).mul (by fun_prop)).aestronglyMeasurable)
      (integrable_mul_newtonPotential G ρ ρ).abs (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _)
    · simpa using (hT x).mul_const (ρ x * newtonPotential G ρ x)
  have hA : Tendsto (fun n : ℕ => ∫ x, cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2) atTop
      (𝓝 (-(4 * Real.pi * G) * interactionEnergy G ρ ρ)) := by
    have h := hE.sub (hB.const_mul (4 * Real.pi * G))
    rw [zero_sub, ← neg_mul] at h
    refine h.congr fun n => ?_
    linarith [hid n]
  have hAi : ∀ n : ℕ, Integrable fun x => cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2 :=
    fun n => ((hcc n).mul hgc).integrable_of_hasCompactSupport
      ((hasCompactSupport_cutoff (hR n).ne').mul_right)
  -- Fatou's lemma: `‖∇Φ‖²` is integrable
  have hint : Integrable fun x => ‖∇ (newtonPotential G ρ) x‖ ^ 2 := by
    refine ⟨hgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hg0)).mpr ?_⟩
    calc ∫⁻ x, ENNReal.ofReal (‖∇ (newtonPotential G ρ) x‖ ^ 2)
        = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal
            (cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2)) atTop := by
          refine lintegral_congr fun x => (Tendsto.liminf_eq ?_).symm
          exact ENNReal.tendsto_ofReal
            (by simpa using (hT x).mul_const (‖∇ (newtonPotential G ρ) x‖ ^ 2))
      _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
            (cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2)) atTop :=
          lintegral_liminf_le fun n => ((hcc n).mul hgc).measurable.ennreal_ofReal
      _ = liminf (fun n : ℕ => ENNReal.ofReal
            (∫ x, cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2)) atTop := by
          congr 1
          funext n
          exact (ofReal_integral_eq_lintegral_ofReal (hAi n)
            (Eventually.of_forall fun x => mul_nonneg (cutoff_nonneg _ _) (hg0 x))).symm
      _ = ENNReal.ofReal (-(4 * Real.pi * G) * interactionEnergy G ρ ρ) :=
          (ENNReal.tendsto_ofReal hA).liminf_eq
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- dominated convergence identifies the limit
  have hlim : Tendsto (fun n : ℕ => ∫ x, cutoff (n + 1) x * ‖∇ (newtonPotential G ρ) x‖ ^ 2)
      atTop (𝓝 (∫ x, ‖∇ (newtonPotential G ρ) x‖ ^ 2)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hAi n).aestronglyMeasurable) hint
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cutoff_nonneg _ _) (hg0 x))]
        exact mul_le_of_le_one_left (hg0 x) (cutoff_le_one _ _))
      (Eventually.of_forall fun x => by
        simpa using (hT x).mul_const (‖∇ (newtonPotential G ρ) x‖ ^ 2))
  exact ⟨hint, tendsto_nhds_unique hlim hA⟩

/-- The squared gradient of the Newtonian potential is integrable. -/
lemma integrable_norm_grad_newtonPotential_sq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) :
    Integrable (fun x => ‖∇ (newtonPotential G ρ) x‖ ^ 2) :=
  (integrable_and_integral_norm_grad_sq G ρ).1

/-- The field energy of the Newtonian potential: `∫ ‖∇Φ‖² = -4πG W(ρ, ρ)`. -/
lemma integral_norm_grad_newtonPotential_sq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) :
    ∫ x, ‖∇ (newtonPotential G ρ) x‖ ^ 2 = -(4 * Real.pi * G) * interactionEnergy G ρ ρ :=
  (integrable_and_integral_norm_grad_sq G ρ).2

/-- The interaction energy of a density with itself is a field energy:
`W(ρ, ρ) = -(4πG)⁻¹ ∫ ‖∇Φ‖²`. -/
lemma interactionEnergy_self_eq_neg_integral_norm_grad_sq {G : ℝ} (hG : G ≠ 0)
    (ρ : 𝓢(Space 3, ℝ)) :
    interactionEnergy G ρ ρ = -(4 * Real.pi * G)⁻¹ * ∫ x, ‖∇ (newtonPotential G ρ) x‖ ^ 2 := by
  have h : 4 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hG
  rw [integral_norm_grad_newtonPotential_sq]
  field_simp

/-!

## B. Polarization

-/

/-- Polarization: `⟪∇Φ₁, ∇Φ₂⟫` is integrable and `∫ ⟪∇Φ₁, ∇Φ₂⟫ = -4πG W(ρ₁, ρ₂)`. -/
lemma integrable_and_integral_inner_grad (G : ℝ) (ρ₁ ρ₂ : 𝓢(Space 3, ℝ)) :
    Integrable (fun x => ⟪∇ (newtonPotential G ρ₁) x, ∇ (newtonPotential G ρ₂) x⟫_ℝ) ∧
      ∫ x, ⟪∇ (newtonPotential G ρ₁) x, ∇ (newtonPotential G ρ₂) x⟫_ℝ =
        -(4 * Real.pi * G) * interactionEnergy G ρ₁ ρ₂ := by
  have hpt : (fun x => ⟪∇ (newtonPotential G ρ₁) x, ∇ (newtonPotential G ρ₂) x⟫_ℝ) =
      fun x => 2⁻¹ * (‖∇ (newtonPotential G (ρ₁ + ρ₂)) x‖ ^ 2 -
        ‖∇ (newtonPotential G ρ₁) x‖ ^ 2 - ‖∇ (newtonPotential G ρ₂) x‖ ^ 2) := by
    funext x
    simp only [inner_grad_newtonPotential, norm_grad_newtonPotential_sq]
    simp only [LineDeriv.lineDerivOp_add, map_add, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i1 := integrable_norm_grad_newtonPotential_sq G (ρ₁ + ρ₂)
  have i2 := integrable_norm_grad_newtonPotential_sq G ρ₁
  have i3 := integrable_norm_grad_newtonPotential_sq G ρ₂
  have i12 : Integrable fun x => ‖∇ (newtonPotential G (ρ₁ + ρ₂)) x‖ ^ 2 -
      ‖∇ (newtonPotential G ρ₁) x‖ ^ 2 := i1.sub i2
  refine ⟨hpt ▸ (i12.sub i3).const_mul _, ?_⟩
  rw [hpt, integral_const_mul, integral_sub i12 i3, integral_sub i1 i2,
    integral_norm_grad_newtonPotential_sq, integral_norm_grad_newtonPotential_sq,
    integral_norm_grad_newtonPotential_sq]
  simp only [map_add, LinearMap.add_apply, interactionEnergy_comm G ρ₂ ρ₁]
  ring

/-- Polarization: `W(ρ₁, ρ₂) = -(4πG)⁻¹ ∫ ⟪∇Φ₁, ∇Φ₂⟫`. -/
lemma interactionEnergy_eq_neg_integral_inner_grad {G : ℝ} (hG : G ≠ 0)
    (ρ₁ ρ₂ : 𝓢(Space 3, ℝ)) :
    interactionEnergy G ρ₁ ρ₂ = -(4 * Real.pi * G)⁻¹ *
      ∫ x, ⟪∇ (newtonPotential G ρ₁) x, ∇ (newtonPotential G ρ₂) x⟫_ℝ := by
  have h : 4 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hG
  rw [(integrable_and_integral_inner_grad G ρ₁ ρ₂).2]
  field_simp

end PhyslibAlpha.NewtonianPotential
