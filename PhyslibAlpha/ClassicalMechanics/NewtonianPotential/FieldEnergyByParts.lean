/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.NewtonPotentialDecay
public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.NewtonPotentialDeriv
public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.NewtonPotentialLaplacian
public import PhyslibAlpha.SpaceAndTime.Space.Cutoff
/-!

# Integration by parts for the Newtonian potential against a cutoff

## i. Overview

The Newtonian potential `Φ` of a Schwartz density `ρ` decays only like `1 / ‖x‖`, so `Φ ∂ᵢΦ`
need not be integrable and `∫ ΦΔΦ = -∫ ‖∇Φ‖²` cannot be obtained by one integration by parts on
all of space. Against a compactly supported `C²` function `χ`, integrating by parts twice gives
the cutoff identity `∫ χ ‖∇Φ‖² + 4πG ∫ χ ρ Φ = ½ ∫ (Δχ) Φ²`. For the cutoff `χ(x / R)` the right
side is at most a constant times `1 / R`: `Δχ(x / R)` is of size `R⁻²`, vanishes for `‖x‖ < R`,
and `Φ² ≤ C² / (1 + R)²` there.

## ii. Key results

- `norm_grad_newtonPotential_sq`, `inner_grad_newtonPotential` : the gradient of `Φ` in terms of
  the potentials of `∂ᵢρ`.
- `integral_mul_norm_grad_sq_add_eq` : the cutoff identity.
- `exists_abs_integral_laplacian_cutoff_mul_sq_le` : the boundary term is `O(1 / R)`.

## iii. Table of contents

- A. Integration by parts against a compactly supported function
- B. The boundary term for the cutoff family

## iv. References

- None.

-/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.NewtonianPotential

open MeasureTheory Space Physlib Filter Topology
open scoped SchwartzMap LineDeriv Laplacian InnerProductSpace

/-!

## A. Integration by parts against a compactly supported function

-/

/-- `‖∇Φ‖² = ∑ᵢ (∂ᵢΦ)²`, where `∂ᵢΦ` is the potential of `∂ᵢρ`. -/
lemma norm_grad_newtonPotential_sq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) (x : Space 3) :
    ‖∇ (newtonPotential G ρ) x‖ ^ 2 = ∑ i : Fin 3, newtonPotential G (∂_{basis i} ρ) x ^ 2 := by
  simp [Space.norm_grad_sq, Space.deriv_eq_fderiv_basis, fderiv_newtonPotential_apply]

/-- `⟪∇Φ₁, ∇Φ₂⟫ = ∑ᵢ ∂ᵢΦ₁ ∂ᵢΦ₂`, where `∂ᵢΦ` is the potential of `∂ᵢρ`. -/
lemma inner_grad_newtonPotential (G : ℝ) (ρ₁ ρ₂ : 𝓢(Space 3, ℝ)) (x : Space 3) :
    ⟪∇ (newtonPotential G ρ₁) x, ∇ (newtonPotential G ρ₂) x⟫_ℝ =
      ∑ i : Fin 3, newtonPotential G (∂_{basis i} ρ₁) x * newtonPotential G (∂_{basis i} ρ₂) x := by
  simp [Space.inner_grad_grad, Space.deriv_eq_fderiv_basis, fderiv_newtonPotential_apply]

/-- Integration by parts twice in one direction `v`, against a compactly supported `C²`
function `χ`: with `Φ` the potential of `ρ`, `Φᵥ = ∂ᵥΦ` and `Φᵥᵥ = ∂ᵥ∂ᵥΦ`,
`∫ χ Φᵥ² + ∫ χ Φ Φᵥᵥ = ½ ∫ (∂ᵥ∂ᵥχ) Φ²`. -/
lemma integral_mul_sq_add_integral_mul_mul_eq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) {χ : Space 3 → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (v : Space 3) :
    (∫ x, χ x * newtonPotential G (∂_{v} ρ) x ^ 2) +
        ∫ x, χ x * newtonPotential G ρ x * newtonPotential G (∂_{v} (∂_{v} ρ)) x =
      2⁻¹ * ∫ x, fderiv ℝ (fun y => fderiv ℝ χ y v) x v * newtonPotential G ρ x ^ 2 := by
  set u := newtonPotential G ρ
  set u₁ := newtonPotential G (∂_{v} ρ)
  set u₂ := newtonPotential G (∂_{v} (∂_{v} ρ))
  set χ₁ : Space 3 → ℝ := fun y => fderiv ℝ χ y v
  set χ₂ : Space 3 → ℝ := fun x => fderiv ℝ χ₁ x v
  have hu : Differentiable ℝ u := fun x => (hasFDerivAt_newtonPotential G ρ x).differentiableAt
  have hu₁ : Differentiable ℝ u₁ := fun x => (hasFDerivAt_newtonPotential G _ x).differentiableAt
  have hcu : Continuous u := continuous_newtonPotential G ρ
  have hcu₁ : Continuous u₁ := continuous_newtonPotential G _
  have hcu₂ : Continuous u₂ := continuous_newtonPotential G _
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hχ₁ : ContDiff ℝ 1 χ₁ := (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχ₁d : Differentiable ℝ χ₁ := hχ₁.differentiable one_ne_zero
  have hcχ : Continuous χ := hχ.continuous
  have hcχ₁ : Continuous χ₁ := hχ₁.continuous
  have hcχ₂ : Continuous χ₂ := (hχ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc₁ : HasCompactSupport χ₁ := hc.fderiv_apply ℝ v
  have hc₂ : HasCompactSupport χ₂ := hc₁.fderiv_apply ℝ v
  have hDu : ∀ x, fderiv ℝ u x v = u₁ x := fun x => fderiv_newtonPotential_apply G ρ x v
  have hDu₁ : ∀ x, fderiv ℝ u₁ x v = u₂ x := fun x => fderiv_newtonPotential_apply G _ x v
  have hDf : ∀ x, fderiv ℝ (fun y => χ y * u y) x v = χ x * u₁ x + u x * χ₁ x := fun x => by
    rw [show (fun y => χ y * u y) = χ * u from rfl,
      ((hχd x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
    simp [hDu, χ₁]
  have hDg : ∀ x, fderiv ℝ (fun y => χ₁ y * u y) x v = χ₁ x * u₁ x + u x * χ₂ x := fun x => by
    rw [show (fun y => χ₁ y * u y) = χ₁ * u from rfl,
      ((hχ₁d x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
    simp [hDu, χ₂]
  have hi : ∀ {h : Space 3 → ℝ}, Continuous h → HasCompactSupport h → Integrable h :=
    fun h1 h2 => h1.integrable_of_hasCompactSupport h2
  have iA : Integrable (fun x => χ x * u₁ x * u₁ x) :=
    hi (by fun_prop) ((hc.mul_right (f' := u₁)).mul_right (f' := u₁))
  have iB : Integrable (fun x => χ x * u x * u₂ x) :=
    hi (by fun_prop) ((hc.mul_right (f' := u)).mul_right (f' := u₂))
  have iC : Integrable (fun x => u x * χ₁ x * u₁ x) :=
    hi (by fun_prop) ((hc₁.mul_left (f := u)).mul_right (f' := u₁))
  have iC' : Integrable (fun x => χ₁ x * u₁ x * u x) :=
    hi (by fun_prop) ((hc₁.mul_right (f' := u₁)).mul_right (f' := u))
  have iC'' : Integrable (fun x => χ₁ x * u x * u x) :=
    hi (by fun_prop) ((hc₁.mul_right (f' := u)).mul_right (f' := u))
  have iF : Integrable (fun x => χ x * u x * u₁ x) :=
    hi (by fun_prop) ((hc.mul_right (f' := u)).mul_right (f' := u₁))
  have iE : Integrable (fun x => χ₁ x * u x * u₁ x) :=
    hi (by fun_prop) ((hc₁.mul_right (f' := u)).mul_right (f' := u₁))
  have iD : Integrable (fun x => u x * χ₂ x * u x) :=
    hi (by fun_prop) ((hc₂.mul_left (f := u)).mul_right (f' := u))
  have ha := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun y => χ y * u y) (g := u₁)
    (by simp_rw [hDf, add_mul]; exact iA.add iC) (by simp_rw [hDu₁]; exact iB)
    iF (fun x _ => (hχd x).mul (hu x)) (fun x _ => hu₁ x)
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun y => χ₁ y * u y) (g := u)
    (by simp_rw [hDg, add_mul]; exact iC'.add iD) (by simp_rw [hDu]; exact iE)
    iC'' (fun x _ => (hχ₁d x).mul (hu x)) (fun x _ => hu x)
  simp_rw [hDu₁, hDf, add_mul] at ha
  simp_rw [hDu, hDg, add_mul] at hb
  rw [integral_add iA iC] at ha
  rw [integral_add iC' iD] at hb
  have e1 : ∫ x, χ x * u₁ x ^ 2 = ∫ x, χ x * u₁ x * u₁ x := by congr 1; funext x; ring
  have e2 : ∫ x, χ₁ x * u x * u₁ x = ∫ x, u x * χ₁ x * u₁ x := by congr 1; funext x; ring
  have e3 : ∫ x, χ₁ x * u₁ x * u x = ∫ x, u x * χ₁ x * u₁ x := by congr 1; funext x; ring
  have e4 : ∫ x, χ₂ x * u x ^ 2 = ∫ x, u x * χ₂ x * u x := by congr 1; funext x; ring
  rw [e1, e4]
  rw [e2, e3] at hb
  linarith

/-- The cutoff identity: for a compactly supported `C²` function `χ`,
`∫ χ ‖∇Φ‖² + 4πG ∫ χ ρ Φ = ½ ∫ (Δχ) Φ²`. -/
lemma integral_mul_norm_grad_sq_add_eq (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) {χ : Space 3 → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    (∫ x, χ x * ‖∇ (newtonPotential G ρ) x‖ ^ 2) +
        4 * Real.pi * G * ∫ x, χ x * (ρ x * newtonPotential G ρ x) =
      2⁻¹ * ∫ x, Space.laplacian χ x * newtonPotential G ρ x ^ 2 := by
  simp only [laplacian_eq_sum_snd_deriv, deriv_eq_fderiv_fun]
  simp_rw [norm_grad_newtonPotential_sq]
  have hcχ : Continuous χ := hχ.continuous
  have hχ₂ : ∀ v : Space 3, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ χ y v) x v := fun v =>
    (((hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hc₂ : ∀ v : Space 3, HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ χ y v) x v :=
    fun v => (hc.fderiv_apply ℝ v).fderiv_apply ℝ v
  have hlap : ∀ x, ∑ i : Fin 3, newtonPotential G (∂_{basis i} (∂_{basis i} ρ)) x =
      4 * Real.pi * G * ρ x := fun x => by
    rw [← Finset.sum_apply, ← map_sum, ← SchwartzMap.laplacian_eq_sum basis ρ,
      newtonPotential_laplacian]
  have h := fun i : Fin 3 => integral_mul_sq_add_integral_mul_mul_eq G ρ hχ hc (basis i)
  have iA : ∀ i : Fin 3, Integrable fun x => χ x * newtonPotential G (∂_{basis i} ρ) x ^ 2 :=
    fun i => (by fun_prop : Continuous fun x => χ x * newtonPotential G (∂_{basis i} ρ) x ^ 2)
      |>.integrable_of_hasCompactSupport (hc.mul_right (f' := fun x =>
        newtonPotential G (∂_{basis i} ρ) x ^ 2))
  have iB : ∀ i : Fin 3, Integrable fun x =>
      χ x * newtonPotential G ρ x * newtonPotential G (∂_{basis i} (∂_{basis i} ρ)) x :=
    fun i => (by fun_prop : Continuous fun x =>
      χ x * newtonPotential G ρ x * newtonPotential G (∂_{basis i} (∂_{basis i} ρ)) x)
      |>.integrable_of_hasCompactSupport ((hc.mul_right (f' := newtonPotential G ρ)).mul_right
        (f' := newtonPotential G (∂_{basis i} (∂_{basis i} ρ))))
  have iD : ∀ i : Fin 3, Integrable fun x =>
      fderiv ℝ (fun y => fderiv ℝ χ y (basis i)) x (basis i) * newtonPotential G ρ x ^ 2 :=
    fun i => ((hχ₂ (basis i)).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hc₂ (basis i)).mul_right (f' := fun x => newtonPotential G ρ x ^ 2))
  have eA : ∫ x, χ x * ∑ i : Fin 3, newtonPotential G (∂_{basis i} ρ) x ^ 2 =
      ∑ i : Fin 3, ∫ x, χ x * newtonPotential G (∂_{basis i} ρ) x ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => iA i]
    simp_rw [Finset.mul_sum]
  have eB : 4 * Real.pi * G * ∫ x, χ x * (ρ x * newtonPotential G ρ x) =
      ∑ i : Fin 3, ∫ x, χ x * newtonPotential G ρ x *
        newtonPotential G (∂_{basis i} (∂_{basis i} ρ)) x := by
    rw [← integral_finsetSum _ fun i _ => iB i, ← integral_const_mul]
    congr 1; funext x
    rw [← Finset.mul_sum, hlap]
    ring
  have eD : ∫ x, (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ χ y (basis i)) x (basis i)) *
        newtonPotential G ρ x ^ 2 =
      ∑ i : Fin 3, ∫ x, fderiv ℝ (fun y => fderiv ℝ χ y (basis i)) x (basis i) *
        newtonPotential G ρ x ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => iD i]
    simp_rw [Finset.sum_mul]
  rw [eA, eB, eD, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

/-!

## B. The boundary term for the cutoff family

-/

/-- The boundary term of the cutoff identity is at most a constant times `1 / R`. -/
lemma exists_abs_integral_laplacian_cutoff_mul_sq_le (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R →
      |∫ x, Space.laplacian (cutoff R) x * newtonPotential G ρ x ^ 2| ≤ K / R := by
  obtain ⟨C, hC, hdec⟩ := exists_one_add_norm_mul_abs_newtonPotential_le G ρ
  set L : Space 3 → ℝ := Space.laplacian unitBump
  have hLc : Continuous L := continuous_laplacian_unitBump
  have hLs : HasCompactSupport L := hasCompactSupport_laplacian_unitBump
  have hL0 : ∀ y : Space 3, ‖y‖ < 1 → L y = 0 := fun y hy => laplacian_unitBump_eq_zero hy
  have hI : 0 ≤ ∫ y, |L y| := integral_nonneg fun y => abs_nonneg (L y)
  refine ⟨C ^ 2 * ∫ y, |L y|, mul_nonneg (sq_nonneg C) hI, fun R hR => ?_⟩
  simp_rw [laplacian_cutoff]
  have hLR : Integrable fun x : Space 3 => |L (R⁻¹ • x)| :=
    (hLc.comp (continuous_const_smul R⁻¹)).abs.integrable_of_hasCompactSupport
      ((hLs.comp_smul (inv_ne_zero hR.ne')).comp_left (g := abs) abs_zero)
  have hpt : ∀ x, |R⁻¹ ^ 2 * L (R⁻¹ • x) * newtonPotential G ρ x ^ 2| ≤
      R⁻¹ ^ 2 * (C / (1 + R)) ^ 2 * |L (R⁻¹ • x)| := fun x => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ 2),
      abs_of_nonneg (sq_nonneg (newtonPotential G ρ x))]
    rcases eq_or_ne (L (R⁻¹ • x)) 0 with h | h
    · simp [h]
    · have hx : R ≤ ‖x‖ := by
        by_contra hlt
        apply h
        apply hL0
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
        exact (inv_mul_lt_one₀ hR).mpr (not_le.mp hlt)
      have hu : |newtonPotential G ρ x| ≤ C / (1 + R) := by
        rw [le_div_iff₀ (by positivity)]
        calc |newtonPotential G ρ x| * (1 + R) ≤ (1 + ‖x‖) * |newtonPotential G ρ x| := by
              nlinarith [abs_nonneg (newtonPotential G ρ x)]
          _ ≤ C := hdec x
      have hu2 : newtonPotential G ρ x ^ 2 ≤ (C / (1 + R)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      calc R⁻¹ ^ 2 * |L (R⁻¹ • x)| * newtonPotential G ρ x ^ 2
          ≤ R⁻¹ ^ 2 * |L (R⁻¹ • x)| * (C / (1 + R)) ^ 2 :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = R⁻¹ ^ 2 * (C / (1 + R)) ^ 2 * |L (R⁻¹ • x)| := by ring
  have hscale : ∫ x : Space 3, |L (R⁻¹ • x)| = R ^ 3 * ∫ y, |L y| := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space 3))
      (fun y => |L y|) hR.le
    simpa using this
  have e : R⁻¹ ^ 2 * (C / (1 + R)) ^ 2 * R ^ 3 = C ^ 2 * (R / (1 + R) ^ 2) := by
    field_simp
  have b : R / (1 + R) ^ 2 ≤ R⁻¹ := by
    calc R / (1 + R) ^ 2 ≤ R / R ^ 2 :=
          div_le_div_of_nonneg_left hR.le (by positivity) (by nlinarith)
      _ = R⁻¹ := by field_simp
  calc |∫ x, R⁻¹ ^ 2 * L (R⁻¹ • x) * newtonPotential G ρ x ^ 2|
      ≤ ∫ x, |R⁻¹ ^ 2 * L (R⁻¹ • x) * newtonPotential G ρ x ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, R⁻¹ ^ 2 * (C / (1 + R)) ^ 2 * |L (R⁻¹ • x)| :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hLR.const_mul _) (Eventually.of_forall hpt)
    _ = C ^ 2 * (R / (1 + R) ^ 2) * ∫ y, |L y| := by
        rw [integral_const_mul, hscale, ← e]
        ring
    _ ≤ C ^ 2 * R⁻¹ * ∫ y, |L y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg C)) hI
    _ = C ^ 2 * (∫ y, |L y|) / R := by ring

end PhyslibAlpha.NewtonianPotential
