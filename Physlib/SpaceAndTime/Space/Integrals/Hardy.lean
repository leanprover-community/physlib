/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.SpaceAndTime.Space.Norm.Regularized
public import Physlib.SpaceAndTime.Space.Integrals.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
/-!

# The Hardy inequality

## i. Overview

For `d ≥ 3` and a Schwartz map `ψ` on `Space d`, the function `|ψ|²/‖x‖²` is integrable and
`∫ |ψ|²/‖x‖² ≤ (2/(d-2))² ∑ᵢ ∫ |∂ᵢψ|²`.

In quantum mechanics this bounds the Coulomb potential `1/‖x‖` by the kinetic energy, which is
the analytic input for the essential self-adjointness of the hydrogen Hamiltonian.

The proof uses the vector field `x/(‖x‖² + ε²)`, which is smooth of temperate growth. Integration
by parts against `ψ̄ ψ` relates its divergence `d/s - 2‖x‖²/s²` (with `s = ‖x‖² + ε²`) to the
derivatives of `ψ`, and a pointwise estimate `2ab ≤ ta² + b²/t` gives the inequality with
`‖x‖² + ε²` in place of `‖x‖²`. The limit `ε → 0` follows from Fatou's lemma.

## ii. Key results

- `Space.add_conj_integral_mul_deriv` : for real `g` of temperate growth,
  `z + conj z = -∫ (∂ᵢ g) |ψ|²` with `z = ∫ g ψ̄ ∂ᵢψ`.
- `Space.hardy_inequality_regularized` : the inequality with `‖x‖² + ε²`.
- `Space.integrable_inv_norm_sq_mul_norm_sq` : `|ψ|²/‖x‖²` is integrable for `d ≥ 3`.
- `Space.hardy_inequality` : the Hardy inequality for `d ≥ 3`.

## iii. Table of contents

- A. The basic identity
- B. The regularized vector field
- C. The Hardy inequality

## iv. References

- M. Reed, B. Simon, *Methods of Modern Mathematical Physics II*, Section X.2.
- E. H. Lieb, M. Loss, *Analysis*, Section 2.20 (sharp Hardy constant).

-/

@[expose] public section

namespace Space

noncomputable section

open SchwartzMap Complex MeasureTheory

variable {d : ℕ}

/-!

## A. The basic identity

-/

/-- Identity behind the Hardy inequality: for real `g` of temperate growth,
`z + conj z = -∫ (∂ᵢ g) |ψ|²` with `z = ∫ g ψ̄ ∂ᵢψ`. -/
lemma add_conj_integral_mul_deriv (i : Fin d) {g : Space d → ℂ}
    (hg : g.HasTemperateGrowth) (hreal : ∀ x, (starRingEnd ℂ) (g x) = g x)
    (ψ : 𝓢(Space d, ℂ)) :
    (∫ x, g x * (starRingEnd ℂ) (ψ x) * ∂[i] ψ x) +
      (starRingEnd ℂ) (∫ x, g x * (starRingEnd ℂ) (ψ x) * ∂[i] ψ x) =
      -∫ x, ∂[i] g x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_conj, integral_mul_deriv_schwartzMap i (by fun_prop)]
  have hψ : Differentiable ℝ (fun x ↦ starRingEnd ℂ (ψ x)) := by fun_prop
  simp only [← smul_eq_mul, ← Pi.smul_def', deriv_smul (hg.1.differentiable (by norm_num) _) (hψ _)]
  simp only [deriv_conj ψ.differentiableAt, smul_eq_mul, ← integral_neg, Pi.mul_apply, map_mul,
    hreal, RingHomCompTriple.comp_apply, RingHom.id_apply, ofReal_pow, mul_right_comm (g _) (ψ _)]
  rw [← integral_add ?_ ?_]
  · congr with x
    simp [← ofReal_pow, ← normSq_eq_norm_sq (ψ x), normSq_eq_conj_mul_self, add_mul, mul_assoc]
  · apply integrable_fun_neg_iff.mpr
    exact Function.HasTemperateGrowth.integrable_mul_schwartzMap (by fun_prop) ψ
  · exact Function.HasTemperateGrowth.integrable_mul_schwartzMap (by fun_prop) ψ

/-!

## B. The regularized vector field

-/

lemma deriv_hardyField (ε : ℝˣ) (i : Fin d) (x : Space d) :
    ∂[i] (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) x =
      (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ - 2 * x i ^ 2 * ((‖x‖ ^ 2 + (ε : ℝ) ^ 2) ^ 2)⁻¹ := by
  rw [show (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) =
      (fun x : Space d => x i) • normRegularizedPow d ε (-2) from
      funext fun x => by simp [normRegularizedPow_neg_two],
    deriv_smul (eval_differentiable i x)
      ((normRegularizedPow_hasTemperateGrowth d ε (-2)).1.differentiable (by norm_num) x),
    deriv_normRegularizedPow, deriv_component_same]
  norm_num [normRegularizedPow, Real.rpow_neg_one,
    Real.rpow_neg (norm_sq_add_unit_sq_pos ε x).le]
  ring

lemma sum_deriv_hardyField (ε : ℝˣ) (x : Space d) :
    ∑ i, ∂[i] (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) x =
      d * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ - 2 * ‖x‖ ^ 2 * ((‖x‖ ^ 2 + (ε : ℝ) ^ 2) ^ 2)⁻¹ := by
  simp only [deriv_hardyField ε]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← norm_sq_eq]

lemma sum_sq_hardyField (ε : ℝ) (x : Space d) :
    ∑ i, (x i * (‖x‖ ^ 2 + ε ^ 2)⁻¹) ^ 2 = ‖x‖ ^ 2 * ((‖x‖ ^ 2 + ε ^ 2)⁻¹) ^ 2 := by
  simp [mul_pow, ← Finset.sum_mul, norm_sq_eq]

/-!

## C. The Hardy inequality

-/

/-- Bound for a single component of the regularized Hardy field. -/
lemma hardy_component_le (ε : ℝˣ) (i : Fin d) (ψ : 𝓢(Space d, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ x, ∂[i] (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) x * ‖ψ x‖ ^ 2 ≤
      t * (∫ x, (x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) ^ 2 * ‖ψ x‖ ^ 2) +
        t⁻¹ * ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  have hg : (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹).HasTemperateGrowth := by
    fun_prop
  have hz := add_conj_integral_mul_deriv i
    (g := fun x => ((x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) (by fun_prop)
    (fun _ => conj_ofReal _) ψ
  simp only [deriv_ofReal (hg.1.differentiable (by norm_num) _), ← ofReal_mul,
    integral_complex_ofReal, add_conj, ← ofReal_neg, ofReal_inj] at hz
  set z := ∫ x, ((x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x) * ∂[i] ψ x
  have h1 : Integrable fun x => t * ((x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) ^ 2 * ‖ψ x‖ ^ 2) :=
    ((hg.pow 2).integrable_mul_norm_sq_schwartzMap ψ).const_mul _
  have h2 := (integrable_norm_sq_deriv_schwartzMap i ψ).const_mul t⁻¹
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2,
    ← neg_neg (∫ x, _), ← hz]
  calc
    _ ≤ 2 * ‖z‖ := by linarith [neg_abs_le z.re, abs_re_le_norm z]
    _ ≤ ∫ x, 2 * ‖((x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x) *
        ∂[i] ψ x‖ := by
      rw [integral_const_mul]
      gcongr
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (h1.add h2)
        (.of_forall fun x => ?_)
      have h := two_mul_le_add_mul_sq (a := |x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹| * ‖ψ x‖)
        (b := ‖∂[i] ψ x‖) ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, mul_pow, abs_mul,
        sq_abs] at h ⊢
      linarith

/-- **Regularized Hardy inequality** for `d ≥ 3`: for `ε ≠ 0`,
`∫ |ψ|²/(‖x‖² + ε²) ≤ (2/(d-2))² ∑ᵢ ∫ |∂ᵢψ|²`. -/
lemma hardy_inequality_regularized (ε : ℝˣ) (hd : 3 ≤ d) (ψ : 𝓢(Space d, ℂ)) :
    ∫ x, (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ * ‖ψ x‖ ^ 2 ≤
      4 / ((d : ℝ) - 2) ^ 2 * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  set t : ℝ := ((d : ℝ) - 2) / 2 with ht_def
  have ht : 0 < t := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hI : ∀ i : Fin d, Integrable
      (fun x => ∂[i] (fun x : Space d => x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) x * ‖ψ x‖ ^ 2) :=
    fun i => (by fun_prop : Function.HasTemperateGrowth _).integrable_mul_norm_sq_schwartzMap ψ
  have hI2 : ∀ i : Fin d, Integrable
      (fun x => (x i * (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹) ^ 2 * ‖ψ x‖ ^ 2) :=
    fun i => (by fun_prop : Function.HasTemperateGrowth _).integrable_mul_norm_sq_schwartzMap ψ
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hardy_component_le ε i ψ ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => hI i, ← integral_finsetSum _ fun i _ => hI2 i] at hsum
  rw [show 4 / ((d : ℝ) - 2) ^ 2 * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 =
      t⁻¹ * (t⁻¹ * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2) by rw [ht_def]; field_simp; ring,
    le_inv_mul_iff₀ ht, ← integral_const_mul]
  refine le_trans (integral_mono
    (((inv_norm_sq_add_sq_hasTemperateGrowth ε).integrable_mul_norm_sq_schwartzMap ψ).const_mul t)
    ((integrable_finsetSum Finset.univ fun i _ => hI i).sub
      ((integrable_finsetSum Finset.univ fun i _ => hI2 i).const_mul t)) fun x => ?_) ?_
  · rw [Pi.sub_apply, ← Finset.sum_mul, ← Finset.sum_mul, sum_deriv_hardyField,
      sum_sq_hardyField, ← sub_nonneg]
    have hs := norm_sq_add_unit_sq_pos ε x
    rw [show _ - _ = (t + 2) * (ε : ℝ) ^ 2 * ‖ψ x‖ ^ 2 / (‖x‖ ^ 2 + (ε : ℝ) ^ 2) ^ 2 by
      rw [ht_def]; field_simp; ring]
    positivity
  · rw [Pi.sub_def, integral_sub (integrable_finsetSum Finset.univ fun i _ => hI i)
      ((integrable_finsetSum Finset.univ fun i _ => hI2 i).const_mul t), integral_const_mul]
    linarith

open Filter Topology in
/-- Fatou's lemma applied to the regularized Hardy inequality as `ε → 0`. -/
lemma lintegral_inv_norm_sq_mul_norm_sq_le (hd : 3 ≤ d) (ψ : 𝓢(Space d, ℂ)) :
    ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2) ≤
      ENNReal.ofReal (4 / ((d : ℝ) - 2) ^ 2 * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2) := by
  let ε : ℕ → ℝˣ := fun n => Units.mk0 (1 / ((n : ℝ) + 1)) (by positivity)
  calc
    _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal ((‖x‖ ^ 2 + (ε n : ℝ) ^ 2)⁻¹ * ‖ψ x‖ ^ 2))
        atTop := by
      refine lintegral_mono fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      refine (ENNReal.tendsto_ofReal (Tendsto.mul_const _ (Tendsto.inv₀ ?_
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))))).liminf_eq.ge
      simpa [ε] using
        tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2 + (ε n : ℝ) ^ 2)⁻¹ * ‖ψ x‖ ^ 2))
        atTop := lintegral_liminf_le fun n => by fun_prop
    _ ≤ _ := by
      refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((inv_norm_sq_add_sq_hasTemperateGrowth _).integrable_mul_norm_sq_schwartzMap ψ)
        (ae_of_all _ fun x => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hardy_inequality_regularized _ hd ψ)

/-- For `d ≥ 3` the function `|ψ|²/‖x‖²` is integrable. -/
lemma integrable_inv_norm_sq_mul_norm_sq (hd : 3 ≤ d) (ψ : 𝓢(Space d, ℂ)) :
    Integrable (fun x => (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2) volume :=
  ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).mpr
    ((lintegral_inv_norm_sq_mul_norm_sq_le hd ψ).trans_lt ENNReal.ofReal_lt_top)⟩

/-- **Hardy inequality** for `d ≥ 3`: `∫ |ψ|²/‖x‖² ≤ (2/(d-2))² ∑ᵢ ∫ |∂ᵢψ|²`. -/
lemma hardy_inequality (hd : 3 ≤ d) (ψ : 𝓢(Space d, ℂ)) :
    ∫ x, (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2 ≤ 4 / ((d : ℝ) - 2) ^ 2 * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_inv_norm_sq_mul_norm_sq_le hd ψ)

end

end Space
