/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Causality.Basic

/-!

## Properties of light like vectors

## References

* R. López, Differential Geometry of Curves and Surfaces in Lorentz-Minkowski space,
  Proposition 1.2. https://arxiv.org/pdf/0810.3351v2#page=3 [ref: lopez_2014_lorentz_minkowski]

-/

@[expose] public section

noncomputable section
namespace Lorentz
open realLorentzTensor
open InnerProductSpace

namespace Vector

lemma lightLike_iff_norm_sq_zero {d : ℕ} (p : Vector d) :
    causalCharacter p = CausalCharacter.lightLike ↔ ⟪p, p⟫ₘ = 0 := by
  simp only [causalCharacter]
  split_ifs with h h2 <;> simp_all

  -- Zero vector has zero Minkowski norm squared
@[simp]
lemma causalCharacter_zero {d : ℕ} : causalCharacter (0 : Vector d) =
    CausalCharacter.lightLike := by
  simp [causalCharacter]

/-- Causally preceding is reflexive -/
@[simp]
lemma causallyPrecedes_refl {d : ℕ} (p : Vector d) : causallyPrecedes p p := by
  simp [causallyPrecedes, pastLightConeBoundary]

/-- For two lightlike vectors with equal time components, their spatial parts
    have equal Euclidean norms -/
lemma lightlike_eq_spatial_norm_of_eq_time {d : ℕ} {v w : Vector d}
    (hv : causalCharacter v = .lightLike) (hw : causalCharacter w = .lightLike)
    (h_time : timeComponent v = timeComponent w) :
    ⟪spatialPart v, spatialPart v⟫_ℝ = ⟪spatialPart w, spatialPart w⟫_ℝ := by
  rw [lightLike_iff_norm_sq_zero, minkowskiProduct_toCoord] at hv hw
  rw [show v (Sum.inl 0) = w (Sum.inl 0) from h_time] at hv
  simp only [PiLp.inner_apply, spatialPart, RCLike.inner_apply, conj_trivial]
  linarith

set_option linter.unusedVariables false in
/-- If two lightlike vectors have parallel spatial components, their temporal components
must also be proportional, which implies the entire vectors are proportional -/
-- `unusedArguments` (newly flagged under v4.32.0): the lightlike hypotheses are
-- part of the intended interface but not needed by the current proof.
@[nolint unusedArguments]
lemma lightlike_spatial_parallel_implies_proportional {d : ℕ} {v w : Vector d}
    (hv : causalCharacter v = .lightLike) (hw : causalCharacter w = .lightLike)
    (h_spatial_parallel : ∃ (r : ℝ), v = r • w) :
    ∃ (r : ℝ), |v (Sum.inl 0)| = |r| * |w (Sum.inl 0)| := by
  rcases h_spatial_parallel with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [hr]
  simp [abs_mul]

/-- A nonzero lightlike vector has a nonzero time component. -/
lemma timeComponent_ne_zero_of_lightLike_of_ne_zero {d : ℕ} {v : Vector d}
    (hv : causalCharacter v = .lightLike) (hv0 : v ≠ 0) : v.timeComponent ≠ 0 := by
  intro ha
  rw [lightLike_iff_norm_sq_zero, minkowskiProduct_self_eq_sq_sub, ha] at hv
  exact hv0 (eq_zero_of_timeComponent_of_spatialPart ha
    (norm_eq_zero.mp (by nlinarith [norm_nonneg v.spatialPart])))

/-- A nonzero lightlike vector has a nonzero spatial part. -/
lemma spatialPart_ne_zero_of_lightLike_of_ne_zero {d : ℕ} {v : Vector d}
    (hv : causalCharacter v = .lightLike) (hv0 : v ≠ 0) : v.spatialPart ≠ 0 := by
  intro hx
  have ha := timeComponent_ne_zero_of_lightLike_of_ne_zero hv hv0
  rw [lightLike_iff_norm_sq_zero, minkowskiProduct_self_eq_sq_sub, hx, norm_zero] at hv
  exact ha (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

/-- Two lightlike vectors are orthogonal exactly when one is a multiple of the other. We
    additionally assume `u` is nonzero, since the zero vector is counted as lightlike. -/
lemma minkowskiProduct_eq_zero_iff_of_lightLike {d : ℕ} {u v : Vector d}
    (hu : causalCharacter u = .lightLike) (hv : causalCharacter v = .lightLike) (hu0 : u ≠ 0) :
    ⟪u, v⟫ₘ = 0 ↔ ∃ r : ℝ, v = r • u := by
  have hx := spatialPart_ne_zero_of_lightLike_of_ne_zero hu hu0
  have ha := timeComponent_ne_zero_of_lightLike_of_ne_zero hu hu0
  rw [lightLike_iff_norm_sq_zero] at hu hv
  constructor
  · intro horth
    rw [minkowskiProduct_self_eq_sq_sub] at hu hv
    rw [minkowskiProduct_eq_timeComponent_spatialPart, sub_eq_zero] at horth
    have hcs : ‖⟪u.spatialPart, v.spatialPart⟫_ℝ‖ = ‖u.spatialPart‖ * ‖v.spatialPart‖ := by
      rw [Real.norm_eq_abs, ← horth]
      refine (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [sq_abs]
      nlinarith
    have hdep : u.spatialPart = 0 ∨ ∃ r : ℝ, v.spatialPart = r • u.spatialPart :=
      ((norm_inner_eq_norm_tfae ℝ u.spatialPart v.spatialPart).out 1 3).mp hcs
    obtain ⟨r, hr⟩ := hdep.resolve_left hx
    have hb : v.timeComponent = r * u.timeComponent := by
      rw [hr, real_inner_smul_right, real_inner_self_eq_norm_sq, ← sub_eq_zero.mp hu] at horth
      exact mul_left_cancel₀ ha (by linarith)
    refine ⟨r, ext_of_apply fun i => ?_⟩
    rcases i with i | i
    · fin_cases i
      simpa using hb
    · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hr
  · rintro ⟨r, rfl⟩
    simp [map_smul, hu]

end Vector

end Lorentz
