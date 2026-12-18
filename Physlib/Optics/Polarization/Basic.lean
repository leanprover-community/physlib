/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu, Zhi Kai Pong
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!

# Polarization

Bundled Stokes vectors, physical cone instances, degree of polarization, and canonical
classical polarization states.

## i. Overview

In this module we formalize classical Stokes vectors (`StokesVector`) with the physical
admissibility constraints (`0 ≤ s0` and `s1 ^ 2 + s2 ^ 2 + s3 ^ 2 ≤ s0 ^ 2`) bundled
directly into the type. Keeping these constraints in the structure prevents unphysical states
from being constructed or propagated through algebraic operations.

Because physically admissible Stokes vectors form a closed convex cone rather than a vector
space, `StokesVector` carries `Zero`, `Add`, `AddCommMonoid`, `SMul ℝ≥0`, and
`Module ℝ≥0` instances corresponding to incoherent beam superposition and nonnegative
intensity scaling.

## ii. Key results

- `Optics.StokesVector` : Bundled Stokes vector with `s0_nonneg` and `stokes_ineq`.
- `Optics.StokesVector.dot_le_mul_s0` : Cauchy–Schwarz bound on Stokes spatial components.
- `Optics.StokesVector.instAddCommMonoid` : Incoherent superposition of Stokes vectors.
- `Optics.StokesVector.instModuleNNReal` : Nonnegative intensity scaling cone structure.
- `Optics.StokesVector.IsFullyPolarized` : Pure polarization boundary predicate.
- `Optics.StokesVector.IsUnpolarized` : Zero-polarization axis predicate.
- `Optics.StokesVector.IsOrthogonal` : Orthogonal pure polarization states.
- `Optics.StokesVector.IsOrthogonal.isFullyPolarized` : Orthogonality implies both beams are fully polarized.
- `Optics.StokesVector.isUnpolarized_add_iff` : Exact cancellation criterion for pure beams.
- `Optics.StokesVector.degreeOfPolarization` : Degree of polarization with `0 ≤ DoP ≤ 1`.

## iii. Table of contents

- A. Bundled Stokes vectors
- B. Incoherent superposition and scaling instances
- C. Polarization predicates and degree of polarization
- D. Canonical Stokes states

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 5. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped NNReal

namespace Optics

/-!

## A. Bundled Stokes vectors

-/

/-- A physically admissible four-component Stokes vector `(s0, s1, s2, s3)`.

The total intensity `s0` is nonnegative and dominates the Euclidean norm of `(s1, s2, s3)`. -/
@[ext]
structure StokesVector where
  /-- Total intensity `S₀`. -/
  s0 : ℝ
  /-- Horizontal/vertical linear polarization difference `S₁`. -/
  s1 : ℝ
  /-- `+45° / -45°` diagonal linear polarization difference `S₂`. -/
  s2 : ℝ
  /-- Circular polarization component `S₃`. -/
  s3 : ℝ
  /-- Physical nonnegativity of total intensity `0 ≤ S₀`. -/
  s0_nonneg : 0 ≤ s0
  /-- Physical Poincaré-sphere bound `S₁² + S₂² + S₃² ≤ S₀²`. -/
  stokes_ineq : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 ≤ s0 ^ 2

namespace StokesVector

/-- Cauchy–Schwarz bound for the spatial Stokes parts of two admissible Stokes vectors. -/
lemma dot_le_mul_s0 (u v : StokesVector) :
    u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3 ≤ u.s0 * v.s0 := by
  refine le_of_sq_le_sq ?_ (mul_nonneg u.s0_nonneg v.s0_nonneg)
  linarith [mul_le_mul u.stokes_ineq v.stokes_ineq (by positivity) (sq_nonneg u.s0),
    sq_nonneg (u.s1 * v.s2 - u.s2 * v.s1),
    sq_nonneg (u.s1 * v.s3 - u.s3 * v.s1),
    sq_nonneg (u.s2 * v.s3 - u.s3 * v.s2)]

/-!

## B. Incoherent superposition and scaling instances

-/

instance : Zero StokesVector where
  zero := ⟨0, 0, 0, 0, le_rfl, by norm_num⟩

@[simp]
lemma zero_s0 : (0 : StokesVector).s0 = 0 := rfl

@[simp]
lemma zero_s1 : (0 : StokesVector).s1 = 0 := rfl

@[simp]
lemma zero_s2 : (0 : StokesVector).s2 = 0 := rfl

@[simp]
lemma zero_s3 : (0 : StokesVector).s3 = 0 := rfl

/-- A Stokes vector with zero total intensity is the dark state `0`. -/
lemma s0_eq_zero_iff (s : StokesVector) : s.s0 = 0 ↔ s = 0 := by
  constructor
  · intro hs0
    have hs : s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 ≤ 0 := by
      simpa [hs0] using s.stokes_ineq
    ext
    · exact hs0
    all_goals exact sq_eq_zero_iff.mp (by
      linarith [sq_nonneg s.s1, sq_nonneg s.s2, sq_nonneg s.s3])
  · rintro rfl
    rfl

instance : Add StokesVector where
  add u v :=
    { s0 := u.s0 + v.s0
      s1 := u.s1 + v.s1
      s2 := u.s2 + v.s2
      s3 := u.s3 + v.s3
      s0_nonneg := add_nonneg u.s0_nonneg v.s0_nonneg
      stokes_ineq := by
        linarith [u.stokes_ineq, v.stokes_ineq, dot_le_mul_s0 u v] }

@[simp]
lemma add_s0 (u v : StokesVector) : (u + v).s0 = u.s0 + v.s0 := rfl

@[simp]
lemma add_s1 (u v : StokesVector) : (u + v).s1 = u.s1 + v.s1 := rfl

@[simp]
lemma add_s2 (u v : StokesVector) : (u + v).s2 = u.s2 + v.s2 := rfl

@[simp]
lemma add_s3 (u v : StokesVector) : (u + v).s3 = u.s3 + v.s3 := rfl

instance instAddCommMonoid : AddCommMonoid StokesVector where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add s := by ext <;> simp
  add_zero s := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  nsmul := nsmulRec

instance : SMul ℝ≥0 StokesVector where
  smul a s :=
    { s0 := a * s.s0
      s1 := a * s.s1
      s2 := a * s.s2
      s3 := a * s.s3
      s0_nonneg := mul_nonneg a.coe_nonneg s.s0_nonneg
      stokes_ineq := by
        linarith [mul_le_mul_of_nonneg_left s.stokes_ineq (sq_nonneg (a : ℝ))] }

@[simp]
lemma smul_s0 (a : ℝ≥0) (s : StokesVector) : (a • s).s0 = a * s.s0 := rfl

@[simp]
lemma smul_s1 (a : ℝ≥0) (s : StokesVector) : (a • s).s1 = a * s.s1 := rfl

@[simp]
lemma smul_s2 (a : ℝ≥0) (s : StokesVector) : (a • s).s2 = a * s.s2 := rfl

@[simp]
lemma smul_s3 (a : ℝ≥0) (s : StokesVector) : (a • s).s3 = a * s.s3 := rfl

instance instModuleNNReal : Module ℝ≥0 StokesVector where
  one_smul s := by ext <;> simp
  mul_smul a b s := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a u v := by ext <;> simp [mul_add]
  add_smul a b s := by ext <;> simp [add_mul]
  zero_smul s := by ext <;> simp

/-!

## C. Polarization predicates and degree of polarization

-/

/-- A nonzero Stokes vector lying on the boundary of the Poincaré cone. -/
def IsFullyPolarized (s : StokesVector) : Prop :=
  0 < s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- A completely unpolarized Stokes vector `(s0, 0, 0, 0)`. -/
def IsUnpolarized (s : StokesVector) : Prop :=
  s.s1 = 0 ∧ s.s2 = 0 ∧ s.s3 = 0

/-- The degree of polarization `√(s1² + s2² + s3²) / s0` (taking value `0` on the dark state). -/
noncomputable def degreeOfPolarization (s : StokesVector) : ℝ :=
  Real.sqrt (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) / s.s0

/-- The degree of polarization is always nonnegative. -/
lemma degreeOfPolarization_nonneg (s : StokesVector) : 0 ≤ s.degreeOfPolarization :=
  div_nonneg (Real.sqrt_nonneg _) s.s0_nonneg

/-- The degree of polarization never exceeds `1`. -/
lemma degreeOfPolarization_le_one (s : StokesVector) : s.degreeOfPolarization ≤ 1 := by
  rcases eq_or_lt_of_le s.s0_nonneg with h0 | hpos
  · simp [degreeOfPolarization, ← h0]
  · rw [degreeOfPolarization, div_le_one hpos, Real.sqrt_le_left s.s0_nonneg]
    exact s.stokes_ineq

/-- Every fully polarized Stokes vector has degree of polarization `1`. -/
lemma IsFullyPolarized.degreeOfPolarization_eq_one {s : StokesVector} (h : IsFullyPolarized s) :
    s.degreeOfPolarization = 1 := by
  rw [degreeOfPolarization, h.2, Real.sqrt_sq h.1.le, div_self h.1.ne']

/-- Every unpolarized Stokes vector has degree of polarization `0`. -/
lemma IsUnpolarized.degreeOfPolarization_eq_zero {s : StokesVector} (h : IsUnpolarized s) :
    s.degreeOfPolarization = 0 := by
  simp [degreeOfPolarization, h.1, h.2.1, h.2.2]

/-- Rescaling a Stokes vector by a positive intensity preserves its degree of polarization. -/
lemma degreeOfPolarization_smul {a : ℝ≥0} (ha : 0 < a) (s : StokesVector) :
    (a • s).degreeOfPolarization = s.degreeOfPolarization := by
  simp [degreeOfPolarization, mul_pow, ← mul_add, mul_div_mul_left, ha.ne']

/-- Two nonzero beams are orthogonal when their normalized Stokes vectors are antipodal on
the Poincaré sphere. Here normalization divides the three spatial components by the
positive intensity of each beam. -/
def IsOrthogonal (u v : StokesVector) : Prop :=
  0 < u.s0 ∧ 0 < v.s0 ∧
    u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3 = -(u.s0 * v.s0)

lemma IsOrthogonal.symm {u v : StokesVector} (h : IsOrthogonal u v) : IsOrthogonal v u :=
  ⟨h.2.1, h.1, by simpa only [mul_comm] using h.2.2⟩

/-- Orthogonal Stokes vectors are necessarily fully polarized. -/
lemma IsOrthogonal.isFullyPolarized {u v : StokesVector} (h : IsOrthogonal u v) :
    IsFullyPolarized u ∧ IsFullyPolarized v := by
  have hu_nonneg : 0 ≤ u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hv_nonneg : 0 ≤ v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hdot : (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2 = u.s0 ^ 2 * v.s0 ^ 2 := by
    rw [h.2.2, neg_sq, mul_pow]
  have hlag :
      (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) =
        (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2 +
          (u.s1 * v.s2 - u.s2 * v.s1) ^ 2 +
          (u.s1 * v.s3 - u.s3 * v.s1) ^ 2 +
          (u.s2 * v.s3 - u.s3 * v.s2) ^ 2 := by
    ring
  have hcs : u.s0 ^ 2 * v.s0 ^ 2 ≤
      (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) := by
    linarith [hlag, hdot, sq_nonneg (u.s1 * v.s2 - u.s2 * v.s1),
      sq_nonneg (u.s1 * v.s3 - u.s3 * v.s1),
      sq_nonneg (u.s2 * v.s3 - u.s3 * v.s2)]
  have hprod_le : (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) ≤
      u.s0 ^ 2 * v.s0 ^ 2 :=
    mul_le_mul u.stokes_ineq v.stokes_ineq hv_nonneg (sq_nonneg u.s0)
  have hprod_eq : (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) =
      u.s0 ^ 2 * v.s0 ^ 2 := le_antisymm hprod_le hcs
  have hu_sq : u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2 = u.s0 ^ 2 := by
    by_contra hne
    have hlt : u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2 < u.s0 ^ 2 := lt_of_le_of_ne u.stokes_ineq hne
    have : (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) <
        u.s0 ^ 2 * v.s0 ^ 2 := by
      calc
        (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2)
            ≤ (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * v.s0 ^ 2 :=
              mul_le_mul_of_nonneg_left v.stokes_ineq hu_nonneg
        _ < u.s0 ^ 2 * v.s0 ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos h.2.1)
    linarith
  have hv_sq : v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2 = v.s0 ^ 2 := by
    rw [hu_sq] at hprod_eq
    exact mul_left_cancel₀ (sq_pos_of_pos h.1).ne' hprod_eq
  exact ⟨⟨h.1, hu_sq⟩, ⟨h.2.1, hv_sq⟩⟩

/-- In the incoherent sum of orthogonal beams, the squared polarized intensity
is the squared difference of the incident intensities. -/
lemma IsOrthogonal.polarizedIntensity_sq_add {u v : StokesVector} (h : IsOrthogonal u v) :
    (u + v).s1 ^ 2 + (u + v).s2 ^ 2 + (u + v).s3 ^ 2 = (u.s0 - v.s0) ^ 2 := by
  have hfp := h.isFullyPolarized
  simp only [add_s1, add_s2, add_s3]
  linarith only [hfp.1.2, hfp.2.2, h.2.2]

/-- The degree of polarization of an incoherent sum of orthogonal beams is the
absolute intensity difference divided by the total intensity. -/
lemma IsOrthogonal.degreeOfPolarization_add {u v : StokesVector} (h : IsOrthogonal u v) :
    (u + v).degreeOfPolarization = |u.s0 - v.s0| / (u.s0 + v.s0) := by
  rw [degreeOfPolarization, h.polarizedIntensity_sq_add, Real.sqrt_sq_eq_abs, add_s0]

/-- An incoherent sum of equally intense orthogonal beams is unpolarized. -/
lemma IsOrthogonal.isUnpolarized_add {u v : StokesVector} (h : IsOrthogonal u v)
    (hs0 : u.s0 = v.s0) : IsUnpolarized (u + v) := by
  have hs := h.polarizedIntensity_sq_add
  rw [hs0, sub_self, zero_pow (by decide : 2 ≠ 0)] at hs
  refine ⟨?_, ?_, ?_⟩
  all_goals exact sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (u + v).s1, sq_nonneg (u + v).s2, sq_nonneg (u + v).s3])

/-- The incoherent sum of two fully polarized beams is unpolarized if and only if
the beams are orthogonally polarized and have equal intensity. -/
lemma isUnpolarized_add_iff {u v : StokesVector} (hu : IsFullyPolarized u)
    (hv : IsFullyPolarized v) :
    IsUnpolarized (u + v) ↔ IsOrthogonal u v ∧ u.s0 = v.s0 := by
  constructor
  · intro h
    simp only [IsUnpolarized, add_s1, add_s2, add_s3, add_eq_zero_iff_eq_neg] at h
    have hsq := hu.2
    rw [h.1, h.2.1, h.2.2, neg_sq, neg_sq, neg_sq, hv.2] at hsq
    have heq := (sq_eq_sq₀ hu.1.le hv.1.le).mp hsq.symm
    refine ⟨⟨hu.1, hv.1, ?_⟩, heq⟩
    rw [h.1, h.2.1, h.2.2, heq]
    linarith only [hv.2]
  · rintro ⟨h, heq⟩
    exact h.isUnpolarized_add heq

/-!

## D. Canonical Stokes states

-/

/-- Unit-intensity horizontal linear polarization `(1, 1, 0, 0)`. -/
def horizontal : StokesVector := ⟨1, 1, 0, 0, by norm_num, by norm_num⟩

/-- Unit-intensity vertical linear polarization `(1, -1, 0, 0)`. -/
def vertical : StokesVector := ⟨1, -1, 0, 0, by norm_num, by norm_num⟩

/-- Unit-intensity `+45°` diagonal linear polarization `(1, 0, 1, 0)`. -/
def diagonal : StokesVector := ⟨1, 0, 1, 0, by norm_num, by norm_num⟩

/-- Unit-intensity `-45°` anti-diagonal linear polarization `(1, 0, -1, 0)`. -/
def antiDiagonal : StokesVector := ⟨1, 0, -1, 0, by norm_num, by norm_num⟩

/-- Unit-intensity circular state with `s3 = +1`. -/
def rightCircular : StokesVector := ⟨1, 0, 0, 1, by norm_num, by norm_num⟩

/-- Unit-intensity circular state with `s3 = -1`. -/
def leftCircular : StokesVector := ⟨1, 0, 0, -1, by norm_num, by norm_num⟩

/-- Unit-intensity completely unpolarized state `(1, 0, 0, 0)`. -/
def unpolarized : StokesVector := ⟨1, 0, 0, 0, by norm_num, by norm_num⟩

/-- `horizontal` is fully polarized. -/
lemma isFullyPolarized_horizontal : IsFullyPolarized horizontal := by
  simp only [IsFullyPolarized, horizontal]
  norm_num

/-- `vertical` is fully polarized. -/
lemma isFullyPolarized_vertical : IsFullyPolarized vertical := by
  simp only [IsFullyPolarized, vertical]
  norm_num

/-- `diagonal` is fully polarized. -/
lemma isFullyPolarized_diagonal : IsFullyPolarized diagonal := by
  simp only [IsFullyPolarized, diagonal]
  norm_num

/-- `antiDiagonal` is fully polarized. -/
lemma isFullyPolarized_antiDiagonal : IsFullyPolarized antiDiagonal := by
  simp only [IsFullyPolarized, antiDiagonal]
  norm_num

/-- `rightCircular` is fully polarized. -/
lemma isFullyPolarized_rightCircular : IsFullyPolarized rightCircular := by
  simp only [IsFullyPolarized, rightCircular]
  norm_num

/-- `leftCircular` is fully polarized. -/
lemma isFullyPolarized_leftCircular : IsFullyPolarized leftCircular := by
  simp only [IsFullyPolarized, leftCircular]
  norm_num

/-- `unpolarized` satisfies the `IsUnpolarized` predicate. -/
lemma isUnpolarized_unpolarized : IsUnpolarized unpolarized :=
  ⟨rfl, rfl, rfl⟩

lemma isOrthogonal_horizontal_vertical : IsOrthogonal horizontal vertical :=
  ⟨isFullyPolarized_horizontal.1, isFullyPolarized_vertical.1,
    by norm_num [horizontal, vertical]⟩

lemma isOrthogonal_diagonal_antiDiagonal : IsOrthogonal diagonal antiDiagonal :=
  ⟨isFullyPolarized_diagonal.1, isFullyPolarized_antiDiagonal.1,
    by norm_num [diagonal, antiDiagonal]⟩

lemma isOrthogonal_rightCircular_leftCircular : IsOrthogonal rightCircular leftCircular :=
  ⟨isFullyPolarized_rightCircular.1, isFullyPolarized_leftCircular.1,
    by norm_num [rightCircular, leftCircular]⟩

end StokesVector

end Optics
