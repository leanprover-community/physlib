/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong, Tong Liu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Linarith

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
- `Optics.StokesVector.FullyPolarized` : Pure polarization boundary predicate.
- `Optics.StokesVector.Unpolarized` : Zero-polarization axis predicate.
- `Optics.StokesVector.degreeOfPolarization` : Degree of polarization with `0 ≤ DoP ≤ 1`.
- `Optics.StokesVector.horizontal_add_vertical` : Incoherent sum of orthogonal states.

## iii. Table of contents

- A. Bundled Stokes vectors
- B. Incoherent superposition and scaling instances
- C. Polarization predicates and degree of polarization
- D. Canonical Stokes states

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 5. [ref: goldstein_polarized_light]

-/

@[expose] public noncomputable section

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
  have hlag :
      (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) -
          (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2 =
        (u.s1 * v.s2 - u.s2 * v.s1) ^ 2 + (u.s1 * v.s3 - u.s3 * v.s1) ^ 2 +
          (u.s2 * v.s3 - u.s3 * v.s2) ^ 2 := by
    ring
  have hcs :
      (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2 ≤
        (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) := by
    linarith [sq_nonneg (u.s1 * v.s2 - u.s2 * v.s1),
      sq_nonneg (u.s1 * v.s3 - u.s3 * v.s1),
      sq_nonneg (u.s2 * v.s3 - u.s3 * v.s2)]
  have hsq : (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2 ≤ (u.s0 * v.s0) ^ 2 := by
    calc
      (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) ^ 2
          ≤ (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) := hcs
      _ ≤ u.s0 ^ 2 * v.s0 ^ 2 :=
          mul_le_mul u.stokes_ineq v.stokes_ineq (by positivity) (sq_nonneg u.s0)
      _ = (u.s0 * v.s0) ^ 2 := by ring
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg u.s0_nonneg v.s0_nonneg]

/-!

## B. Incoherent superposition and scaling instances

-/

instance : Zero StokesVector where
  zero := ⟨0, 0, 0, 0, le_rfl, by norm_num⟩

instance : Inhabited StokesVector := ⟨0⟩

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
    have h1 : s.s1 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg s.s1, sq_nonneg s.s2, sq_nonneg s.s3])
    have h2 : s.s2 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg s.s1, sq_nonneg s.s2, sq_nonneg s.s3])
    have h3 : s.s3 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg s.s1, sq_nonneg s.s2, sq_nonneg s.s3])
    ext <;> simp [hs0, h1, h2, h3]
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
        have hdot := dot_le_mul_s0 u v
        calc
          (u.s1 + v.s1) ^ 2 + (u.s2 + v.s2) ^ 2 + (u.s3 + v.s3) ^ 2
              = (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) + (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) +
                  2 * (u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3) := by ring
          _ ≤ u.s0 ^ 2 + v.s0 ^ 2 + 2 * (u.s0 * v.s0) := by
              linarith [u.stokes_ineq, v.stokes_ineq, hdot]
          _ = (u.s0 + v.s0) ^ 2 := by ring }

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
    { s0 := (a : ℝ) * s.s0
      s1 := (a : ℝ) * s.s1
      s2 := (a : ℝ) * s.s2
      s3 := (a : ℝ) * s.s3
      s0_nonneg := mul_nonneg a.coe_nonneg s.s0_nonneg
      stokes_ineq := by
        have ha : 0 ≤ (a : ℝ) ^ 2 := sq_nonneg (a : ℝ)
        calc
          ((a : ℝ) * s.s1) ^ 2 + ((a : ℝ) * s.s2) ^ 2 + ((a : ℝ) * s.s3) ^ 2
              = (a : ℝ) ^ 2 * (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) := by ring
          _ ≤ (a : ℝ) ^ 2 * s.s0 ^ 2 := mul_le_mul_of_nonneg_left s.stokes_ineq ha
          _ = ((a : ℝ) * s.s0) ^ 2 := by ring }

@[simp]
lemma smul_s0 (a : ℝ≥0) (s : StokesVector) : (a • s).s0 = (a : ℝ) * s.s0 := rfl

@[simp]
lemma smul_s1 (a : ℝ≥0) (s : StokesVector) : (a • s).s1 = (a : ℝ) * s.s1 := rfl

@[simp]
lemma smul_s2 (a : ℝ≥0) (s : StokesVector) : (a • s).s2 = (a : ℝ) * s.s2 := rfl

@[simp]
lemma smul_s3 (a : ℝ≥0) (s : StokesVector) : (a • s).s3 = (a : ℝ) * s.s3 := rfl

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
def FullyPolarized (s : StokesVector) : Prop :=
  0 < s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- A completely unpolarized Stokes vector `(s0, 0, 0, 0)`. -/
def Unpolarized (s : StokesVector) : Prop :=
  s.s1 = 0 ∧ s.s2 = 0 ∧ s.s3 = 0

/-- The degree of polarization `√(s1² + s2² + s3²) / s0` (taking value `0` on the dark state). -/
def degreeOfPolarization (s : StokesVector) : ℝ :=
  Real.sqrt (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) / s.s0

/-- The degree of polarization is always nonnegative. -/
lemma degreeOfPolarization_nonneg (s : StokesVector) : 0 ≤ s.degreeOfPolarization :=
  div_nonneg (Real.sqrt_nonneg _) s.s0_nonneg

/-- The degree of polarization never exceeds `1`. -/
lemma degreeOfPolarization_le_one (s : StokesVector) : s.degreeOfPolarization ≤ 1 := by
  rcases eq_or_lt_of_le s.s0_nonneg with h0 | hpos
  · simp [degreeOfPolarization, ← h0]
  · rw [degreeOfPolarization, div_le_one hpos]
    calc
      Real.sqrt (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2)
          ≤ Real.sqrt (s.s0 ^ 2) := Real.sqrt_le_sqrt s.stokes_ineq
      _ = s.s0 := Real.sqrt_sq s.s0_nonneg

/-- Every fully polarized Stokes vector has degree of polarization `1`. -/
lemma degreeOfPolarization_eq_one_of_fullyPolarized {s : StokesVector} (h : s.FullyPolarized) :
    s.degreeOfPolarization = 1 := by
  rw [degreeOfPolarization, h.2, Real.sqrt_sq h.1.le, div_self h.1.ne']

/-- Every unpolarized Stokes vector has degree of polarization `0`. -/
lemma degreeOfPolarization_eq_zero_of_unpolarized {s : StokesVector} (h : s.Unpolarized) :
    s.degreeOfPolarization = 0 := by
  simp [degreeOfPolarization, h.1, h.2.1, h.2.2]

/-- Rescaling a Stokes vector by a positive intensity preserves its degree of polarization. -/
lemma degreeOfPolarization_smul {a : ℝ≥0} (ha : 0 < a) (s : StokesVector) :
    (a • s).degreeOfPolarization = s.degreeOfPolarization := by
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  rw [degreeOfPolarization, degreeOfPolarization]
  have hsq :
      (a • s).s1 ^ 2 + (a • s).s2 ^ 2 + (a • s).s3 ^ 2 =
        (a : ℝ) ^ 2 * (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) := by
    simp only [smul_s1, smul_s2, smul_s3]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha_pos.le, smul_s0,
    mul_div_mul_left _ _ ha_pos.ne']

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
lemma horizontal_fullyPolarized : horizontal.FullyPolarized := by
  simp only [FullyPolarized, horizontal]
  norm_num

/-- `rightCircular` is fully polarized. -/
lemma rightCircular_fullyPolarized : rightCircular.FullyPolarized := by
  simp only [FullyPolarized, rightCircular]
  norm_num

/-- `unpolarized` satisfies the `Unpolarized` predicate. -/
lemma unpolarized_isUnpolarized : unpolarized.Unpolarized :=
  ⟨rfl, rfl, rfl⟩

/-- Incoherent superposition of equal horizontal and vertical beams yields unpolarized light. -/
lemma horizontal_add_vertical : horizontal + vertical = (2 : ℝ≥0) • unpolarized := by
  (ext <;> simp [horizontal, vertical, unpolarized])
  norm_num

/-- Incoherent superposition of equal opposite circular beams yields unpolarized light. -/
lemma rightCircular_add_leftCircular :
    rightCircular + leftCircular = (2 : ℝ≥0) • unpolarized := by
  (ext <;> simp [rightCircular, leftCircular, unpolarized])
  norm_num

end StokesVector

end Optics
