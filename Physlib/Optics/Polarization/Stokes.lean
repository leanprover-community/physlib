/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu, Zhi Kai Pong
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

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
- `Optics.StokesVector.toVec` : Coordinate embedding `StokesVector → (Fin 4 → ℝ)`.
- `Optics.StokesVector.dot_le_mul_s0` : Cauchy–Schwarz bound on Stokes spatial components.
- `Optics.StokesVector.instAddCommMonoid` : Incoherent superposition of Stokes vectors.
- `Optics.StokesVector.instModuleNNReal` : Nonnegative intensity scaling cone structure.
- `Optics.StokesVector.IsFullyPolarized` : Pure polarization boundary predicate.
- `Optics.StokesVector.IsUnpolarized` : Zero-polarization axis predicate.
- `Optics.StokesVector.IsOrthogonal` : Orthogonal pure polarization states.
- `Optics.StokesVector.IsOrthogonal.isFullyPolarized` : Orthogonality implies full polarization.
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

/-- View a bundled Stokes vector as a four-component real coordinate vector `![s0, s1, s2, s3]`. -/
def toVec (s : StokesVector) : Fin 4 → ℝ :=
  ![s.s0, s.s1, s.s2, s.s3]

@[simp]
lemma toVec_zero_idx (s : StokesVector) : s.toVec 0 = s.s0 := rfl

@[simp]
lemma toVec_one_idx (s : StokesVector) : s.toVec 1 = s.s1 := rfl

@[simp]
lemma toVec_two_idx (s : StokesVector) : s.toVec 2 = s.s2 := rfl

@[simp]
lemma toVec_three_idx (s : StokesVector) : s.toVec 3 = s.s3 := rfl

@[simp]
lemma toVec_zero : (0 : StokesVector).toVec = 0 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl

@[simp]
lemma toVec_add (u v : StokesVector) : (u + v).toVec = u.toVec + v.toVec := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl

@[simp]
lemma toVec_smul (a : ℝ≥0) (s : StokesVector) : (a • s).toVec = (a : ℝ) • s.toVec := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl

lemma toVec_injective : Function.Injective toVec := by
  intro u v h
  ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

/-!

## C. Polarization predicates and degree of polarization

-/

/-- A nonzero Stokes vector lying on the boundary of the Poincaré cone. -/
structure IsFullyPolarized (s : StokesVector) : Prop where
  /-- Positivity of total intensity `0 < S₀`. -/
  s0_pos : 0 < s.s0
  /-- Saturation of the Poincaré-sphere bound `S₁² + S₂² + S₃² = S₀²`. -/
  stokes_eq : s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- A completely unpolarized Stokes vector `(s0, 0, 0, 0)`. -/
structure IsUnpolarized (s : StokesVector) : Prop where
  /-- Vanishing horizontal/vertical linear polarization `S₁ = 0`. -/
  s1_eq_zero : s.s1 = 0
  /-- Vanishing diagonal linear polarization `S₂ = 0`. -/
  s2_eq_zero : s.s2 = 0
  /-- Vanishing circular polarization `S₃ = 0`. -/
  s3_eq_zero : s.s3 = 0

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
  rw [degreeOfPolarization, h.stokes_eq, Real.sqrt_sq h.s0_pos.le, div_self h.s0_pos.ne']

/-- Every unpolarized Stokes vector has degree of polarization `0`. -/
lemma IsUnpolarized.degreeOfPolarization_eq_zero {s : StokesVector} (h : IsUnpolarized s) :
    s.degreeOfPolarization = 0 := by
  simp [degreeOfPolarization, h.s1_eq_zero, h.s2_eq_zero, h.s3_eq_zero]

/-- Rescaling a Stokes vector by a positive intensity preserves its degree of polarization. -/
lemma degreeOfPolarization_smul {a : ℝ≥0} (ha : 0 < a) (s : StokesVector) :
    (a • s).degreeOfPolarization = s.degreeOfPolarization := by
  simp [degreeOfPolarization, mul_pow, ← mul_add, mul_div_mul_left, ha.ne']

/-- Two nonzero beams are orthogonally polarized when their spatial Stokes components
satisfy `u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3 = -(u.s0 * v.s0)`. -/
structure IsOrthogonal (u v : StokesVector) : Prop where
  /-- Positivity of the first beam's total intensity `0 < u.s0`. -/
  left_s0_pos : 0 < u.s0
  /-- Positivity of the second beam's total intensity `0 < v.s0`. -/
  right_s0_pos : 0 < v.s0
  /-- Antipodal spatial Stokes inner product `u · v = -(u.s0 * v.s0)`. -/
  orthogonal_eq : u.s1 * v.s1 + u.s2 * v.s2 + u.s3 * v.s3 = -(u.s0 * v.s0)

lemma IsOrthogonal.symm {u v : StokesVector} (h : IsOrthogonal u v) : IsOrthogonal v u where
  left_s0_pos := h.right_s0_pos
  right_s0_pos := h.left_s0_pos
  orthogonal_eq := by simpa only [mul_comm] using h.orthogonal_eq

/-- Orthogonal Stokes vectors are necessarily fully polarized. -/
lemma IsOrthogonal.isFullyPolarized {u v : StokesVector} (h : IsOrthogonal u v) :
    IsFullyPolarized u ∧ IsFullyPolarized v := by
  have hcs : u.s0 ^ 2 * v.s0 ^ 2 ≤
      (u.s1 ^ 2 + u.s2 ^ 2 + u.s3 ^ 2) * (v.s1 ^ 2 + v.s2 ^ 2 + v.s3 ^ 2) := by
    rw [← mul_pow, ← neg_sq, ← h.orthogonal_eq]
    linarith [sq_nonneg (u.s1 * v.s2 - u.s2 * v.s1),
      sq_nonneg (u.s1 * v.s3 - u.s3 * v.s1),
      sq_nonneg (u.s2 * v.s3 - u.s3 * v.s2)]
  refine ⟨⟨h.left_s0_pos, ?_⟩, ⟨h.right_s0_pos, ?_⟩⟩
  · nlinarith only [hcs, u.stokes_ineq, v.stokes_ineq, sq_pos_of_pos h.right_s0_pos]
  · nlinarith only [hcs, u.stokes_ineq, v.stokes_ineq, sq_pos_of_pos h.left_s0_pos]

/-- In the incoherent sum of orthogonal beams, the squared polarized intensity
is the squared difference of the incident intensities. -/
lemma IsOrthogonal.polarizedIntensity_sq_add {u v : StokesVector} (h : IsOrthogonal u v) :
    (u + v).s1 ^ 2 + (u + v).s2 ^ 2 + (u + v).s3 ^ 2 = (u.s0 - v.s0) ^ 2 := by
  obtain ⟨hu, hv⟩ := h.isFullyPolarized
  simp only [add_s1, add_s2, add_s3]
  linarith only [hu.stokes_eq, hv.stokes_eq, h.orthogonal_eq]

/-- The degree of polarization of an incoherent sum of orthogonal beams is the
absolute intensity difference divided by the total intensity. -/
lemma IsOrthogonal.degreeOfPolarization_add {u v : StokesVector} (h : IsOrthogonal u v) :
    (u + v).degreeOfPolarization = |u.s0 - v.s0| / (u.s0 + v.s0) := by
  rw [degreeOfPolarization, h.polarizedIntensity_sq_add, Real.sqrt_sq_eq_abs, add_s0]

/-- An incoherent sum of equally intense orthogonal beams is unpolarized. -/
lemma IsOrthogonal.isUnpolarized_add {u v : StokesVector} (h : IsOrthogonal u v)
    (hs0 : u.s0 = v.s0) : IsUnpolarized (u + v) := by
  have hs : (u + v).s1 ^ 2 + (u + v).s2 ^ 2 + (u + v).s3 ^ 2 = 0 := by
    rw [h.polarizedIntensity_sq_add, hs0, sub_self, zero_pow two_ne_zero]
  constructor <;> nlinarith only [hs]

/-- The incoherent sum of two fully polarized beams is unpolarized if and only if
the beams are orthogonally polarized and have equal intensity. -/
lemma isUnpolarized_add_iff {u v : StokesVector} (hu : IsFullyPolarized u)
    (hv : IsFullyPolarized v) :
    IsUnpolarized (u + v) ↔ IsOrthogonal u v ∧ u.s0 = v.s0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [add_s1, add_s2, add_s3, add_eq_zero_iff_eq_neg] at h1 h2 h3
    have hsq : u.s0 ^ 2 = v.s0 ^ 2 := by
      rw [← hu.stokes_eq, ← hv.stokes_eq, h1, h2, h3]
      ring
    have heq : u.s0 = v.s0 := (sq_eq_sq₀ u.s0_nonneg v.s0_nonneg).mp hsq
    refine ⟨⟨hu.s0_pos, hv.s0_pos, ?_⟩, heq⟩
    rw [h1, h2, h3, heq]
    linarith only [hv.stokes_eq]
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
  constructor <;> norm_num [horizontal]

/-- `vertical` is fully polarized. -/
lemma isFullyPolarized_vertical : IsFullyPolarized vertical := by
  constructor <;> norm_num [vertical]

/-- `diagonal` is fully polarized. -/
lemma isFullyPolarized_diagonal : IsFullyPolarized diagonal := by
  constructor <;> norm_num [diagonal]

/-- `antiDiagonal` is fully polarized. -/
lemma isFullyPolarized_antiDiagonal : IsFullyPolarized antiDiagonal := by
  constructor <;> norm_num [antiDiagonal]

/-- `rightCircular` is fully polarized. -/
lemma isFullyPolarized_rightCircular : IsFullyPolarized rightCircular := by
  constructor <;> norm_num [rightCircular]

/-- `leftCircular` is fully polarized. -/
lemma isFullyPolarized_leftCircular : IsFullyPolarized leftCircular := by
  constructor <;> norm_num [leftCircular]

/-- `unpolarized` satisfies the `IsUnpolarized` predicate. -/
lemma isUnpolarized_unpolarized : IsUnpolarized unpolarized :=
  ⟨rfl, rfl, rfl⟩

lemma isOrthogonal_horizontal_vertical : IsOrthogonal horizontal vertical where
  left_s0_pos := isFullyPolarized_horizontal.s0_pos
  right_s0_pos := isFullyPolarized_vertical.s0_pos
  orthogonal_eq := by norm_num [horizontal, vertical]

lemma isOrthogonal_diagonal_antiDiagonal : IsOrthogonal diagonal antiDiagonal where
  left_s0_pos := isFullyPolarized_diagonal.s0_pos
  right_s0_pos := isFullyPolarized_antiDiagonal.s0_pos
  orthogonal_eq := by norm_num [diagonal, antiDiagonal]

lemma isOrthogonal_rightCircular_leftCircular : IsOrthogonal rightCircular leftCircular where
  left_s0_pos := isFullyPolarized_rightCircular.s0_pos
  right_s0_pos := isFullyPolarized_leftCircular.s0_pos
  orthogonal_eq := by norm_num [rightCircular, leftCircular]

end StokesVector

end Optics
