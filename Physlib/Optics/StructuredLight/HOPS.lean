/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Stokes

/-!

# Higher-Order Poincaré Sphere and Spin–Orbit Optics

Foundational algebraic structures for structured light: orbital angular momentum (`OAMMode`),
symmetric Higher-Order Poincaré Sphere states (`HOPSState`) built directly on
`Optics.StokesVector`, and the proper spin–orbit optical operator group (`HOPSOp`) capturing wave
plates, rotators, and `q`-plates.

## i. Overview

We model:
1. Integer topological charges `OAMMode`, their additive composition under coaxial spiral phase
   elements, sign flip under mirror reflection, and discrete azimuthal sector orthogonality.
2. Symmetric Higher-Order Poincaré Sphere states `HOPSState` pairing an integer vector-vortex
   order `order : ℤ` with a bundled physical `StokesVector`, preserving incoherent superposition
   within the same order and nonnegative intensity scaling.
3. Proper `SO(3)` spin–orbit optical operators `HOPSOp` forming the semidirect product `ℤ ⋊ V₄`
   acting on `HOPSState`, including `vectorOrderShift`, `halfWavePlateH`, `halfWavePlateD`,
   `rotator90`, and half-wave `q`-plates (`qPlateHalfInt`, `qPlate`).

## ii. Key results

- `Optics.OAMMode` : Integer topological charge mode with composition and reflection laws.
- `Optics.OAMMode.distinct_bounded_charges_orthogonal` : Discrete azimuthal sector orthogonality.
- `Optics.HOPSState` : Higher-Order Poincaré Sphere state pairing `order : ℤ` with `StokesVector`.
- `Optics.HOPSState.isOrthogonal_radial_azimuthal` : Radial and azimuthal modes are orthogonal.
- `Optics.HOPSOp` : Proper spin–orbit operator group (`Group` and `MulAction` on `HOPSState`).
- `Optics.HOPSOp.qPlateHalfInt_involutive` : Half-wave `q`-plates are self-inverse.
- `Optics.HOPSOp.qPlateHalfInt_mul_qPlateHalfInt` : Cascading two `q`-plates shifts vector order.
- `Optics.HOPSOp.qPlateHalfInt_smul_rightVortex_zero` : Spin-to-orbit conversion of circular light.

## iii. Table of contents

- A. Orbital angular momentum modes
- B. Higher-Order Poincaré Sphere states
- C. Spin–orbit optical operators

## iv. References

- L. Allen, M. W. Beijersbergen, R. J. C. Spreeuw, and J. P. Woerdman, *Orbital angular momentum
  of light and the transformation of Laguerre–Gaussian laser modes*, Phys. Rev. A 45, 8185 (1992).
  [ref: allen1992_oam]
- L. Marrucci, C. Manzo, and D. Paparo, *Optical spin-to-orbital angular momentum conversion in
  inhomogeneous anisotropic media*, Phys. Rev. Lett. 96, 163905 (2006). [ref: marrucci2006_qplate]
- G. Milione, H. I. Sztul, D. A. Nolan, and R. R. Alfano, *Higher-order Poincaré sphere, Stokes
  parameters, and the angular momentum of light*, Phys. Rev. Lett. 107, 053601 (2011).
  [ref: milione2011_hops]

-/

@[expose] public section

open scoped NNReal

namespace Optics

/-!

## A. Orbital angular momentum modes

-/

/-- An orbital angular momentum (OAM) optical mode indexed by integer topological charge `ℓ`. -/
@[ext]
structure OAMMode where
  /-- Integer azimuthal topological charge `ℓ`. -/
  charge : ℤ
  deriving DecidableEq

namespace OAMMode

/-- Fundamental Gaussian mode (`ℓ = 0`). -/
def fundamental : OAMMode := ⟨0⟩

/-- Coaxial composition (e.g., cascading spiral phase plates) adds topological charges. -/
def compose (m₁ m₂ : OAMMode) : OAMMode := ⟨m₁.charge + m₂.charge⟩

/-- Planar mirror reflection flips azimuthal helicity (`ℓ ↦ -ℓ`). -/
def reflect (m : OAMMode) : OAMMode := ⟨-m.charge⟩

@[simp]
lemma compose_charge (m₁ m₂ : OAMMode) : (compose m₁ m₂).charge = m₁.charge + m₂.charge := rfl

@[simp]
lemma reflect_charge (m : OAMMode) : (reflect m).charge = -m.charge := rfl

lemma compose_fundamental_left (m : OAMMode) : compose fundamental m = m := by
  ext
  simp [compose, fundamental]

lemma compose_fundamental_right (m : OAMMode) : compose m fundamental = m := by
  ext
  simp [compose, fundamental]

lemma compose_assoc (m₁ m₂ m₃ : OAMMode) :
    compose (compose m₁ m₂) m₃ = compose m₁ (compose m₂ m₃) := by
  ext
  simp [compose, add_assoc]

lemma compose_comm (m₁ m₂ : OAMMode) : compose m₁ m₂ = compose m₂ m₁ := by
  ext
  simp [compose, add_comm]

lemma reflect_involutive (m : OAMMode) : reflect (reflect m) = m := by
  ext
  simp [reflect]

lemma reflect_compose (m₁ m₂ : OAMMode) :
    reflect (compose m₁ m₂) = compose (reflect m₁) (reflect m₂) := by
  ext
  simp [reflect, compose]
  omega

/-- Total topological charge of a cascade of OAM optical elements. -/
def totalCharge (xs : List OAMMode) : ℤ :=
  xs.foldl (fun acc m => acc + m.charge) 0

private lemma totalCharge_foldl_shift (xs : List OAMMode) (init : ℤ) :
    xs.foldl (fun acc m => acc + m.charge) init = init + totalCharge xs := by
  induction xs generalizing init with
  | nil => simp [totalCharge]
  | cons x xs ih =>
    simp only [totalCharge, List.foldl_cons] at ih ⊢
    rw [ih (init + x.charge), ih (0 + x.charge)]
    omega

/-- Topological charge is additive under cascade concatenation. -/
lemma totalCharge_append (xs ys : List OAMMode) :
    totalCharge (xs ++ ys) = totalCharge xs + totalCharge ys := by
  simp only [totalCharge, List.foldl_append]
  rw [totalCharge_foldl_shift ys (List.foldl (fun acc m => acc + m.charge) 0 xs)]
  rfl

/-- Reflecting every element in a cascade negates its total topological charge. -/
lemma totalCharge_map_reflect (xs : List OAMMode) :
    totalCharge (xs.map reflect) = -totalCharge xs := by
  induction xs with
  | nil => simp [totalCharge]
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, List.map_append, totalCharge_append,
      totalCharge_append, ih]
    simp [totalCharge, reflect]
    omega

/-- Two OAM modes share a discrete azimuthal `ℤ / Nℤ` sector iff `N ∣ (ℓ₁ - ℓ₂)`. -/
def ShareSector (N : ℕ) (m₁ m₂ : OAMMode) : Prop :=
  (N : ℤ) ∣ (m₁.charge - m₂.charge)

lemma shareSector_refl (N : ℕ) (m : OAMMode) : ShareSector N m m := by
  simp [ShareSector]

/-- Distinct OAM charges in `[0, N)` occupy distinct discrete azimuthal sectors. -/
lemma distinct_bounded_charges_orthogonal {N : ℕ} {m₁ m₂ : OAMMode}
    (h1_nonneg : 0 ≤ m₁.charge) (h1_lt : m₁.charge < N)
    (h2_nonneg : 0 ≤ m₂.charge) (h2_lt : m₂.charge < N)
    (hne : m₁ ≠ m₂) : ¬ ShareSector N m₁ m₂ := by
  intro ⟨k, hk⟩
  have hdiff_ne : m₁.charge - m₂.charge ≠ 0 := by
    intro hzero
    exact hne (OAMMode.ext (by omega))
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    simp at hk
    exact hdiff_ne hk
  have hk_abs : 1 ≤ Int.natAbs k := by omega
  have hbound : (N : ℤ) ≤ Int.natAbs (m₁.charge - m₂.charge) := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right N hk_abs)
  omega

end OAMMode

/-!

## B. Higher-Order Poincaré Sphere states

-/

/-- A state on the symmetric Higher-Order Poincaré Sphere pairing an integer vector-vortex order
`order : ℤ` with a physically admissible `Optics.StokesVector`. -/
@[ext]
structure HOPSState where
  /-- Integer symmetric vector-vortex order `ℓ`. -/
  order : ℤ
  /-- Bundled physical Stokes vector on the sphere of order `ℓ`. -/
  stokes : StokesVector

namespace HOPSState

/-- Incoherent superposition of two HOPS states sharing the same topological order. -/
def addSameOrder (u v : HOPSState) (_horder : u.order = v.order) : HOPSState where
  order := u.order
  stokes := u.stokes + v.stokes

@[simp]
lemma addSameOrder_order (u v : HOPSState) (horder : u.order = v.order) :
    (addSameOrder u v horder).order = u.order := rfl

@[simp]
lemma addSameOrder_stokes (u v : HOPSState) (horder : u.order = v.order) :
    (addSameOrder u v horder).stokes = u.stokes + v.stokes := rfl

instance : SMul ℝ≥0 HOPSState where
  smul a s := ⟨s.order, a • s.stokes⟩

@[simp]
lemma smul_order (a : ℝ≥0) (s : HOPSState) : (a • s).order = s.order := rfl

@[simp]
lemma smul_stokes (a : ℝ≥0) (s : HOPSState) : (a • s).stokes = a • s.stokes := rfl

/-- A HOPS state is fully polarized iff its underlying Stokes vector is fully polarized. -/
def IsFullyPolarized (s : HOPSState) : Prop := s.stokes.IsFullyPolarized

/-- A HOPS state is unpolarized iff its underlying Stokes vector is unpolarized. -/
def IsUnpolarized (s : HOPSState) : Prop := s.stokes.IsUnpolarized

/-- Two HOPS states are orthogonal iff they share the same order and have orthogonal Stokes
vectors. -/
def IsOrthogonal (u v : HOPSState) : Prop :=
  u.order = v.order ∧ u.stokes.IsOrthogonal v.stokes

/-- Unit-intensity radial polarization state of order `ℓ`. -/
def radial (order : ℤ) : HOPSState := ⟨order, StokesVector.horizontal⟩

/-- Unit-intensity azimuthal polarization state of order `ℓ`. -/
def azimuthal (order : ℤ) : HOPSState := ⟨order, StokesVector.vertical⟩

/-- Unit-intensity right-circular optical vortex state (`s3 = +1`) of order `ℓ`. -/
def rightVortex (order : ℤ) : HOPSState := ⟨order, StokesVector.rightCircular⟩

/-- Unit-intensity left-circular optical vortex state (`s3 = -1`) of order `ℓ`. -/
def leftVortex (order : ℤ) : HOPSState := ⟨order, StokesVector.leftCircular⟩

/-- Radial and azimuthal vector beams of the same order are orthogonal. -/
lemma isOrthogonal_radial_azimuthal (order : ℤ) :
    IsOrthogonal (radial order) (azimuthal order) :=
  ⟨rfl, StokesVector.isOrthogonal_horizontal_vertical⟩

/-- Opposite-handed circular vortex beams of the same order are orthogonal. -/
lemma isOrthogonal_rightVortex_leftVortex (order : ℤ) :
    IsOrthogonal (rightVortex order) (leftVortex order) :=
  ⟨rfl, StokesVector.isOrthogonal_rightCircular_leftCircular⟩

end HOPSState

/-!

## C. Spin–orbit optical operators

-/

/-- Proper `SO(3)` spin–orbit optical operator acting on `HOPSState` via the semidirect product
`ℤ ⋊ V₄`:
- `order ↦ sign3 * order + deltaOrder`,
- `(s1, s2, s3) ↦ (sign1 * s1, sign2 * s2, sign3 * s3)`.

The constraint `sign1 * sign2 * sign3 = 1` restricts the Stokes action to proper `SO(3)`
rotations. -/
@[ext]
structure HOPSOp where
  /-- Additive shift in topological order (or target sum under handedness flip). -/
  deltaOrder : ℤ
  /-- Sign flip on `s1`. -/
  sign1 : ℤ
  /-- Sign flip on `s2`. -/
  sign2 : ℤ
  /-- Sign flip on `s3` (circular handedness flip when `-1`). -/
  sign3 : ℤ
  /-- Involution law `sign1 * sign1 = 1`. -/
  sign1_sq : sign1 * sign1 = 1
  /-- Involution law `sign2 * sign2 = 1`. -/
  sign2_sq : sign2 * sign2 = 1
  /-- Involution law `sign3 * sign3 = 1`. -/
  sign3_sq : sign3 * sign3 = 1
  /-- Proper orientation `det = sign1 * sign2 * sign3 = 1`. -/
  det_one : sign1 * sign2 * sign3 = 1

namespace HOPSOp

private lemma signed_sq (ε : ℤ) (x : ℝ) (hε : ε * ε = 1) :
    ((ε : ℝ) * x) ^ 2 = x ^ 2 := by
  have hεR : (ε : ℝ) * (ε : ℝ) = 1 := by exact_mod_cast hε
  calc
    ((ε : ℝ) * x) ^ 2 = ((ε : ℝ) * (ε : ℝ)) * x ^ 2 := by ring
    _ = x ^ 2 := by rw [hεR, one_mul]

private lemma signed_sq_int (ε x : ℤ) (hε : ε * ε = 1) :
    (ε * x) * (ε * x) = x * x := by
  calc
    (ε * x) * (ε * x) = (ε * ε) * (x * x) := by ring
    _ = x * x := by rw [hε, one_mul]

instance : One HOPSOp where
  one := ⟨0, 1, 1, 1, rfl, rfl, rfl, rfl⟩

instance : Mul HOPSOp where
  mul op2 op1 :=
    { deltaOrder := op2.deltaOrder + op2.sign3 * op1.deltaOrder
      sign1 := op2.sign1 * op1.sign1
      sign2 := op2.sign2 * op1.sign2
      sign3 := op2.sign3 * op1.sign3
      sign1_sq := by rw [signed_sq_int op2.sign1 op1.sign1 op2.sign1_sq, op1.sign1_sq]
      sign2_sq := by rw [signed_sq_int op2.sign2 op1.sign2 op2.sign2_sq, op1.sign2_sq]
      sign3_sq := by rw [signed_sq_int op2.sign3 op1.sign3 op2.sign3_sq, op1.sign3_sq]
      det_one := by
        calc
          (op2.sign1 * op1.sign1) * (op2.sign2 * op1.sign2) * (op2.sign3 * op1.sign3)
              = (op2.sign1 * op2.sign2 * op2.sign3) *
                  (op1.sign1 * op1.sign2 * op1.sign3) := by ring
          _ = 1 := by rw [op2.det_one, op1.det_one, one_mul] }

instance : Inv HOPSOp where
  inv op :=
    { deltaOrder := -(op.sign3 * op.deltaOrder)
      sign1 := op.sign1
      sign2 := op.sign2
      sign3 := op.sign3
      sign1_sq := op.sign1_sq
      sign2_sq := op.sign2_sq
      sign3_sq := op.sign3_sq
      det_one := op.det_one }

instance : Group HOPSOp where
  mul_assoc a b c := by
    ext
    · change (a.deltaOrder + a.sign3 * b.deltaOrder) + (a.sign3 * b.sign3) * c.deltaOrder =
        a.deltaOrder + a.sign3 * (b.deltaOrder + b.sign3 * c.deltaOrder)
      ring
    · change (a.sign1 * b.sign1) * c.sign1 = a.sign1 * (b.sign1 * c.sign1)
      ring
    · change (a.sign2 * b.sign2) * c.sign2 = a.sign2 * (b.sign2 * c.sign2)
      ring
    · change (a.sign3 * b.sign3) * c.sign3 = a.sign3 * (b.sign3 * c.sign3)
      ring
  one_mul a := by
    ext
    · change 0 + 1 * a.deltaOrder = a.deltaOrder; ring
    · change 1 * a.sign1 = a.sign1; ring
    · change 1 * a.sign2 = a.sign2; ring
    · change 1 * a.sign3 = a.sign3; ring
  mul_one a := by
    ext
    · change a.deltaOrder + a.sign3 * 0 = a.deltaOrder; ring
    · change a.sign1 * 1 = a.sign1; ring
    · change a.sign2 * 1 = a.sign2; ring
    · change a.sign3 * 1 = a.sign3; ring
  inv_mul_cancel a := by
    ext
    · change -(a.sign3 * a.deltaOrder) + a.sign3 * a.deltaOrder = 0; ring
    · exact a.sign1_sq
    · exact a.sign2_sq
    · exact a.sign3_sq

/-- Sign-flip action of a spin–orbit operator on a bundled `StokesVector`. -/
def actStokes (op : HOPSOp) (s : StokesVector) : StokesVector where
  s0 := s.s0
  s1 := (op.sign1 : ℝ) * s.s1
  s2 := (op.sign2 : ℝ) * s.s2
  s3 := (op.sign3 : ℝ) * s.s3
  s0_nonneg := s.s0_nonneg
  stokes_ineq := by
    rw [signed_sq op.sign1 s.s1 op.sign1_sq,
      signed_sq op.sign2 s.s2 op.sign2_sq,
      signed_sq op.sign3 s.s3 op.sign3_sq]
    exact s.stokes_ineq

instance : SMul HOPSOp HOPSState where
  smul op s := ⟨op.sign3 * s.order + op.deltaOrder, actStokes op s.stokes⟩

instance : MulAction HOPSOp HOPSState where
  one_smul s := by
    ext
    · change 1 * s.order + 0 = s.order; ring
    · change s.stokes.s0 = s.stokes.s0; rfl
    · change ((1 : ℤ) : ℝ) * s.stokes.s1 = s.stokes.s1; simp
    · change ((1 : ℤ) : ℝ) * s.stokes.s2 = s.stokes.s2; simp
    · change ((1 : ℤ) : ℝ) * s.stokes.s3 = s.stokes.s3; simp
  mul_smul a b s := by
    ext
    · change (a.sign3 * b.sign3) * s.order + (a.deltaOrder + a.sign3 * b.deltaOrder) =
        a.sign3 * (b.sign3 * s.order + b.deltaOrder) + a.deltaOrder
      ring
    · rfl
    · change ((a.sign1 * b.sign1 : ℤ) : ℝ) * s.stokes.s1 =
        (a.sign1 : ℝ) * ((b.sign1 : ℝ) * s.stokes.s1)
      push_cast; ring
    · change ((a.sign2 * b.sign2 : ℤ) : ℝ) * s.stokes.s2 =
        (a.sign2 : ℝ) * ((b.sign2 : ℝ) * s.stokes.s2)
      push_cast; ring
    · change ((a.sign3 * b.sign3 : ℤ) : ℝ) * s.stokes.s3 =
        (a.sign3 : ℝ) * ((b.sign3 : ℝ) * s.stokes.s3)
      push_cast; ring

/-- Pure azimuthal vector-order shift `ℓ ↦ ℓ + Δℓ` preserving all Stokes components. -/
def vectorOrderShift (Δℓ : ℤ) : HOPSOp := ⟨Δℓ, 1, 1, 1, rfl, rfl, rfl, rfl⟩

/-- Horizontal fast-axis half-wave plate (`ℓ ↦ -ℓ`, `(s1, s2, s3) ↦ (s1, -s2, -s3)`). -/
def halfWavePlateH : HOPSOp := ⟨0, 1, -1, -1, rfl, rfl, rfl, rfl⟩

/-- Diagonal (`+45°`) half-wave plate (`ℓ ↦ -ℓ`, `(s1, s2, s3) ↦ (-s1, s2, -s3)`). -/
def halfWavePlateD : HOPSOp := ⟨0, -1, 1, -1, rfl, rfl, rfl, rfl⟩

/-- Uniform `90°` polarization rotator swapping radial and azimuthal beams of the same order. -/
def rotator90 : HOPSOp := ⟨0, -1, -1, 1, rfl, rfl, rfl, rfl⟩

/-- Half-wave `q`-plate parameterized by `twoQ = 2 * q : ℤ` (covering half-integer plates). -/
def qPlateHalfInt (twoQ : ℤ) : HOPSOp := ⟨twoQ, 1, -1, -1, rfl, rfl, rfl, rfl⟩

/-- Integer-charge half-wave `q`-plate specializing `qPlateHalfInt (2 * q)`. -/
def qPlate (q : ℤ) : HOPSOp := qPlateHalfInt (2 * q)

/-- `rotator90` maps a radial beam to the azimuthal beam of the same order. -/
lemma rotator90_smul_radial (order : ℤ) :
    rotator90 • HOPSState.radial order = HOPSState.azimuthal order := by
  ext <;> norm_num [rotator90, HOPSState.radial, HOPSState.azimuthal, actStokes,
    StokesVector.horizontal, StokesVector.vertical, HSMul.hSMul, SMul.smul]

/-- `rotator90` maps an azimuthal beam to the radial beam of the same order. -/
lemma rotator90_smul_azimuthal (order : ℤ) :
    rotator90 • HOPSState.azimuthal order = HOPSState.radial order := by
  ext <;> norm_num [rotator90, HOPSState.radial, HOPSState.azimuthal, actStokes,
    StokesVector.horizontal, StokesVector.vertical, HSMul.hSMul, SMul.smul]

/-- Every half-wave `q`-plate is an involution in `HOPSOp`. -/
lemma qPlateHalfInt_involutive (twoQ : ℤ) :
    qPlateHalfInt twoQ * qPlateHalfInt twoQ = 1 := by
  ext
  · change twoQ + (-1) * twoQ = 0; ring
  · change (1 : ℤ) * 1 = 1; ring
  · change (-1 : ℤ) * (-1) = 1; ring
  · change (-1 : ℤ) * (-1) = 1; ring

/-- Cascading two half-wave `q`-plates produces a pure vector-order shift `twoQ₂ - twoQ₁`. -/
lemma qPlateHalfInt_mul_qPlateHalfInt (twoQ₂ twoQ₁ : ℤ) :
    qPlateHalfInt twoQ₂ * qPlateHalfInt twoQ₁ = vectorOrderShift (twoQ₂ - twoQ₁) := by
  ext
  · change twoQ₂ + (-1) * twoQ₁ = twoQ₂ - twoQ₁; ring
  · change (1 : ℤ) * 1 = 1; ring
  · change (-1 : ℤ) * (-1) = 1; ring
  · change (-1 : ℤ) * (-1) = 1; ring

/-- A half-wave `q`-plate converts a fundamental right-circular beam into a left-circular optical
vortex of order `twoQ`. -/
lemma qPlateHalfInt_smul_rightVortex_zero (twoQ : ℤ) :
    qPlateHalfInt twoQ • HOPSState.rightVortex 0 = HOPSState.leftVortex twoQ := by
  ext <;> norm_num [qPlateHalfInt, HOPSState.rightVortex, HOPSState.leftVortex, actStokes,
    StokesVector.rightCircular, StokesVector.leftCircular, HSMul.hSMul, SMul.smul]

/-- A half-wave `q`-plate converts a fundamental left-circular beam into a right-circular optical
vortex of order `twoQ`. -/
lemma qPlateHalfInt_smul_leftVortex_zero (twoQ : ℤ) :
    qPlateHalfInt twoQ • HOPSState.leftVortex 0 = HOPSState.rightVortex twoQ := by
  ext <;> norm_num [qPlateHalfInt, HOPSState.rightVortex, HOPSState.leftVortex, actStokes,
    StokesVector.rightCircular, StokesVector.leftCircular, HSMul.hSMul, SMul.smul]

end HOPSOp

end Optics
