/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong, Tong Liu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!

# Polarization

Core types, physical-cone predicates, and fixed algebraic conventions for classical
polarization optics.

## i. Overview

In this module we introduce the basic algebraic types for classical two-component
transverse polarization optics: Jones vectors (`JonesVec`), Jones matrices (`JonesMat`),
`2 × 2` complex coherency matrices (`CoherencyMatrix`), and four-component real Stokes
vectors (`Stokes`).

We fix the algebraic Stokes-to-coherency convention so that for a Stokes vector
`s = (s0, s1, s2, s3)`, the upper-right entry of the associated coherency matrix is
`(s.s2 - Complex.I * s.s3) / 2`, equivalently `s3 = -2 * (C 0 1).im`. Fixing this
sign early prevents downstream modules from silently mixing conventions. Connecting the
algebraic `rightCircular` (`s3 = +1`) and `leftCircular` (`s3 = -1`) labels to a
laboratory setup additionally requires fixing propagation, viewing, and time-harmonic
conventions; see `Physlib.Electromagnetism.Vacuum.HarmonicWave` for the real-field
monochromatic plane-wave development.

## ii. Key results

- `Optics.JonesVec` : Two-component complex transverse electric-field amplitude.
- `Optics.JonesMat` : Deterministic `2 × 2` complex Jones optical element.
- `Optics.CoherencyMatrix` : `2 × 2` complex polarization coherency matrix.
- `Optics.Stokes` : Four real Stokes coordinates `(s0, s1, s2, s3)`.
- `Optics.Stokes.Physical` : Closed Stokes-cone admissibility predicate.
- `Optics.Stokes.FullyPolarized` : Nonzero boundary of the physical Stokes cone.

## iii. Table of contents

- A. Jones and coherency types
- B. Stokes vectors and physicality
- C. Canonical Stokes states

## iv. References

- Existing real-field harmonic-wave ellipse development in
  `Physlib.Electromagnetism.Vacuum.HarmonicWave`.
- M. Born and E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999), Ch. 10 (coherency matrix & Stokes parameters).
- D. H. Goldstein, *Polarized Light*, 3rd ed., CRC Press (2011), Stokes parameters & Jones calculus.

-/

@[expose] public section

namespace Optics

/-!

## A. Jones and coherency types

-/

/-- A Jones vector is a two-component complex transverse electric-field amplitude. -/
abbrev JonesVec : Type := Fin 2 → ℂ

/-- A deterministic `2 × 2` complex Jones matrix representing a nondepolarizing optical element. -/
abbrev JonesMat : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- A `2 × 2` complex coherency matrix describing the second-order polarization state. -/
abbrev CoherencyMatrix : Type := Matrix (Fin 2) (Fin 2) ℂ

/-!

## B. Stokes vectors and physicality

-/

/-- Four real Stokes coordinates `(s0, s1, s2, s3)`.

In the accompanying coherency convention, `s3 = -2 * (C 0 1).im`. -/
@[ext]
structure Stokes where
  /-- Total intensity `S₀`. -/
  s0 : ℝ
  /-- Horizontal/vertical linear polarization difference `S₁`. -/
  s1 : ℝ
  /-- `+45° / -45°` diagonal linear polarization difference `S₂`. -/
  s2 : ℝ
  /-- Circular polarization component `S₃`. -/
  s3 : ℝ

namespace Stokes

/-- The closed Stokes cone of physically admissible classical polarization states. -/
def Physical (s : Stokes) : Prop :=
  0 ≤ s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 ≤ s.s0 ^ 2

/-- A nonzero Stokes state on the boundary of the physical Stokes cone. -/
def FullyPolarized (s : Stokes) : Prop :=
  0 < s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- Every fully polarized state is physically admissible. -/
lemma FullyPolarized.physical {s : Stokes} (h : s.FullyPolarized) : s.Physical :=
  ⟨h.1.le, h.2.le⟩

/-!

## C. Canonical Stokes states

-/

/-- Unit-intensity horizontal linear polarization `(1, 1, 0, 0)`. -/
def horizontal : Stokes := ⟨1, 1, 0, 0⟩

/-- Unit-intensity vertical linear polarization `(1, -1, 0, 0)`. -/
def vertical : Stokes := ⟨1, -1, 0, 0⟩

/-- Unit-intensity `+45°` diagonal linear polarization `(1, 0, 1, 0)`. -/
def diagonal : Stokes := ⟨1, 0, 1, 0⟩

/-- Unit-intensity `-45°` anti-diagonal linear polarization `(1, 0, -1, 0)`. -/
def antiDiagonal : Stokes := ⟨1, 0, -1, 0⟩

/-- Unit-intensity circular state with `s3 = +1` in the fixed algebraic convention.

Laboratory right/left handedness depends additionally on propagation, viewing, and
time-harmonic conventions. -/
def rightCircular : Stokes := ⟨1, 0, 0, 1⟩

/-- Unit-intensity circular state with `s3 = -1` in the fixed algebraic convention.

Laboratory right/left handedness depends additionally on propagation, viewing, and
time-harmonic conventions. -/
def leftCircular : Stokes := ⟨1, 0, 0, -1⟩

/-- Unit-intensity completely unpolarized state `(1, 0, 0, 0)`. -/
def unpolarized : Stokes := ⟨1, 0, 0, 0⟩

/-- The zero-intensity dark state `(0, 0, 0, 0)`. -/
def dark : Stokes := ⟨0, 0, 0, 0⟩

end Stokes

end Optics
