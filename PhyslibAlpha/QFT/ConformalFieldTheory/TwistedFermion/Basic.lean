/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Physlib.QFT.PerturbationTheory.FieldStatistics.ExchangeSign
public import Physlib.QuantumMechanics.Operators.OneDimension.Momentum
public import Physlib.QuantumMechanics.PlanckConstant
public import Physlib.Relativity.PauliMatrices.Basic
public import Physlib.Relativity.SpeedOfLight
public import Physlib.Units.WithDim.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.U1
/-!

# Twisted free Dirac fermion on a circle

Input data, U(1) boundary holonomy, single-particle massless Dirac Hamiltonian, and chiral
eigenmode spectrum of a (1+1)-dimensional Dirac fermion on a spatial circle with twisted U(1)
boundary conditions.

## i. Overview

A massless complex Dirac fermion on a spatial circle of circumference `L` with twisted U(1)
boundary condition `ψ(x + L) = -exp(2π i ν) ψ(x)` has a two-component chiral spinor
wavefunction `ψ : ℝ → Fin 2 → ℂ`. Whereas `Fermion.Dirac` in `Physlib.Relativity.Fermions.Dirac`
models four-component (3+1)-dimensional Dirac spinors under `SL(2, ℂ)`, a (1+1)-dimensional
Dirac spinor has two chiral components on which the single-particle massless Dirac Hamiltonian
acts as `H = c σ₃ p`, built from `SpeedOfLight`, the Pauli matrix `PauliMatrix.σ3`, and
`QuantumMechanics.OneDimension.momentumOperator` (carrying `Constants.ℏ`).

The boundary monodromy `exp(2π i ν)` defines an element of the global gauge group
`GlobalGaugeGroup.U1`. Integer shifts `ν ↦ ν + m` (large U(1) gauge transformations, or spectral
flow) leave this holonomy and the twisted boundary condition invariant. The case `ν = 0` is the
antiperiodic Neveu-Schwarz sector (`ψ(x + L) = -ψ(x)`), while `ν = 1/2` is the periodic Ramond
sector (`ψ(x + L) = ψ(x)`).

We prove that the chiral plane-wave spinors `chiralMode` with wavevectors
`k_m = (2π / L)(m + 1/2 + ν)` (`m ∈ ℤ`) satisfy the twisted boundary condition and are exact
eigenfunctions of the Dirac Hamiltonian with energies `± ℏ ω_m`, where
`ω_m = (2π c / L)(m + 1/2 + ν)` and `ℏ ω_m = (h c / L)(m + 1/2 + ν)`. Relative to the filled
Dirac sea on the open vacuum branch `|ν| < 1/2`, the positive particle and hole excitation
frequencies are `(2π c / L)(n + 1/2 + ν)` and `(2π c / L)(n + 1/2 - ν)` (`n ∈ ℕ`). The
fermionic exchange statistics are recorded via `FieldStatistic.fermionic`, and the frequency
dispersion relation is verified to be dimensionally correct using `WithDim`.

## ii. Key results

- `TwistedFermion` : input data `(circumference, twist)` for a massless (1+1)-dimensional Dirac
  fermion on a circle.
- `TwistedFermion.statistic`, `TwistedFermion.statistic_exchangeSign` : fermionic statistics via
  `FieldStatistic.fermionic`, giving exchange sign `-1`.
- `TwistedFermion.holonomy`, `TwistedFermion.holonomy_shiftTwist` : the boundary holonomy in
  `GlobalGaugeGroup.U1`, invariant under integer spectral-flow shifts.
- `TwistedFermion.diracHamiltonian` : single-particle massless (1+1)-dimensional Dirac
  Hamiltonian `c σ₃ p`.
- `TwistedFermion.chiralMode_satisfiesTwistedBoundaryCondition` : every chiral plane-wave spinor
  obeys the twisted boundary condition.
- `TwistedFermion.diracHamiltonian_chiralMode_zero`,
  `TwistedFermion.diracHamiltonian_chiralMode_one` : exact Dirac Hamiltonian eigenvalue equations
  for both chiralities.
- `TwistedFermion.particleFrequency`, `TwistedFermion.holeFrequency`,
  `TwistedFermion.particleEnergy`, `TwistedFermion.holeEnergy` : positive particle and hole
  excitations relative to the filled Dirac sea on `|ν| < 1/2`.
- `TwistedFermion.modeFrequencyRelation_isDimensionallyCorrect` : dimensional correctness of the
  mode frequency relation `ω = (2π q) c / L`.

## iii. Table of contents

- A. The twisted fermion on a circle
- B. Fermionic statistics, U(1) holonomy, and twisted boundary conditions
- C. The single-particle Dirac Hamiltonian and chiral eigenmodes
- D. Particle and hole excitations on the vacuum branch
- E. Dimensional correctness of the mode frequencies

## iv. References

* P. Ginsparg, *Applied Conformal Field Theory*, Les Houches Summer School 1988,
  Section 6 (https://arxiv.org/pdf/hep-th/9108028#page=71) and Section 7
  (https://arxiv.org/pdf/hep-th/9108028#page=80). [ref: ginsparg_1988_cft]
-/

@[expose] public section

namespace ConformalFieldTheory

noncomputable section

open Complex Real Constants PauliMatrix Dimension Matrix
open QuantumMechanics.OneDimension

/-!

## A. The twisted fermion on a circle

We specify a massless (1+1)-dimensional Dirac fermion on a spatial circle by its positive
circumference and dimensionless U(1) boundary twist parameter, corresponding to the boundary
condition `ψ(x + L) = -exp(2π i ν) ψ(x)`.

-/

/-- A massless (1+1)-dimensional Dirac fermion on a spatial circle of positive circumference `L`
with twisted U(1) boundary condition `ψ(x + L) = -exp(2π i ν) ψ(x)`. -/
structure TwistedFermion where
  /-- Circumference `L` of the spatial circle. -/
  circumference : ℝ
  /-- Dimensionless U(1) boundary twist parameter `ν`. -/
  twist : ℝ
  /-- Positivity of the circle circumference. -/
  circumference_pos : 0 < circumference

namespace TwistedFermion

variable (F : TwistedFermion)

@[simp]
lemma circumference_ne_zero : F.circumference ≠ 0 := F.circumference_pos.ne'

/-- The antiperiodic (Neveu-Schwarz) sector with zero boundary twist on a circle of given
positive circumference. -/
def neveuSchwarz (circumference : ℝ) (hL : 0 < circumference) : TwistedFermion where
  circumference := circumference
  twist := 0
  circumference_pos := hL

@[simp]
lemma neveuSchwarz_circumference (circumference : ℝ) (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).circumference = circumference := rfl

@[simp]
lemma neveuSchwarz_twist (circumference : ℝ) (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).twist = 0 := rfl

/-- The periodic (Ramond) sector with half-integer boundary twist (`twist = 1/2`) on a circle of
given positive circumference. -/
def ramond (circumference : ℝ) (hL : 0 < circumference) : TwistedFermion where
  circumference := circumference
  twist := 1 / 2
  circumference_pos := hL

@[simp]
lemma ramond_circumference (circumference : ℝ) (hL : 0 < circumference) :
    (ramond circumference hL).circumference = circumference := rfl

@[simp]
lemma ramond_twist (circumference : ℝ) (hL : 0 < circumference) :
    (ramond circumference hL).twist = 1 / 2 := rfl

/-- Charge conjugation of a twisted fermion, negating the boundary twist at fixed
circumference. -/
def chargeConjugate : TwistedFermion where
  circumference := F.circumference
  twist := -F.twist
  circumference_pos := F.circumference_pos

@[simp]
lemma chargeConjugate_circumference : F.chargeConjugate.circumference = F.circumference := rfl

@[simp]
lemma chargeConjugate_twist : F.chargeConjugate.twist = -F.twist := rfl

/-- Large U(1) gauge transformation (spectral flow) shifting the boundary twist by an integer. -/
def shiftTwist (m : ℤ) : TwistedFermion where
  circumference := F.circumference
  twist := F.twist + m
  circumference_pos := F.circumference_pos

@[simp]
lemma shiftTwist_circumference (m : ℤ) : (F.shiftTwist m).circumference = F.circumference := rfl

@[simp]
lemma shiftTwist_twist (m : ℤ) : (F.shiftTwist m).twist = F.twist + m := rfl

/-- Rescaling the circle circumference by a positive scale factor at fixed boundary twist. -/
def scaleCircumference (scale : ℝ) (hscale : 0 < scale) : TwistedFermion where
  circumference := scale * F.circumference
  twist := F.twist
  circumference_pos := mul_pos hscale F.circumference_pos

@[simp]
lemma scaleCircumference_circumference (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).circumference = scale * F.circumference := rfl

@[simp]
lemma scaleCircumference_twist (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).twist = F.twist := rfl

/-!

## B. Fermionic statistics, U(1) holonomy, and twisted boundary conditions

A twisted Dirac fermion obeys fermionic statistics (`FieldStatistic.fermionic`), which supplies
the minus sign in its zero-point vacuum energy. Its boundary monodromy `exp(2π i ν)` is a phase
in `GlobalGaugeGroup.U1`, invariant under integer spectral-flow shifts `ν ↦ ν + m`.

-/

/-- The field statistics of the twisted Dirac fermion. -/
def statistic : FieldStatistic := FieldStatistic.fermionic

/-- Exchanging two identical twisted Dirac fermion operators gives the fermionic sign `-1`. -/
@[simp]
lemma statistic_exchangeSign : FieldStatistic.exchangeSign statistic statistic = -1 :=
  FieldStatistic.fermionic_exchangeSign_fermionic

/-- The complex U(1) phase `exp(2π i ν)` entering the twisted boundary condition, as a unit
complex number. -/
def holonomyPhase : unitary ℂ :=
  ⟨Complex.exp (2 * Real.pi * I * F.twist), by
    rw [Unitary.mem_iff]
    have hstar : star (Complex.exp (2 * Real.pi * I * F.twist)) =
        Complex.exp (-(2 * Real.pi * I * F.twist)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, add_neg_cancel,
      Complex.exp_zero]
    exact ⟨rfl, rfl⟩⟩

@[simp]
lemma holonomyPhase_val :
    (F.holonomyPhase : ℂ) = Complex.exp (2 * Real.pi * I * F.twist) := rfl

/-- The Neveu-Schwarz sector has trivial U(1) holonomy phase `1`. -/
@[simp]
lemma holonomyPhase_neveuSchwarz (circumference : ℝ) (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).holonomyPhase = 1 := by
  apply Subtype.ext
  simp [holonomyPhase_val]

/-- The Ramond sector has U(1) holonomy phase `-1`. -/
lemma holonomyPhase_ramond (circumference : ℝ) (hL : 0 < circumference) :
    ((ramond circumference hL).holonomyPhase : ℂ) = -1 := by
  rw [holonomyPhase_val, ramond_twist]
  have harg : (2 * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Charge conjugation inverts the U(1) holonomy phase. -/
@[simp]
lemma holonomyPhase_chargeConjugate : F.chargeConjugate.holonomyPhase = F.holonomyPhase⁻¹ := by
  apply Subtype.ext
  rw [holonomyPhase_val, chargeConjugate_twist]
  have hinv : ((F.holonomyPhase⁻¹ : unitary ℂ) : ℂ) =
      Complex.exp (-(2 * Real.pi * I * F.twist)) := by
    have hval : ((F.holonomyPhase⁻¹ : unitary ℂ) : ℂ) = star (F.holonomyPhase : ℂ) := rfl
    rw [hval, holonomyPhase_val, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hinv]
  congr 1
  push_cast
  ring

/-- Shifting the boundary twist by an integer leaves the U(1) holonomy phase unchanged. -/
@[simp]
lemma holonomyPhase_shiftTwist (m : ℤ) : (F.shiftTwist m).holonomyPhase = F.holonomyPhase := by
  apply Subtype.ext
  rw [holonomyPhase_val, holonomyPhase_val, shiftTwist_twist]
  have hsplit : 2 * (Real.pi : ℂ) * I * ((F.twist + (m : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * I * F.twist + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The U(1) boundary holonomy as an element of `GlobalGaugeGroup.U1`. -/
def holonomy : GlobalGaugeGroup.U1.toSubgroup :=
  GlobalGaugeGroup.U1.groupEquiv F.holonomyPhase

/-- The Neveu-Schwarz sector has identity holonomy in `GlobalGaugeGroup.U1`. -/
@[simp]
lemma holonomy_neveuSchwarz (circumference : ℝ) (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).holonomy = 1 := by
  simp only [holonomy, holonomyPhase_neveuSchwarz, map_one]

/-- Charge conjugation inverts the U(1) holonomy in `GlobalGaugeGroup.U1`. -/
@[simp]
lemma holonomy_chargeConjugate : F.chargeConjugate.holonomy = F.holonomy⁻¹ := by
  simp only [holonomy, holonomyPhase_chargeConjugate, map_inv]

/-- Large U(1) gauge transformations (integer twist shifts) preserve the boundary holonomy. -/
@[simp]
lemma holonomy_shiftTwist (m : ℤ) : (F.shiftTwist m).holonomy = F.holonomy := by
  simp only [holonomy, holonomyPhase_shiftTwist]

/-- A two-component Dirac spinor wavefunction on the real line satisfies the twisted U(1)
boundary condition of the circle if translating by the circumference multiplies it by
`-exp(2π i ν)`. -/
def SatisfiesTwistedBoundaryCondition (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ x : ℝ, ψ (x + F.circumference) = (-(F.holonomyPhase : ℂ)) • ψ x

/-- Shifting the boundary twist by an integer leaves the twisted boundary condition unchanged. -/
lemma satisfiesTwistedBoundaryCondition_shiftTwist_iff (m : ℤ) (ψ : ℝ → Fin 2 → ℂ) :
    (F.shiftTwist m).SatisfiesTwistedBoundaryCondition ψ ↔
      F.SatisfiesTwistedBoundaryCondition ψ := by
  simp only [SatisfiesTwistedBoundaryCondition, shiftTwist_circumference, holonomyPhase_shiftTwist]

/-- In the Neveu-Schwarz sector, the twisted boundary condition is antiperiodicity
`ψ(x + L) = -ψ(x)`. -/
lemma satisfiesTwistedBoundaryCondition_neveuSchwarz_iff (circumference : ℝ)
    (hL : 0 < circumference) (ψ : ℝ → Fin 2 → ℂ) :
    (neveuSchwarz circumference hL).SatisfiesTwistedBoundaryCondition ψ ↔
      ∀ x : ℝ, ψ (x + circumference) = -ψ x := by
  simp only [SatisfiesTwistedBoundaryCondition, neveuSchwarz_circumference,
    holonomyPhase_neveuSchwarz, OneMemClass.coe_one, neg_smul, one_smul]

/-- In the Ramond sector, the twisted boundary condition is periodicity `ψ(x + L) = ψ(x)`. -/
lemma satisfiesTwistedBoundaryCondition_ramond_iff (circumference : ℝ)
    (hL : 0 < circumference) (ψ : ℝ → Fin 2 → ℂ) :
    (ramond circumference hL).SatisfiesTwistedBoundaryCondition ψ ↔
      ∀ x : ℝ, ψ (x + circumference) = ψ x := by
  simp only [SatisfiesTwistedBoundaryCondition, ramond_circumference, holonomyPhase_ramond,
    neg_neg, one_smul]

/-!

## C. The single-particle Dirac Hamiltonian and chiral eigenmodes

The single-particle massless (1+1)-dimensional Dirac Hamiltonian is `H = c σ₃ p`, where `c` is
the speed of light, `σ₃` is the third Pauli matrix (chirality operator), and `p = -i ℏ ∂_x` is
the one-dimensional momentum operator. Its chiral plane-wave eigenmodes have wavevectors
`k_m = (2π / L)(m + 1/2 + ν)` for `m ∈ ℤ`, with angular frequencies `ω_m = c k_m` and
single-particle energies `± ℏ ω_m`.

-/

/-- The single-particle massless (1+1)-dimensional Dirac Hamiltonian `H = c σ₃ p`, acting on
two-component chiral spinors via the third Pauli matrix `σ3` and the one-dimensional momentum
operator `p = -i ℏ ∂_x`. -/
def diracHamiltonian (c : SpeedOfLight) (ψ : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  fun x => ((c : ℝ) : ℂ) • (σ3 *ᵥ fun s => momentumOperator (fun y => ψ y s) x)

/-- The `m`-th quantized wavevector `(2π / L)(m + 1/2 + ν)` allowed by the twisted boundary
condition on the circle. -/
def modeWavevector (m : ℤ) : ℝ :=
  (2 * Real.pi / F.circumference) * ((m : ℝ) + 1 / 2 + F.twist)

/-- The `m`-th signed angular frequency `(2π c / L)(m + 1/2 + ν)` of a chiral mode propagating
at the given speed of light. -/
def modeFrequency (c : SpeedOfLight) (m : ℤ) : ℝ :=
  (c : ℝ) * F.modeWavevector m

lemma modeFrequency_eq (c : SpeedOfLight) (m : ℤ) :
    F.modeFrequency c m =
      (2 * Real.pi * (c : ℝ) / F.circumference) * ((m : ℝ) + 1 / 2 + F.twist) := by
  rw [modeFrequency, modeWavevector]
  ring

/-- The fundamental energy quantum `h c / L = 2π ℏ c / L` of a massless particle on a circle of
circumference `L`. -/
def fundamentalEnergy (c : SpeedOfLight) : ℝ :=
  (h : ℝ) * (c : ℝ) / F.circumference

/-- The fundamental energy quantum is strictly positive. -/
lemma fundamentalEnergy_pos (c : SpeedOfLight) : 0 < F.fundamentalEnergy c :=
  div_pos (mul_pos h_pos c.val_pos) F.circumference_pos

/-- The fundamental energy quantum is nonzero. -/
@[simp]
lemma fundamentalEnergy_ne_zero (c : SpeedOfLight) : F.fundamentalEnergy c ≠ 0 :=
  (F.fundamentalEnergy_pos c).ne'

/-- Expressed in terms of reduced Planck's constant `ℏ`, the fundamental energy quantum equals
`2π ℏ c / L`. -/
lemma fundamentalEnergy_eq_two_pi_hbar (c : SpeedOfLight) :
    F.fundamentalEnergy c = 2 * Real.pi * (ℏ : ℝ) * (c : ℝ) / F.circumference := by
  rw [fundamentalEnergy, h_eq_two_pi_hbar]

/-- The `m`-th signed single-particle energy `ℏ ω_m` of a right-moving chiral mode. -/
def modeEnergy (c : SpeedOfLight) (m : ℤ) : ℝ :=
  (ℏ : ℝ) * F.modeFrequency c m

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the `m`-th chiral mode energy
equals `(h c / L)(m + 1/2 + ν)`. -/
lemma modeEnergy_eq_fundamentalEnergy_mul (c : SpeedOfLight) (m : ℤ) :
    F.modeEnergy c m = F.fundamentalEnergy c * ((m : ℝ) + 1 / 2 + F.twist) := by
  rw [modeEnergy, modeFrequency_eq, fundamentalEnergy_eq_two_pi_hbar]
  ring

/-- The chiral plane-wave spinor eigenmode of chirality index `s` (`0` for `σ₃ = +1`, `1` for
`σ₃ = -1`) and integer mode number `m`. -/
def chiralMode (s : Fin 2) (m : ℤ) : ℝ → Fin 2 → ℂ :=
  fun x => Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)) • Pi.single s (1 : ℂ)

/-- Every chiral plane-wave spinor satisfies the twisted U(1) boundary condition on the circle. -/
lemma chiralMode_satisfiesTwistedBoundaryCondition (s : Fin 2) (m : ℤ) :
    F.SatisfiesTwistedBoundaryCondition (F.chiralMode s m) := by
  intro x
  simp only [chiralMode, holonomyPhase_val]
  rw [smul_smul]
  congr 1
  have hshift : I * (F.modeWavevector m : ℂ) * ((x + F.circumference : ℝ) : ℂ) =
      I * (F.modeWavevector m : ℂ) * (x : ℂ) +
        (Real.pi * I + 2 * Real.pi * I * F.twist + (m : ℂ) * (2 * Real.pi * I)) := by
    have hL : (F.circumference : ℂ) ≠ 0 := by exact_mod_cast F.circumference_ne_zero
    rw [modeWavevector]
    push_cast
    field_simp [hL]
    ring
  rw [hshift, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- Each chiral plane-wave spinor is an eigenfunction of the massless Dirac Hamiltonian, with
eigenvalue `+ℏ ω_m` for the upper component (`σ₃ = +1`) and `-ℏ ω_m` for the lower component
(`σ₃ = -1`). -/
lemma diracHamiltonian_chiralMode (c : SpeedOfLight) (s : Fin 2) (m : ℤ) :
    diracHamiltonian c (F.chiralMode s m) =
      fun x => (if s = 0 then (F.modeEnergy c m : ℂ) else -(F.modeEnergy c m : ℂ)) •
        F.chiralMode s m x := by
  funext x
  have hderiv : deriv (fun y : ℝ => Complex.exp (I * (F.modeWavevector m : ℂ) * (y : ℂ))) x =
      (I * (F.modeWavevector m : ℂ)) *
        Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)) := by
    have hinner : HasDerivAt (fun y : ℝ => I * (F.modeWavevector m : ℂ) * (y : ℂ))
        (I * (F.modeWavevector m : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * (F.modeWavevector m : ℂ))
    simpa [mul_comm] using (hinner.cexp).deriv
  have hmom_exp : momentumOperator
      (fun y : ℝ => Complex.exp (I * (F.modeWavevector m : ℂ) * (y : ℂ))) x =
      (ℏ : ℂ) * (F.modeWavevector m : ℂ) *
        Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)) := by
    rw [momentumOperator, hderiv]
    calc
      -I * (ℏ : ℂ) * (I * (F.modeWavevector m : ℂ) *
          Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)))
          = (-(I * I)) * (ℏ : ℂ) * (F.modeWavevector m : ℂ) *
              Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)) := by ring
      _ = (ℏ : ℂ) * (F.modeWavevector m : ℂ) *
            Complex.exp (I * (F.modeWavevector m : ℂ) * (x : ℂ)) := by
            rw [Complex.I_mul_I]
            ring
  have hmom_zero : momentumOperator (fun _ : ℝ => (0 : ℂ)) x = 0 := by
    rw [momentumOperator, deriv_const', mul_zero]
  have h00 : σ3 0 0 = 1 := rfl
  have h01 : σ3 0 1 = 0 := rfl
  have h10 : σ3 1 0 = 0 := rfl
  have h11 : σ3 1 1 = -1 := rfl
  ext i
  fin_cases s <;> fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, diracHamiltonian, chiralMode, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, h00, h01, hmom_exp,
      hmom_zero, one_mul, add_zero, ↓reduceIte, modeEnergy, modeFrequency, Complex.ofReal_mul]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, diracHamiltonian, chiralMode, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, h10, h11, hmom_zero,
      zero_mul, add_zero, ↓reduceIte]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, diracHamiltonian, chiralMode, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, h00, h01, hmom_zero,
      zero_mul, add_zero, Fin.reduceEq, ↓reduceIte]
  · simp only [Fin.mk_one, Fin.isValue, diracHamiltonian, chiralMode, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, h10, h11, hmom_exp,
      hmom_zero, neg_mul, one_mul, zero_add, Fin.reduceEq, ↓reduceIte, modeEnergy,
      modeFrequency, Complex.ofReal_mul]
    ring

/-- The upper-component chiral mode (`σ₃ = +1`) is an eigenfunction of the massless Dirac
Hamiltonian with eigenvalue `+ℏ ω_m`. -/
lemma diracHamiltonian_chiralMode_zero (c : SpeedOfLight) (m : ℤ) :
    diracHamiltonian c (F.chiralMode 0 m) =
      fun x => (F.modeEnergy c m : ℂ) • F.chiralMode 0 m x := by
  simpa only [↓reduceIte] using F.diracHamiltonian_chiralMode c 0 m

/-- The lower-component chiral mode (`σ₃ = -1`) is an eigenfunction of the massless Dirac
Hamiltonian with eigenvalue `-ℏ ω_m`. -/
lemma diracHamiltonian_chiralMode_one (c : SpeedOfLight) (m : ℤ) :
    diracHamiltonian c (F.chiralMode 1 m) =
      fun x => (-(F.modeEnergy c m : ℂ)) • F.chiralMode 1 m x := by
  simpa only [Fin.reduceEq, ↓reduceIte] using F.diracHamiltonian_chiralMode c 1 m

/-!

## D. Particle and hole excitations on the vacuum branch

Relative to the filled Dirac sea on the open vacuum branch `|ν| < 1/2`, the positive-energy
excitations of the right-moving (`σ₃ = +1`) chirality split into particle modes (`m = n ≥ 0`,
frequency `(2π c / L)(n + 1/2 + ν)`) and hole modes (`m = -(n + 1) < 0`, frequency
`(2π c / L)(n + 1/2 - ν)`). For the left-moving (`σ₃ = -1`) chirality the Hamiltonian eigenvalue
changes sign, exchanging particle and hole branches (`ν ↦ -ν`).

-/

/-- The positive particle excitation angular frequency `(2π c / L)(n + 1/2 + ν)` of the
right-moving chirality at nonnegative mode index `n`. -/
def particleFrequency (c : SpeedOfLight) (n : ℕ) : ℝ :=
  F.modeFrequency c n

/-- Closed form for the `n`-th particle excitation angular frequency. -/
lemma particleFrequency_eq (c : SpeedOfLight) (n : ℕ) :
    F.particleFrequency c n =
      (2 * Real.pi * (c : ℝ) / F.circumference) * ((n : ℝ) + 1 / 2 + F.twist) := by
  simp only [particleFrequency, modeFrequency_eq, Int.cast_natCast]

/-- On the open vacuum branch `|ν| < 1/2`, every particle angular frequency is strictly
positive. -/
lemma particleFrequency_pos (c : SpeedOfLight) (hν : |F.twist| < 1 / 2) (n : ℕ) :
    0 < F.particleFrequency c n := by
  rw [particleFrequency_eq]
  have hscale : 0 < 2 * Real.pi * (c : ℝ) / F.circumference :=
    div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) c.val_pos) F.circumference_pos
  have hmode : 0 < (n : ℝ) + 1 / 2 + F.twist := by
    have hlo := (abs_lt.mp hν).1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_pos hscale hmode

/-- The positive hole excitation angular frequency `(2π c / L)(n + 1/2 - ν)` of the right-moving
chirality at nonnegative mode index `n`, corresponding to removing a negative-energy Dirac-sea
state with mode number `m = -(n + 1)`. -/
def holeFrequency (c : SpeedOfLight) (n : ℕ) : ℝ :=
  -F.modeFrequency c (-(n : ℤ) - 1)

/-- Closed form for the `n`-th hole excitation angular frequency. -/
lemma holeFrequency_eq (c : SpeedOfLight) (n : ℕ) :
    F.holeFrequency c n =
      (2 * Real.pi * (c : ℝ) / F.circumference) * ((n : ℝ) + 1 / 2 - F.twist) := by
  rw [holeFrequency, modeFrequency_eq]
  push_cast
  ring

/-- On the open vacuum branch `|ν| < 1/2`, every hole angular frequency is strictly positive. -/
lemma holeFrequency_pos (c : SpeedOfLight) (hν : |F.twist| < 1 / 2) (n : ℕ) :
    0 < F.holeFrequency c n := by
  rw [holeFrequency_eq]
  have hscale : 0 < 2 * Real.pi * (c : ℝ) / F.circumference :=
    div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) c.val_pos) F.circumference_pos
  have hmode : 0 < (n : ℝ) + 1 / 2 - F.twist := by
    have hhi := (abs_lt.mp hν).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_pos hscale hmode

/-- Charge conjugation exchanges particle and hole angular frequencies. -/
lemma particleFrequency_chargeConjugate (c : SpeedOfLight) (n : ℕ) :
    F.chargeConjugate.particleFrequency c n = F.holeFrequency c n := by
  rw [particleFrequency_eq, holeFrequency_eq, chargeConjugate_circumference, chargeConjugate_twist]
  ring

/-- Charge conjugation exchanges hole and particle angular frequencies. -/
lemma holeFrequency_chargeConjugate (c : SpeedOfLight) (n : ℕ) :
    F.chargeConjugate.holeFrequency c n = F.particleFrequency c n := by
  rw [holeFrequency_eq, particleFrequency_eq, chargeConjugate_circumference, chargeConjugate_twist]
  ring

/-- The positive particle excitation energy `ℏ ω_n^p` at nonnegative mode index `n`. -/
def particleEnergy (c : SpeedOfLight) (n : ℕ) : ℝ :=
  (ℏ : ℝ) * F.particleFrequency c n

lemma particleEnergy_eq_modeEnergy (c : SpeedOfLight) (n : ℕ) :
    F.particleEnergy c n = F.modeEnergy c n := rfl

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the `n`-th particle
excitation energy is `(h c / L)(n + 1/2 + ν)`. -/
lemma particleEnergy_eq_fundamentalEnergy_mul (c : SpeedOfLight) (n : ℕ) :
    F.particleEnergy c n = F.fundamentalEnergy c * ((n : ℝ) + 1 / 2 + F.twist) := by
  rw [particleEnergy, particleFrequency_eq, fundamentalEnergy_eq_two_pi_hbar]
  ring

/-- On the open vacuum branch `|ν| < 1/2`, every particle excitation energy is strictly
positive. -/
lemma particleEnergy_pos (c : SpeedOfLight) (hν : |F.twist| < 1 / 2) (n : ℕ) :
    0 < F.particleEnergy c n :=
  mul_pos ℏ_pos (F.particleFrequency_pos c hν n)

/-- The positive hole excitation energy `ℏ ω_n^h` at nonnegative mode index `n`. -/
def holeEnergy (c : SpeedOfLight) (n : ℕ) : ℝ :=
  (ℏ : ℝ) * F.holeFrequency c n

lemma holeEnergy_eq_neg_modeEnergy (c : SpeedOfLight) (n : ℕ) :
    F.holeEnergy c n = -F.modeEnergy c (-(n : ℤ) - 1) := by
  rw [holeEnergy, holeFrequency, modeEnergy, mul_neg]

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the `n`-th hole excitation
energy is `(h c / L)(n + 1/2 - ν)`. -/
lemma holeEnergy_eq_fundamentalEnergy_mul (c : SpeedOfLight) (n : ℕ) :
    F.holeEnergy c n = F.fundamentalEnergy c * ((n : ℝ) + 1 / 2 - F.twist) := by
  rw [holeEnergy, holeFrequency_eq, fundamentalEnergy_eq_two_pi_hbar]
  ring

/-- On the open vacuum branch `|ν| < 1/2`, every hole excitation energy is strictly positive. -/
lemma holeEnergy_pos (c : SpeedOfLight) (hν : |F.twist| < 1 / 2) (n : ℕ) :
    0 < F.holeEnergy c n :=
  mul_pos ℏ_pos (F.holeFrequency_pos c hν n)

/-!

## E. Dimensional correctness of the mode frequencies

Using `WithDim`, we verify that the dispersion relation `ω = (2π q) c / L` connecting the speed
of light `c` (dimension `L T⁻¹`), the circle circumference `L` (dimension `L`), and an angular
frequency `ω` (dimension `T⁻¹`) is invariant under every change of units.

-/

/-- The dispersion relation `ω = (2π q) c / L` for a dimensionless shifted mode number `q`,
stated on dimension-tagged speed, length, and inverse-time quantities. -/
def ModeFrequencyRelation (q : ℝ) (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (circumference : WithDim L𝓭 ℝ)
    (frequency : WithDim T𝓭⁻¹ ℝ) : Prop :=
  frequency = (2 * Real.pi * q) • WithDim.cast (c / circumference)

/-- The mode frequency dispersion relation `ω = (2π q) c / L` is dimensionally correct: it holds
in one system of units if and only if it holds in every system of units. -/
lemma modeFrequencyRelation_isDimensionallyCorrect (q : ℝ) :
    IsDimensionallyCorrect (ModeFrequencyRelation q) := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, ModeFrequencyRelation,
    WithDim.div_scaleUnit, WithDim.cast_scaleUnit]
  intro u1 u2 c L ω
  rw [← LinearUnitDependent.scaleUnit_smul, UnitDependent.scaleUnit_injective]

end TwistedFermion

end

end ConformalFieldTheory
