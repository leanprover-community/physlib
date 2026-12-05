/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Physlib.Thermodynamics.SimpleSystems.WallsAndConstraints

/-!
# Thermodynamic postulates

Callen's four thermodynamic postulates specify the existence of equilibrium
states, entropy maximization under wall constraints as the criterion for
equilibrium, and the properties of entropy.

## i. Overview

In this file, `Postulate1` asserts that at least one equilibrium state exists
by requiring the type `State` to be nonempty. It also asserts that internal
energy, volume, and component mole numbers uniquely determine each state
by requiring the coordinate function `toEquilibriumState` to be injective.

`Postulate2` asserts that a final composite state is in equilibrium
(`IsCompositeEquilibrium`) if and only if it satisfies the entropy
maximization condition (`IsEntropyMaximum`). The `maximization` field
records this statement. The `entropy` field gives the composite entropy
function being maximized. The `subsystemEntropy` field gives the entropy
of each subsystem as a function of its equilibrium state.

`IsEntropyMaximum` requires each subsystem state of the initial composite
state to belong to its admissible domain. It also requires the final
composite state to belong to `constrainedStates` and maximize composite
entropy on that set. The composite states in `constrainedStates` have
each subsystem state in its admissible domain, satisfy the supplied wall
constraints, and have the same total internal energy, total volume, and
total mole number of each chemical component as the initial composite
state. Existence of a final equilibrium state is not asserted.

`Postulate3` asserts through its `additive` field that composite entropy
equals the sum of subsystem entropies whenever every subsystem state
belongs to its admissible domain. Its `homogeneous` field asserts that
scaling a subsystem state by a positive factor scales its entropy by the
same factor, provided both states belong to that subsystem's admissible
domain.

The postulate also requires each subsystem entropy to be continuous on
its admissible domain and differentiable in that domain's interior,
through its `continuous` and `differentiable` fields, respectively. The
differentiability requirement also applies to composite entropy whenever
all subsystem states lie in the interiors of their domains. Furthermore,
within each subsystem's admissible domain, the postulate requires entropy
to increase strictly with internal energy when volume and component mole
numbers are held fixed, as expressed by its `increasingInEnergy` field.
Also, the derivative with respect to internal energy must be strictly
positive in that domain's interior, as required by the
`positiveEnergyDerivative` field.

`Postulate4` asserts that zero temperature implies zero entropy. Here,
temperature is the derivative of internal energy with respect to entropy
at fixed volume and component mole numbers. The postulate assumes an
energy representation `U` that recovers each admissible state's internal
energy from its entropy, volume, and component mole numbers, as required
by `IsEnergyRepresentation`.

The zero-derivative condition is expressed by `HasDerivWithinAt`, with
the derivative taken within the set of entropy values attained by
admissible states at the fixed volume and component mole numbers.
The assertion applies to entropy values in this set satisfying
`UniqueDiffWithinAt`, which ensures uniqueness of the derivative
within the set.

## ii. Key results

* `Postulate1`: asserts that equilibrium states exist and are uniquely
  determined by internal energy, volume, and component mole numbers.

* `constrainedStates` defines the candidate composite states for entropy
  maximization. Each candidate satisfies the supplied wall constraints,
  preserves the initial (whole) composite state's total internal energy,
  total volume, and total mole number of each chemical component, and
  assigns each subsystem a state in that subsystem's admissible domain.

* `IsEntropyMaximum`: requires the final composite state `state_F` to belong
  to `constrainedStates` and to maximize entropy among all candidate composite
  states. It also requires each initial subsystem state `state_0 i` to belong
  to its admissible domain `D i`.

* `Postulate2`: asserts that a final composite state `state_F` is in
  equilibrium if and only if it satisfies `IsEntropyMaximum` for the
  composite entropy function `entropy`.

* `Postulate3`: requires additivity of composite entropy, homogeneity of
  degree one and continuity of each subsystem entropy, and interior
  differentiability of both subsystem and composite entropy. Each
  subsystem entropy must also increase strictly with internal energy at
  fixed volume and component mole numbers and have a strictly positive
  energy derivative at interior states.

* `isEntropyMaximum_subsystemEntropySum`: proves that a composite equilibrium
  state maximizes the sum of subsystem entropies under the constraints,
  assuming `Postulate2` and `Postulate3`.

* `Postulate4`: requires zero entropy when the derivative of internal
  energy with respect to entropy is zero. The derivative is taken within
  the set of admissible states' entropies with volume and component mole
  numbers held fixed. The postulate applies at points in this set where
  `UniqueDiffWithinAt` ensures uniqueness of the derivative within the set.

## iii. Table of contents

- A. Postulate I: equilibrium states
- B. Postulate II: entropy maximization
- C. Postulate III: properties of entropy
- D. Postulate IV: zero entropy at zero temperature

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985.

* Section 1.5, p. 13: Postulate I. [ref: callen1985]
* Section 1.9, p. 26: closed composite systems and the release of internal constraints.
  [ref: callen1985]
* Section 1.10, p. 27: Postulate II. [ref: callen1985]
* Section 1.10, p. 28: Postulate III. [ref: callen1985]
* Section 1.10, p. 29, Eq. (1.7): the derivative of entropy with respect
  to internal energy is strictly positive at fixed volume and component
  mole numbers. [ref: callen1985]
* Section 1.10, p. 30: Postulate IV. [ref: callen1985]
-/

@[expose] public section

namespace Thermodynamics

open scoped BigOperators

/-!
## A. Postulate I: equilibrium states
-/

/-- Postulate I asserts that a simple system has at least one equilibrium
state (`Nonempty State`) and that its internal energy, volume, and component
mole numbers uniquely determine each state (injectivity of `toEquilibriumState`). -/
structure Postulate1 {r : ℕ}
    (State : Type*)
    (toEquilibriumState : State → EquilibriumState r) : Prop where

  /-- At least one equilibrium macrostate exists. -/
  equilibrium_state_exists : Nonempty State

  /-- Two equilibrium states with the same coordinates `(U, V, N)` are equal. -/
  equilibrium_state_determined_by_UVN :
    Function.Injective toEquilibriumState

/-!
## B. Postulate II: entropy maximization
-/

/-- `constrainedStates` contains the candidate composite states for entropy
maximization. Each candidate has admissible subsystem states and satisfies
the constraints specified by `walls`. The outermost walls preserve the initial
state's total internal energy, total volume, and total mole number of each
component. -/
def constrainedStates {r n : ℕ}
    (D : Fin n → Set (EquilibriumState r))
    (walls : Finset (Fin n) → Wall r)
    (state_0 : CompositeState r n) :
    Set (CompositeState r n) :=
  {state |
    (∀ i, state i ∈ D i) ∧
    Constraints walls state_0 state ∧
    Constraints isolatingOutermostWalls state_0 state}

/-- `IsEntropyMaximum` requires the final composite state `state_F` to belong
to `constrainedStates` and to maximize entropy `S` among the candidates
satisfying the constraints determined by `walls` and `state_0`. Each initial
subsystem state `state_0 i` must also belong to its admissible domain `D i`. -/
def IsEntropyMaximum {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (S : CompositeState r n → ℝ)
    (walls : Finset (Fin n) → Wall r)
    (state_0 state_F : CompositeState r n) : Prop :=
  /- Require the initial subsystem states to be admissible. -/
  (∀ i, state_0 i ∈ D i) ∧
    /- Require the final state to be admissible and satisfy the constraints. -/
    state_F ∈ constrainedStates D walls state_0 ∧
    /- Every admissible state satisfying the constraints must have entropy
       no greater than that of `state_F`. -/
    IsMaxOn S (constrainedStates D walls state_0) state_F

/-- Postulate II asserts that a final composite state `state_F` is in
equilibrium if and only if it maximizes composite entropy under the
constraints (`IsEntropyMaximum`). The postulate does not assert that
a final equilibrium state exists. -/
structure Postulate2 {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)} : Type where
  /-- `IsCompositeEquilibrium walls state_0 state_F` means that the final composite
  state `state_F` is in equilibrium under the supplied wall restrictions. The initial
  composite state `state_0` supplies the totals that must be preserved. -/
  IsCompositeEquilibrium : (Finset (Fin n) → Wall r) →
    CompositeState r n → CompositeState r n → Prop
  /-- Composite entropy as a function of the subsystem equilibrium states. -/
  entropy : (Fin n → EquilibriumState r) → ℝ
  /-- Entropy of each subsystem as a function of that subsystem's equilibrium state. -/
  subsystemEntropy : Fin n → EquilibriumState r → ℝ
  /-- The final composite state `state_F` is in equilibrium if and only if
  it maximizes composite entropy under the constraints determined by `walls`
  and `state_0`, as specified by `IsEntropyMaximum`. -/
  maximization :
    ∀ walls state_0 state_F,
      IsCompositeEquilibrium walls state_0 state_F ↔
        IsEntropyMaximum (D := D) entropy walls state_0 state_F

/-!
## C. Postulate III: properties of entropy
-/

/-- For a composite state `state`, `subsystemEntropySum` adds the entropies
`S_subsystem i (state i)` of all subsystems `i`. `IsEntropyAdditive` requires
the composite entropy to equal this sum whenever every subsystem state
belongs to its admissible domain (Callen, Eq. (1.4)). -/
def subsystemEntropySum {r n : ℕ}
    (S_subsystem : Fin n → EquilibriumState r → ℝ) :
    CompositeState r n → ℝ :=
  fun state => ∑ i, S_subsystem i (state i)

/-- `IsEntropyAdditive` requires composite entropy to equal the sum of
subsystem entropies whenever every subsystem state belongs to its
admissible domain. -/
def IsEntropyAdditive {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (S : CompositeState r n → ℝ)
    (S_subsystem : Fin n → EquilibriumState r → ℝ) : Prop :=
  ∀ state : CompositeState r n,
    (∀ i, state i ∈ D i) →
      S state = subsystemEntropySum S_subsystem state

/-- `IsEntropyHomogeneous` asserts that entropy scales by the same positive
factor as the state whenever both the original and scaled states lie in `D`. -/
def IsEntropyHomogeneous {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ) : Prop :=
  ∀ (scale : ℝ), 0 < scale → ∀ state ∈ D, scale • state ∈ D →
    S (scale • state) = scale * S state

/-- `IsEntropyDifferentiable` asserts that each subsystem entropy is
differentiable in its domain's interior. Composite entropy is differentiable
whenever all subsystem states lie in the interiors of their domains. -/
structure IsEntropyDifferentiable
    {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (S_total : CompositeState r n → ℝ)
    (S_subsystem : Fin n → EquilibriumState r → ℝ) : Prop where
  /-- Each subsystem entropy is differentiable at every state in the
  interior of that subsystem's admissible domain. -/
  subsystem :
    ∀ i state, state ∈ interior (D i) →
      DifferentiableAt ℝ (S_subsystem i) state
  /-- Composite entropy is differentiable whenever every subsystem state
  lies in the interior of its admissible domain. -/
  composite :
    ∀ state : CompositeState r n,
      (∀ i, state i ∈ interior (D i)) →
        DifferentiableAt ℝ S_total state

/-- Assuming `IsEntropyDifferentiable`, the sum of subsystem entropies
`subsystemEntropySum S_subsystem` is differentiable at any composite state
whose subsystem states lie in the interiors of their admissible domains. -/
lemma IsEntropyDifferentiable.subsystemEntropySum
    {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    {S_total : CompositeState r n → ℝ}
    {S_subsystem : Fin n → EquilibriumState r → ℝ}
    (h_diff : IsEntropyDifferentiable (D := D) S_total S_subsystem)
    {state : CompositeState r n}
    (h_interior : ∀ i, state i ∈ interior (D i)) :
    DifferentiableAt ℝ (subsystemEntropySum S_subsystem) state := by
  unfold Thermodynamics.subsystemEntropySum
  apply DifferentiableAt.fun_sum
  intro i _
  exact (h_diff.subsystem i (state i) (h_interior i)).comp state
    (differentiableAt_apply i state)


/-- `IsEntropyIncreasingInEnergy` asserts that for any two states in `D`
with the same volume and component mole numbers, the state with higher
internal energy has higher entropy. It does not assert that the derivative
of entropy with respect to internal energy is strictly positive. -/
def IsEntropyIncreasingInEnergy {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ) : Prop :=
  ∀ state₁ ∈ D, ∀ state₂ ∈ D,
    state₁.V = state₂.V →
    state₁.N = state₂.N →
    state₁.U < state₂.U →
    S state₁ < S state₂

/-- `IsEntropyEnergyDerivativePositive` asserts `∂S/∂U > 0` at every state
in `D`, with volume and component mole numbers held fixed. -/
def IsEntropyEnergyDerivativePositive {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ) : Prop :=
  ∀ state ∈ D,
    0 < fderiv ℝ S state (1, 0, 0)

/-- `IsEntropyContinuous` asserts that entropy `S` is continuous on `D`,
including any boundary points that belong to `D`. -/
def IsEntropyContinuous {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ) : Prop :=
  ContinuousOn S D

/-- Postulate III asserts that composite entropy `S_total` equals the sum of
subsystem entropies whenever every subsystem state belongs to its admissible
domain. For subsystem `i`, scaling the state by a positive factor scales its
entropy by the same factor, provided both the original and scaled states
lie in `D i`.

Each subsystem entropy is continuous on its domain and differentiable in its
interior. Composite entropy is differentiable whenever all subsystem states
lie in the interiors of their domains. On `D i`, `S_subsystem i` strictly
increases with internal energy at fixed volume and component mole numbers.
Its derivative with respect to internal energy must also be strictly positive
in the interior of `D i`. -/
structure Postulate3 {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (S_total : (Fin n → EquilibriumState r) → ℝ)
    (S_subsystem : Fin n → EquilibriumState r → ℝ) : Prop where
  /-- Composite entropy equals the sum of subsystem entropies when every
  subsystem state is admissible. -/
  additive : IsEntropyAdditive (D := D) S_total S_subsystem

  /-- Each subsystem entropy scales by the same positive factor as its state
  when both the original and scaled states are admissible. -/
  homogeneous : ∀ i,
    IsEntropyHomogeneous (D := D i) (S_subsystem i)

  /-- Each subsystem entropy is continuous on its domain `D i`. -/
  continuous : ∀ i,
    IsEntropyContinuous (D := D i) (S_subsystem i)

  /-- Each subsystem entropy is differentiable in its domain's interior. Composite entropy
  is differentiable when every subsystem state lies in the interior of its domain. -/
  differentiable :
    IsEntropyDifferentiable (D := D) S_total S_subsystem

  /-- On `D i`, `S_subsystem i` increases strictly with `U` at fixed `V` and `N`. -/
  increasingInEnergy : ∀ i,
    IsEntropyIncreasingInEnergy (D := D i) (S_subsystem i)

  /-- At fixed `V` and `N`, `∂S/∂U > 0` throughout the interior of `D i`. -/
  positiveEnergyDerivative : ∀ i,
    IsEntropyEnergyDerivativePositive (D := interior (D i)) (S_subsystem i)

/-- Assuming Postulates II and III, a composite equilibrium state `state_f`
maximizes the sum of subsystem entropies among the constrained states. -/
lemma isEntropyMaximum_subsystemEntropySum
    {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D) h2.entropy h2.subsystemEntropy)
    {walls : Finset (Fin n) → Wall r}
    {state_0 state_f : CompositeState r n}
    (h_eq : h2.IsCompositeEquilibrium walls state_0 state_f) :
    IsEntropyMaximum (D := D)
      (subsystemEntropySum h2.subsystemEntropy) walls state_0 state_f := by
  obtain ⟨h_initial, h_final, h_max⟩ :=
    (h2.maximization walls state_0 state_f).mp h_eq
  refine ⟨h_initial, h_final, isMaxOn_iff.mpr ?_⟩
  intro state hstate
  simpa only [h3.additive state hstate.1,
    h3.additive state_f h_final.1] using
    (isMaxOn_iff.mp h_max) state hstate

/-!
## D. Postulate IV: zero entropy at zero temperature
-/

/-- `IsEnergyRepresentation` asserts that for each `state` in `D`, `U`
recovers the internal energy `state.U` from the entropy `S state`, volume
`state.V`, and component mole numbers `state.N`. -/
def IsEnergyRepresentation {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ)
    (U : ℝ → ℝ → (Fin r → ℝ) → ℝ) : Prop :=
  ∀ state ∈ D,
    U (S state) state.V state.N = state.U

/-- `entropyCoordinateDomain` is the set of tuples `(S state, state.V, state.N)`
giving the entropy, volume, and component mole numbers of each state in `D`. -/
def entropyCoordinateDomain {r : ℕ}
    {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ) : Set (ℝ × ℝ × (Fin r → ℝ)) :=
  (fun state : EquilibriumState r =>
    (S state, state.V, state.N)) '' D

/-- Postulate IV asserts that in the energy representation, zero temperature
implies zero entropy. Temperature is the derivative of internal energy `U`
with respect to entropy at fixed volume `V` and component mole numbers `N`.

The hypothesis `_h_rep` identifies `U` as an energy representation of `S`
on `D`. The set `allowed` consists of the possible entropies for states
in `D` with `V` and `N` held fixed. The derivative is taken within this
set at points where `UniqueDiffWithinAt` ensures its uniqueness. -/
def Postulate4 {r : ℕ} {D : Set (EquilibriumState r)}
    (S : EquilibriumState r → ℝ)
    (U : ℝ → ℝ → (Fin r → ℝ) → ℝ)
    (_h_rep : IsEnergyRepresentation (D := D) S U) : Prop :=
  ∀ (V : ℝ) (N : Fin r → ℝ),
    /- Let `allowed` be the set of possible entropies for states in `D` at fixed `V` and `N`. -/
    let allowed : Set ℝ :=
      {s | (s, V, N) ∈ entropyCoordinateDomain (D := D) S}
    ∀ s ∈ allowed,
      /- Assume that the derivative at `s` within `allowed` is unique if it exists. -/
      UniqueDiffWithinAt ℝ allowed s →
      /- If the temperature is zero when the system's entropy is `s`, then `s`
      must be zero. Here temperature is computed by varying entropy within `allowed`. -/
      HasDerivWithinAt (fun s' => U s' V N) 0 allowed s →
      s = 0

end Thermodynamics
