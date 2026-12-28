/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.Basic
public import PhyslibAlpha.Relativity.Modified.Ostrogradsky.Basic

/-!

# Ostrogradsky oscillator on phase space

The canonical Ostrogradsky oscillator as a Hamiltonian system on two configuration coordinates.

## i. Overview

A higher-derivative oscillator has four phase-space variables `(q, q̇, p₁, p₂)`. Grouping the
position and velocity `(q, q̇)` as the configuration coordinates and `(p₁, p₂)` as the conjugate
momenta gives a `ClassicalMechanics.HamiltonianSystem` on the cotangent phase space of
`EuclideanSpace ℝ (Fin 2)`. On this phase space the canonical Ostrogradsky Hamiltonian is
`H = p₁ q̇ + p₂² / 2 + m² q² / 2`, which is unbounded below whenever `q̇ ≠ 0`.

This module evaluates `HigherDerivativeOscillator.hamiltonian` on the canonical phase-space
coordinates through `ClassicalMechanics.PhaseSpace.ofInnerProductSpace` and packages the
oscillator as a `ClassicalMechanics.HamiltonianSystem`.

## ii. Key results

- `HigherDerivativeOscillator.canonicalHamiltonian` : the canonical Ostrogradsky Hamiltonian on
  momentum and position coordinates in `EuclideanSpace ℝ (Fin 2)`.
- `HigherDerivativeOscillator.canonicalHamiltonian_eq` : explicit form
  `p₁ q̇ + p₂² / 2 + m² q² / 2`.
- `HigherDerivativeOscillator.toHamiltonianSystem` : the oscillator as a
  `ClassicalMechanics.HamiltonianSystem`, with evaluation lemmas on
  `ClassicalMechanics.PhaseSpace.ofInnerProductSpace`.

## iii. Table of contents

- A. Canonical phase-space Hamiltonian and Hamiltonian system

## iv. References

* Mikhail Ostrogradsky, *Mémoires sur les équations différentielles, relatives au problème des
  isopérimètres*, *Mémoires de l'Académie Impériale des Sciences de Saint-Pétersbourg* 6, pp.
  385-517 (1850). [ref: Ostrogradsky1850]
* Richard P. Woodard, *The Theorem of Ostrogradsky*, *Scholarpedia* (2015), Sec. 2
  (https://arxiv.org/pdf/1506.02210#page=3). [ref: Woodard2015]
* V. I. Arnold, Mathematical Methods of Classical Mechanics. [ref: arnold_mechanics]
-/

@[expose] public section

open ClassicalMechanics
open scoped Manifold ContDiff

namespace GeneralRelativity.Modified

namespace Ostrogradsky

/-!

## A. Canonical phase-space Hamiltonian and Hamiltonian system

The four phase-space variables of the higher-derivative oscillator form two configuration
coordinates `(q, q̇)` and two conjugate momenta `(p₁, p₂)`. The canonical Hamiltonian is evaluated
through the existing phase-space and `HamiltonianSystem` APIs.

-/

/-- The canonical Ostrogradsky Hamiltonian on momentum `(p₁, p₂)` and position `(q, q̇)` in
`EuclideanSpace ℝ (Fin 2)`, obtained by setting the acceleration to the canonical momentum `p₂`. -/
noncomputable def HigherDerivativeOscillator.canonicalHamiltonian
    (H : HigherDerivativeOscillator) (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  H.hamiltonian (q 1) (p 1) (p 0) (p 1) (q 0)

/-- The canonical Ostrogradsky Hamiltonian in momentum-position coordinates is
`H = p₁ q̇ + p₂² / 2 + m² q² / 2`. -/
lemma HigherDerivativeOscillator.canonicalHamiltonian_eq (H : HigherDerivativeOscillator)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    H.canonicalHamiltonian p q =
      p 0 * q 1 + p 1 ^ 2 / 2 + H.m ^ 2 * q 0 ^ 2 / 2 := by
  simp only [HigherDerivativeOscillator.canonicalHamiltonian,
    HigherDerivativeOscillator.hamiltonian]
  ring

/-- The canonical Ostrogradsky Hamiltonian is smooth in momentum and position. -/
lemma HigherDerivativeOscillator.contDiff_canonicalHamiltonian (H : HigherDerivativeOscillator) :
    ContDiff ℝ ∞ (Function.uncurry H.canonicalHamiltonian) := by
  have hp0 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.1 0) :=
    (ContinuousLinearMap.contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).comp contDiff_fst
  have hp1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.1 1) :=
    (ContinuousLinearMap.contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).comp contDiff_fst
  have hq0 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.2 0) :=
    (ContinuousLinearMap.contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).comp contDiff_snd
  have hq1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.2 1) :=
    (ContinuousLinearMap.contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).comp contDiff_snd
  have hfun : Function.uncurry H.canonicalHamiltonian =
      fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        x.1 0 * x.2 1 + x.1 1 ^ 2 / 2 + H.m ^ 2 * x.2 0 ^ 2 / 2 := by
    funext x
    rw [Function.uncurry_apply_pair, HigherDerivativeOscillator.canonicalHamiltonian_eq]
  rw [hfun]
  exact ((hp0.mul hq1).add ((hp1.pow 2).div_const 2)).add
    ((contDiff_const.mul (hq0.pow 2)).div_const 2)

/-- The higher-derivative oscillator as a Hamiltonian system on the whole phase space of the
configuration space `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def HigherDerivativeOscillator.toHamiltonianSystem
    (H : HigherDerivativeOscillator) :
    HamiltonianSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⟨EuclideanSpace ℝ (Fin 2)⟩ :=
  HamiltonianSystem.ofInnerProductSpace Set.univ isOpen_univ
    (fun x => H.canonicalHamiltonian x.2.1 x.2.2)
    (by
      have hfull : ContMDiff
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry H.canonicalHamiltonian) :=
        H.contDiff_canonicalHamiltonian.contMDiff
      have hfullOn : ContMDiffOn
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry H.canonicalHamiltonian) Set.univ :=
        hfull.contMDiffOn
      have h : ContMDiffOn
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞
          (fun x : Time × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
            H.canonicalHamiltonian x.2.1 x.2.2)
          (Set.univ ×ˢ Set.univ) :=
        hfullOn.comp contMDiff_snd.contMDiffOn (fun _ _ => trivial)
      simpa using h)

/-- Every coordinate state belongs to the domain of the Ostrogradsky Hamiltonian system. -/
@[simp]
lemma HigherDerivativeOscillator.mem_domain_toHamiltonianSystem
    (H : HigherDerivativeOscillator) (p q : EuclideanSpace ℝ (Fin 2)) :
    PhaseSpace.ofInnerProductSpace p q ∈ H.toHamiltonianSystem.domain :=
  (HamiltonianSystem.mem_domain_ofInnerProductSpace _ _ _ _ p q).mpr (Set.mem_univ _)

/-- The bundled Ostrogradsky oscillator has the higher-derivative oscillator Hamiltonian on
phase-space coordinates `(p₁, p₂)` and `(q, q̇)`. -/
@[simp]
lemma HigherDerivativeOscillator.toHamiltonianSystem_hamiltonian
    (H : HigherDerivativeOscillator) (t : Time) (p q : EuclideanSpace ℝ (Fin 2)) :
    H.toHamiltonianSystem.hamiltonian (t, PhaseSpace.ofInnerProductSpace p q) =
      H.canonicalHamiltonian p q :=
  HamiltonianSystem.hamiltonian_ofInnerProductSpace _ _ _ _ t p q

end Ostrogradsky

end GeneralRelativity.Modified
