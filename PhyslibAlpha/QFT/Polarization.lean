/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wightman

/-!
# Polarization sums for Wightman functions

Reconstruct component two-point functions from helicity amplitudes at fixed momentum.

## i. Overview

At fixed momentum, each independent oscillator has a complex polarization
and a time-dependent scalar amplitude. Component labels can be spatial
indices or tuples of indices. Conjugation acts on the entire second row.

## ii. Key results

- `row` combines a polarization component with its mode amplitude.
- `reconstruct` sums the two-point functions of the independent helicities.
- `modeSum_row` reconstructs a component contraction with independent helicity weights.
- `reconstruct_const` factors out a common weight from the polarization sum.
- `contract_reconstruct` reduces a two-line component sum to helicity overlaps.

## iii. Table of contents

- A. Polarized mode rows
- B. Component reconstruction
- C. Two-line contractions

## iv. References

- Mathlib, `Finset.sum_mul` and `map_mul`.
-/

open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.Polarization

variable {H C T : Type*} (ε : H → C → ℂ)

/-!
## A. Polarized mode rows
-/

/-- Amplitudes of a field component in the independent oscillator basis. -/
def row (u : H → T → ℂ) (t : T) (i : C) (h : H) : ℂ := ε h i * u h t

/-!
## B. Component reconstruction
-/

variable [Fintype H]

/-- Combine helicity-resolved two-point functions into a component kernel. -/
def reconstruct (w : H → ℂ) (i j : C) : ℂ :=
  ∑ h, ε h i * conj (ε h j) * w h

/-- Each oscillator contributes its own unequal-time Wightman function. -/
lemma modeSum_row (u : H → T → ℂ) (t t' : T) (i j : C) :
    Wightman.modeSum (row ε u t i) (row ε u t' j) =
      reconstruct ε (fun h => u h t * conj (u h t')) i j := by
  apply Finset.sum_congr rfl
  intro h _
  simp only [row, map_mul]
  ring

/-- When all helicities have the same weight, it factors out of the polarization sum. -/
lemma reconstruct_const (w : ℂ) (i j : C) :
    reconstruct ε (fun _ => w) i j = (∑ h, ε h i * conj (ε h j)) * w :=
  (Finset.sum_mul _ _ _).symm

/-!
## C. Two-line contractions
-/

/-- The same bilinear component pairing at both vertices gives the squared
modulus of a bilinear polarization overlap. The two internal lines can have
different momenta, helicity sets and complex unequal-time weights. -/
lemma contract_reconstruct {K : Type*} [Fintype K] [Fintype C]
    (η : K → C → ℂ) (w : H → ℂ) (v : K → ℂ) :
    (∑ i, ∑ j, reconstruct ε w i j * reconstruct η v i j) =
      ∑ h, ∑ k, (↑(Complex.normSq (∑ i, ε h i * η k i)) : ℂ) * w h * v k := by
  simp only [reconstruct, ← Complex.mul_conj, map_sum, map_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ h, ∑ j, ∑ k,
          ε h i * conj (ε h j) * w h * (η k i * conj (η k j) * v k) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm (s := Finset.univ (α := K))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring

end QFT.Polarization
