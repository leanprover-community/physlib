/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Physlib.SpaceAndTime.WaveVectorSpace.Fourier.SchwartzMap
/-!

# Fourier transforms between `L²(Space d, E)` and `L²(WaveVectorSpace d, E)`

## i. Overview

## ii. Key results

## iii. Table of contents

## iv. References

-/

@[expose] public section

variable {d : ℕ}

namespace WaveVectorSpace

noncomputable section L2

open MeasureTheory SchwartzMap
open scoped Real

variable (a : ℝ) (b : ℝˣ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-!
## A. As a continuous linear equivalence
-/

def fourierL2Equiv : (Space d →₂[volume] E) ≃L[ℂ] WaveVectorSpace d →₂[volume] E :=
  (fourierSchwartzEquiv (d := d) a b ℂ (E := E)).extend
    (toLpCLM ℂ (E := Space d) E 2 volume).toLinearMap
    (toLpCLM ℂ (E := WaveVectorSpace d) E 2 volume).toLinearMap
    (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    ⟨(2 * π) ^ (a * d / 2), by simp [fourierSchwartzEquiv_apply]⟩
    (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    ⟨(2 * π) ^ (-a * d / 2), by simp [fourierSchwartzEquiv_symm_apply]⟩

@[simp]
lemma fourierL2Equiv_toL2_eq (f : 𝓢(Space d, E)) :
    fourierL2Equiv a b (f.toLp 2) = (fourierSchwartz a b ℂ f).toLp 2 :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ _

@[simp]
lemma fourierL2Equiv_symm_toL2_eq (g : 𝓢(WaveVectorSpace d, E)) :
    (fourierL2Equiv a b).symm (g.toLp 2) = (fourierSchwartzInv a b ℂ g).toLp 2 :=
  LinearEquiv.extend_symm_eq _ _ _ _ _ _ _ _

/-!
## B. As a linear isometry equivalence
-/

def fourierL2ₗᵢ : (Space d →₂[volume] E) ≃ₗᵢ[ℂ] WaveVectorSpace d →₂[volume] E :=
  (fourierSchwartzEquiv (d := d) 0 b ℂ (E := E)).extendOfIsometry
    (toLpCLM ℂ (E := Space d) E 2 volume).toLinearMap
    (toLpCLM ℂ (E := WaveVectorSpace d) E 2 volume).toLinearMap
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (by simp [fourierSchwartzEquiv_apply])

@[simp]
lemma fourierL2ₗᵢ_toL2_eq (f : 𝓢(Space d, E)) :
    fourierL2ₗᵢ b (f.toLp 2) = (fourierSchwartzEquiv 0 b ℂ f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

@[simp]
lemma fourierL2ₗᵢ_symm_toL2_eq (g : 𝓢(WaveVectorSpace d, E)):
    (fourierL2ₗᵢ b).symm (g.toLp 2) = (fourierSchwartzEquiv 0 b ℂ |>.symm g).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ _

@[simp]
lemma toContinuousLinearEquiv_fourierL2ₗᵢ :
    (fourierL2ₗᵢ (d := d) b (E := E)).toContinuousLinearEquiv = fourierL2Equiv 0 b :=
  rfl

end L2

end WaveVectorSpace
