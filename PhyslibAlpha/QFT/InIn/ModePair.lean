/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Kernel
public import PhyslibAlpha.QFT.Wightman

/-!
# Contour kernels from vacuum modes

Build raw contour contractions from mode rows and track changes of basis.

## i. Overview

The two raw operator orders may use different sets of amplitudes, as for
particle and antiparticle modes. For Hermitian fields the reversed contraction
uses the same rows in reverse order. The contour table supplies the statistics
sign after contraction.

Each `modeSum` conjugates its second row, including any complex parameters in it.
For an auxiliary kernel continued in a complex order ν, the two Hankel factors
may instead require the same ν at both endpoints. In that case supply the two
ordered values directly as `Pair.mk greater lesser`. Any relation between them
under conjugation needs its own proof.

## ii. Key results

- `Pair.ofModes_lesser_eq_conj` gives the reversed Wightman function.
- `Kernel.ofModes_rotate` allows a separate oscillator basis on each line.

## iii. Table of contents

- A. Raw contractions
- B. Kernels with momentum routing

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2.SS3), Eqs. (21)–(25). [ref: wang2026]
-/

open QFT.Wightman QFT.Wick
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-!
## A. Raw contractions
-/

namespace Pair

/-- Contract independent rows for the greater and lesser operator orders. -/
def ofModeRows (u v : ι → ℂ) (w z : κ → ℂ) : Pair := ⟨modeSum u v, modeSum w z⟩

@[simp] lemma ofModeRows_greater (u v : ι → ℂ) (w z : κ → ℂ) :
    (ofModeRows u v w z).greater = modeSum u v := rfl

@[simp] lemma ofModeRows_lesser (u v : ι → ℂ) (w z : κ → ℂ) :
    (ofModeRows u v w z).lesser = modeSum w z := rfl

@[simp] lemma reverse_ofModeRows (u v : ι → ℂ) (w z : κ → ℂ) :
    (ofModeRows u v w z).reverse = ofModeRows w z u v := rfl

/-- Hermitian fields with a common vacuum basis at the two endpoints. -/
def ofModes (u v : ι → ℂ) : Pair := ofModeRows u v v u

@[simp] lemma ofModes_greater (u v : ι → ℂ) : (ofModes u v).greater = modeSum u v := rfl

@[simp] lemma ofModes_lesser (u v : ι → ℂ) : (ofModes u v).lesser = modeSum v u := rfl

@[simp] lemma reverse_ofModes (u v : ι → ℂ) : (ofModes u v).reverse = ofModes v u := rfl

lemma ofModes_lesser_eq_conj (u v : ι → ℂ) :
    (ofModes u v).lesser = conj (ofModes u v).greater := modeSum_swap u v

/-- The two oscillator spaces can be rotated independently. -/
lemma ofModeRows_rotate [DecidableEq ι] [DecidableEq κ] (M : ι → ι → ℂ) (N : κ → κ → ℂ)
    (hM : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then 1 else 0)
    (hN : ∀ i k, ∑ j, N i j * conj (N k j) = if i = k then 1 else 0)
    (u v : ι → ℂ) (w z : κ → ℂ) :
    ofModeRows (rotate M u) (rotate M v) (rotate N w) (rotate N z) = ofModeRows u v w z := by
  rw [ofModeRows, modeSum_rotate M hM, modeSum_rotate N hN, ofModeRows]

lemma ofModes_rotate [DecidableEq ι] (M : ι → ι → ℂ)
    (hM : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then 1 else 0)
    (u v : ι → ℂ) : ofModes (rotate M u) (rotate M v) = ofModes u v :=
  ofModeRows_rotate M M hM hM u v v u

end Pair

/-!
## B. Kernels with momentum routing
-/

namespace Kernel

variable {α : Type} {n : ℕ} (time : ℝ → ℝ)
    (obs : ℕ → α → ι → ℂ) (leg : ℕ → α → ℝ → ι → ℂ)
    (line : Graph α n → ℕ → Fin n → α → ℝ → κ → ℂ)

/-- Assemble Hermitian contractions from observation rows, external vertex rows
and bulk rows. The boundary pair starts with the vertex. A bulk row can depend
on the entire graph and the line position, even for parallel propagators. -/
def ofModes : Kernel α n where
  time := time
  boundary i f g t := .ofModes (leg i g t) (obs i f)
  bulk G j v u f g t s := .ofModes (line G j v f t) (line G j u g s)

@[simp] lemma ofModes_time : (ofModes time obs leg line).time = time := rfl

@[simp] lemma ofModes_boundary (i : ℕ) (f g : α) (t : ℝ) :
    (ofModes time obs leg line).boundary i f g t = .ofModes (leg i g t) (obs i f) := rfl

@[simp] lemma ofModes_bulk (G : Graph α n) (j : ℕ) (v u : Fin n) (f g : α) (t s : ℝ) :
    (ofModes time obs leg line).bulk G j v u f g t s =
      .ofModes (line G j v f t) (line G j u g s) := rfl

/-- Each routed momentum can have its own basis transformation, shared by
the two endpoints of that line. -/
lemma ofModes_rotate [DecidableEq ι] [DecidableEq κ]
    (M : ℕ → ι → ι → ℂ) (N : Graph α n → ℕ → κ → κ → ℂ)
    (hM : ∀ p i k, ∑ j, M p i j * conj (M p k j) = if i = k then 1 else 0)
    (hN : ∀ G p i k, ∑ j, N G p i j * conj (N G p k j) = if i = k then 1 else 0) :
    ofModes time (fun p f => rotate (M p) (obs p f))
      (fun p f t => rotate (M p) (leg p f t))
      (fun G p v f t => rotate (N G p) (line G p v f t)) = ofModes time obs leg line := by
  apply Kernel.ext
  · rfl
  · funext p f g t
    exact Pair.ofModes_rotate _ (hM p) _ _
  · funext G p v u f g t s
    exact Pair.ofModes_rotate _ (hN G p) _ _

end Kernel

end QFT.InIn
