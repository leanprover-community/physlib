/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Covariant Riemann curvature tensor

Covariant Riemann curvature tensor as a `(0, 4)` real Lorentz tensor with its algebraic symmetries
in index notation and flat-space specialization.

## i. Overview

The Riemann curvature tensor measures spacetime curvature and geodesic (tidal) deviation; in flat
spacetime (`RiemannTensor.flat`), the curvature tensor vanishes identically. Represented as an
all-covariant `(0, 4)` real Lorentz tensor `R_{ρσμν} : ℝT[d, .down, .down, .down, .down]`, it
satisfies three defining algebraic symmetries stated in tensor index notation: antisymmetry in the
last pair `{R | ρ σ μ ν = -(R | ρ σ ν μ)}ᵀ`, pair-exchange symmetry
`{R | ρ σ μ ν = R | μ ν ρ σ}ᵀ`, and the first (algebraic) Bianchi identity
`{R | ρ σ μ ν + R | ρ μ ν σ + R | ρ ν σ μ}ᵀ = 0`. Antisymmetry in the first pair
(`RiemannTensor.skew_first`) follows from pair symmetry and last-pair antisymmetry, while
`RiemannTensor.pair_symm_of_skew` and `RiemannTensor.ofSkew` derive pair symmetry whenever both
index-pair antisymmetries and the first Bianchi identity hold.

## ii. Key results

- `RiemannTensor` : all-covariant `(0, 4)` Riemann tensor in `ℝT[d, .down, .down, .down, .down]`
  carrying antisymmetry in the last pair, pair symmetry, and the first Bianchi identity in index
  notation.
- `RiemannTensor.comp` : standard-basis components `R_{ρσμν}` indexed by `Fin 1 ⊕ Fin d`.
- `RiemannTensor.pair_symm_of_skew_comp`, `RiemannTensor.pair_symm_of_skew` : pair-exchange
  symmetry derived from first-pair antisymmetry, last-pair antisymmetry, and the first Bianchi
  identity.
- `RiemannTensor.ofSkew` : constructor deriving pair symmetry from antisymmetry in both pairs and
  the first Bianchi identity.
- `RiemannTensor.flat`, `RiemannTensor.flat_tensor`, `RiemannTensor.flat_comp` : the flat
  curvature tensor.
- `RiemannTensor.skew_first`, `RiemannTensor.swap_mixed` : first-pair antisymmetry and mixed-swap
  identities in tensor index notation.
- `RiemannTensor.zero_of_repeated_first`, `RiemannTensor.zero_of_repeated_last` : vanishing of
  components with repeated indices in either pair.

## iii. Table of contents

- A. The covariant Riemann curvature tensor
  - A.1. Constructors and the flat curvature tensor
  - A.2. Algebraic symmetries and vanishing components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 11, Sec. 11.4 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. The covariant Riemann curvature tensor

The algebraic symmetries of the covariant Riemann tensor `R_{ρσμν}` are interdependent: last-pair
antisymmetry, pair-exchange symmetry, and the first Bianchi identity force antisymmetry in the
first pair, while antisymmetry in both index pairs together with the first Bianchi identity
implies pair-exchange symmetry (`RiemannTensor.ofSkew`).

-/

/-- All-covariant `(0, 4)` Riemann curvature tensor in `(1 + d)` spacetime dimensions as a real
Lorentz tensor `ℝT[d, .down, .down, .down, .down]`, carrying last-pair antisymmetry, pair-exchange
symmetry, and the first (algebraic) Bianchi identity in tensor index notation. -/
structure RiemannTensor (d : ℕ := 3) where
  /-- Underlying covariant `(0, 4)` real Lorentz tensor `R_{ρσμν}`. -/
  tensor : ℝT[d, .down, .down, .down, .down]
  /-- Antisymmetry in the last pair of indices: `R_{ρσμν} = -R_{ρσνμ}`. -/
  skew_last : {tensor | ρ σ μ ν = -(tensor | ρ σ ν μ)}ᵀ
  /-- Symmetry under exchange of the first and second index pairs: `R_{ρσμν} = R_{μνρσ}`. -/
  pair_symm : {tensor | ρ σ μ ν = tensor | μ ν ρ σ}ᵀ
  /-- First (algebraic) Bianchi identity: `R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`. -/
  first_bianchi : {tensor | ρ σ μ ν + tensor | ρ μ ν σ + tensor | ρ ν σ μ}ᵀ = 0

namespace RiemannTensor

/-- Covariant component `R_{ρσμν}` of a `RiemannTensor` in the standard basis of
`realLorentzTensor d`. -/
noncomputable def comp {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr R.tensor ![ρ, σ, μ, ν]

/-- Standard-basis evaluation of a `RiemannTensor` matches `comp`. -/
lemma basis_repr_apply {d : ℕ} (R : RiemannTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down, .down, .down]) :
    (Tensor.basis _).repr R.tensor b = R.comp (b 0) (b 1) (b 2) (b 3) := by
  have hb : b = ![b 0, b 1, b 2, b 3] := by
    ext i
    fin_cases i <;> rfl
  simpa [comp] using congrArg ((Tensor.basis _).repr R.tensor) hb

private lemma inv_perm_eq {n : ℕ} {c₁ c₂ : Fin n → Color} (f g : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b)
    (hfg : ∀ i : Fin n, f (g i) = i) {hf : IsReindexing c₁ c₂ f} (i : Fin n) :
    IsReindexing.inv f hf i = g i :=
  hinj _ _ (by rw [IsReindexing.inv_apply_apply f hf, hfg])

/-- Component form of last-pair antisymmetry: `R_{ρσμν} = -R_{ρσνμ}`. -/
lemma comp_skew_last {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν = -R.comp ρ σ ν μ := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) R.skew_last
  simp only [permT_basis_repr_symm_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply,
    inv_perm_eq ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)] at h
  have hp : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 1, 3, 2] i)) = ![ρ, σ, ν, μ] := by
    ext i; fin_cases i <;> rfl
  simpa [comp, hp] using h

/-- Component form of pair-exchange symmetry: `R_{ρσμν} = R_{μνρσ}`. -/
lemma comp_pair_symm {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν = R.comp μ ν ρ σ := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) R.pair_symm
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    inv_perm_eq ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)] at h
  have hp : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![2, 3, 0, 1] i)) = ![μ, ν, ρ, σ] := by
    ext i; fin_cases i <;> rfl
  simpa [comp, hp] using h

/-- Component form of the first (algebraic) Bianchi identity:
`R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`. -/
lemma comp_first_bianchi {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν + R.comp ρ μ ν σ + R.comp ρ ν σ μ = 0 := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) R.first_bianchi
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    inv_perm_eq ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)] at h
  have h1 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] i)) = ![ρ, μ, ν, σ] := by
    ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] (![0, 2, 3, 1] i))) = ![ρ, ν, σ, μ] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2] at h
  change R.comp ρ σ μ ν + (R.comp ρ μ ν σ + R.comp ρ ν σ μ) = 0 at h
  linarith [h]

/-!

### A.1. Constructors and the flat curvature tensor

A covariant Riemann tensor may be built from antisymmetry in both index pairs together with the
first Bianchi identity, or specialized directly to the vanishing flat-spacetime tensor.

-/

/-- Derive pair-exchange symmetry `R_{ijkl} = R_{klij}` for a component function from antisymmetry
in the first pair, antisymmetry in the last pair, and the first Bianchi identity. -/
lemma pair_symm_of_skew_comp {ι : Type*} (comp : ι → ι → ι → ι → ℝ)
    (skew_first : ∀ i j k l, comp i j k l = -comp j i k l)
    (skew_last : ∀ i j k l, comp i j k l = -comp i j l k)
    (first_bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0)
    (i j k l : ι) : comp i j k l = comp k l i j := by
  have h : (comp i j k l + comp i k l j + comp i l j k)
      - (comp j i k l + comp j k l i + comp j l i k)
      - (comp k l i j + comp k i j l + comp k j l i)
      + (comp l k i j + comp l i j k + comp l j k i) = 0 := by
    rw [first_bianchi i j k l, first_bianchi j i k l,
      first_bianchi k l i j, first_bianchi l k i j]
    ring
  rw [skew_first j i k l, skew_first l k i j,
    skew_last k i j l, skew_first k i l j,
    skew_first l i j k, skew_first k j l i,
    skew_last l j k i, skew_first l j i k] at h
  linarith

/-- Derive pair-exchange symmetry `{T | ρ σ μ ν = T | μ ν ρ σ}ᵀ` for a `(0, 4)` real Lorentz
tensor from antisymmetry in both index pairs and the first Bianchi identity. -/
lemma pair_symm_of_skew {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (skew_first : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ)
    (skew_last : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ)
    (first_bianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) :
    {T | ρ σ μ ν = T | μ ν ρ σ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  have hsf : ∀ i j k l, (Tensor.basis _).repr T ![i, j, k, l] =
      -(Tensor.basis _).repr T ![j, i, k, l] := fun i j k l => by
    have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
      (Tensor.basis _).repr t ![i, j, k, l]) skew_first
    simp only [permT_basis_repr_symm_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      basisIdxCongr_const, Equiv.refl_apply,
      inv_perm_eq ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)] at h
    have hp : (fun m : Fin 4 => ![i, j, k, l] (![1, 0, 2, 3] m)) = ![j, i, k, l] := by
      ext m; fin_cases m <;> rfl
    simpa [hp] using h
  have hsl : ∀ i j k l, (Tensor.basis _).repr T ![i, j, k, l] =
      -(Tensor.basis _).repr T ![i, j, l, k] := fun i j k l => by
    have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
      (Tensor.basis _).repr t ![i, j, k, l]) skew_last
    simp only [permT_basis_repr_symm_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      basisIdxCongr_const, Equiv.refl_apply,
      inv_perm_eq ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)] at h
    have hp : (fun m : Fin 4 => ![i, j, k, l] (![0, 1, 3, 2] m)) = ![i, j, l, k] := by
      ext m; fin_cases m <;> rfl
    simpa [hp] using h
  have hfb : ∀ i j k l,
      (Tensor.basis _).repr T ![i, j, k, l] + (Tensor.basis _).repr T ![i, k, l, j] +
        (Tensor.basis _).repr T ![i, l, j, k] = 0 := fun i j k l => by
    have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
      (Tensor.basis _).repr t ![i, j, k, l]) first_bianchi
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
      inv_perm_eq ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)] at h
    have hp1 : (fun m : Fin 4 => ![i, j, k, l] (![0, 2, 3, 1] m)) = ![i, k, l, j] := by
      ext m; fin_cases m <;> rfl
    have hp2 : (fun m : Fin 4 => ![i, j, k, l] (![0, 2, 3, 1] (![0, 2, 3, 1] m))) =
        ![i, l, j, k] := by
      ext m; fin_cases m <;> rfl
    rw [hp1, hp2] at h
    linarith [h]
  have hb : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  conv_rhs =>
    arg 2
    ext i
    rw [inv_perm_eq ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)]
  have hperm : (fun i : Fin 4 => b (![2, 3, 0, 1] i)) = ![b 2, b 3, b 0, b 1] := by
    ext i; fin_cases i <;> rfl
  rw [hperm, hb]
  exact pair_symm_of_skew_comp (fun i j k l => (Tensor.basis _).repr T ![i, j, k, l])
    hsf hsl hfb (b 0) (b 1) (b 2) (b 3)

/-- Construct a covariant `RiemannTensor` from antisymmetry in both index pairs and the first
Bianchi identity, deriving pair symmetry `{T | ρ σ μ ν = T | μ ν ρ σ}ᵀ` by cyclic summation. -/
def ofSkew {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (skew_first : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ)
    (skew_last : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ)
    (first_bianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) :
    RiemannTensor d where
  tensor := T
  skew_last := skew_last
  pair_symm := pair_symm_of_skew T skew_first skew_last first_bianchi
  first_bianchi := first_bianchi

/-- The flat curvature tensor with vanishing underlying `(0, 4)` tensor. -/
def flat (d : ℕ := 3) : RiemannTensor d where
  tensor := 0
  skew_last := by simp
  pair_symm := by simp
  first_bianchi := by simp

/-- The underlying tensor of the flat curvature tensor is zero. -/
@[simp]
lemma flat_tensor {d : ℕ} : (flat d).tensor = 0 := rfl

/-- Every component of the flat curvature tensor vanishes. -/
@[simp]
lemma flat_comp {d : ℕ} (ρ σ μ ν : Fin 1 ⊕ Fin d) : (flat d).comp ρ σ μ ν = 0 := by
  simp [comp, flat]

/-!

### A.2. Algebraic symmetries and vanishing components

The algebraic identities carried by a covariant Riemann tensor — antisymmetry in the last pair,
symmetry under exchange of the two pairs, and the first Bianchi identity — force antisymmetry in the
first pair and force every component with a repeated index to vanish.

-/

variable {d : ℕ} (R : RiemannTensor d)

/-- Two covariant Riemann tensors are equal when their underlying tensors agree. -/
@[ext]
lemma ext {R S : RiemannTensor d} (h : R.tensor = S.tensor) : R = S := by
  cases R
  cases S
  subst h
  rfl

/-- Two covariant Riemann tensors are equal when all of their covariant components agree. -/
lemma ext_comp {R S : RiemannTensor d}
    (h : ∀ ρ σ μ ν, R.comp ρ σ μ ν = S.comp ρ σ μ ν) : R = S := by
  apply ext
  apply (Tensor.basis _).repr.injective
  ext b
  rw [R.basis_repr_apply, S.basis_repr_apply]
  exact h (b 0) (b 1) (b 2) (b 3)

/-- Component form of antisymmetry in the first index pair (`R_{ρσμν} = -R_{σρμν}`), following
from pair symmetry and antisymmetry in the last pair. -/
lemma comp_skew_first (ρ σ μ ν : Fin 1 ⊕ Fin d) : R.comp ρ σ μ ν = -R.comp σ ρ μ ν := by
  have h1 : R.comp σ ρ μ ν = R.comp μ ν σ ρ := R.comp_pair_symm σ ρ μ ν
  have h2 : R.comp μ ν σ ρ = -R.comp μ ν ρ σ := R.comp_skew_last μ ν σ ρ
  have h3 : R.comp μ ν ρ σ = R.comp ρ σ μ ν := R.comp_pair_symm μ ν ρ σ
  rw [h1, h2, h3]
  ring

/-- Antisymmetry in the first index pair in tensor index notation:
`{R.tensor | ρ σ μ ν = -(R.tensor | σ ρ μ ν)}ᵀ`. -/
lemma skew_first : {R.tensor | ρ σ μ ν = -(R.tensor | σ ρ μ ν)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply]
  rw [R.basis_repr_apply, R.basis_repr_apply]
  exact R.comp_skew_first (b 0) (b 1) (b 2) (b 3)

/-- A component with repeated indices in the first pair vanishes (`R_{ρρμν} = 0`). -/
lemma zero_of_repeated_first (ρ μ ν : Fin 1 ⊕ Fin d) : R.comp ρ ρ μ ν = 0 := by
  have h := R.comp_skew_first ρ ρ μ ν
  linarith

/-- A component with repeated indices in the last pair vanishes (`R_{ρσμμ} = 0`). -/
lemma zero_of_repeated_last (ρ σ μ : Fin 1 ⊕ Fin d) : R.comp ρ σ μ μ = 0 := by
  have h := R.comp_skew_last ρ σ μ μ
  linarith

/-- Simultaneously swapping the two indices within the first pair and within the last pair
preserves every component (`R_{ρσμν} = R_{σρνμ}`). -/
lemma comp_swap_mixed (ρ σ μ ν : Fin 1 ⊕ Fin d) : R.comp ρ σ μ ν = R.comp σ ρ ν μ := by
  rw [R.comp_skew_first ρ σ μ ν, R.comp_skew_last σ ρ μ ν]
  ring

/-- Simultaneously swapping the two indices within each pair preserves the covariant Riemann tensor:
`{R.tensor | ρ σ μ ν = R.tensor | σ ρ ν μ}ᵀ`. -/
lemma swap_mixed : {R.tensor | ρ σ μ ν = R.tensor | σ ρ ν μ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  rw [R.basis_repr_apply, R.basis_repr_apply]
  exact R.comp_swap_mixed (b 0) (b 1) (b 2) (b 3)

end RiemannTensor

end GeneralRelativity
