/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Batteries.Linter.Simp
public import Physlib.Relativity.Tensors.RealTensor.Basic

/-!

# Covariant Riemann curvature tensor

Covariant `(0, 4)` Riemann curvature tensor with its algebraic symmetries and flat-spacetime
specialization.

## i. Overview

The Riemann curvature tensor measures spacetime curvature and geodesic (tidal) deviation; in flat
spacetime (`RiemannTensor.flat`), all curvature vanishes identically. Represented as an
all-covariant `(0, 4)` real Lorentz tensor `R_{ρσμν}`, it satisfies three defining algebraic
symmetries: antisymmetry in the last pair (`R_{ρσμν} = -R_{ρσνμ}`), pair-exchange symmetry
(`R_{ρσμν} = R_{μνρσ}`), and the first (algebraic) Bianchi identity
(`R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`). Antisymmetry in the first pair (`RiemannTensor.skew_first`)
follows from pair symmetry and last-pair antisymmetry, while `RiemannTensor.pair_symm_of_skew` and
`RiemannTensor.ofSkew` derive pair symmetry whenever both index-pair antisymmetries and the first
Bianchi identity hold.

## ii. Key results

- `RiemannTensor` : all-covariant `(0, 4)` Riemann curvature tensor carrying last-pair
  antisymmetry, pair symmetry, and the first Bianchi identity.
- `RiemannTensor.component` : standard-basis components `R_{ρσμν}` indexed by `Fin 1 ⊕ Fin d`.
- `RiemannTensor.ext`, `RiemannTensor.ext_component` : equality of covariant Riemann tensors from
  their underlying tensors or components.
- `RiemannTensor.pair_symm_of_skew` : pair-exchange symmetry derived from antisymmetry in both
  index pairs and the first Bianchi identity.
- `RiemannTensor.ofSkew` : constructs a covariant Riemann tensor from both index-pair
  antisymmetries and the first Bianchi identity.
- `RiemannTensor.flat`, `RiemannTensor.flat_tensor`, `RiemannTensor.flat_component` : the zero
  curvature tensor of flat spacetime.
- `RiemannTensor.skew_first`, `RiemannTensor.swap_both_pairs` : first-pair antisymmetry and
  simultaneous pair-internal swap symmetry.
- `RiemannTensor.component_eq_zero_of_repeated_first`,
  `RiemannTensor.component_eq_zero_of_repeated_last` : vanishing of components with repeated
  indices in either pair.

## iii. Table of contents

- A. The covariant Riemann curvature tensor
  - A.1. Component symmetries of covariant four-index tensors
  - A.2. Pair symmetry and flat spacetime
  - A.3. Algebraic symmetries and vanishing components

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

/-- All-covariant `(0, 4)` Riemann curvature tensor in `(1 + d)` spacetime dimensions, carrying
last-pair antisymmetry, pair-exchange symmetry, and the first (algebraic) Bianchi identity. -/
structure RiemannTensor (d : ℕ := 3) where
  /-- Underlying covariant `(0, 4)` tensor `R_{ρσμν}`. -/
  tensor : ℝT[d, .down, .down, .down, .down]
  /-- Antisymmetry in the last pair of indices: `R_{ρσμν} = -R_{ρσνμ}`. -/
  skew_last : {tensor | ρ σ μ ν = -(tensor | ρ σ ν μ)}ᵀ
  /-- Symmetry under exchange of the first and second index pairs: `R_{ρσμν} = R_{μνρσ}`. -/
  pair_symm : {tensor | ρ σ μ ν = tensor | μ ν ρ σ}ᵀ
  /-- First (algebraic) Bianchi identity: `R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`. -/
  first_bianchi : {tensor | ρ σ μ ν + tensor | ρ μ ν σ + tensor | ρ ν σ μ}ᵀ = 0

-- The generated injectivity and `sizeOf` lemmas simplify through the tensor-valued field, where
-- `simp` exhausts its recursion budget; they are not useful rewrite rules in this form.
attribute [nolint simpNF] RiemannTensor.mk.injEq RiemannTensor.mk.sizeOf_spec

namespace RiemannTensor

/-- The covariant component of a Riemann curvature tensor in the standard basis. -/
noncomputable def component {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr R.tensor ![ρ, σ, μ, ν]

lemma basis_repr_apply {d : ℕ} (R : RiemannTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down, .down, .down]) :
    (Tensor.basis _).repr R.tensor b = R.component (b 0) (b 1) (b 2) (b 3) := by
  have hb : b = ![b 0, b 1, b 2, b 3] := by
    ext i
    fin_cases i <;> rfl
  simpa [component] using congrArg ((Tensor.basis _).repr R.tensor) hb

/-- Two covariant Riemann curvature tensors are equal when their underlying tensors agree. -/
@[ext]
lemma ext {d : ℕ} {R S : RiemannTensor d} (h : R.tensor = S.tensor) : R = S := by
  cases R
  cases S
  subst h
  rfl

/-- Two covariant Riemann curvature tensors are equal when all of their covariant components
agree. -/
lemma ext_component {d : ℕ} {R S : RiemannTensor d}
    (h : ∀ ρ σ μ ν, R.component ρ σ μ ν = S.component ρ σ μ ν) : R = S := by
  apply ext
  apply (Tensor.basis _).repr.injective
  ext b
  rw [R.basis_repr_apply, S.basis_repr_apply]
  exact h (b 0) (b 1) (b 2) (b 3)

/-!

### A.1. Component symmetries of covariant four-index tensors

Translating index-permutation identities on any `(0, 4)` real Lorentz tensor into component
identities on the standard basis.

-/

private lemma basis_repr_perm_involutive {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (σ : Fin 4 → Fin 4) (hinv : ∀ j, σ (σ j) = j)
    (hσ : IsReindexing (c := ![Color.down, Color.down, Color.down, Color.down])
      (c1 := ![Color.down, Color.down, Color.down, Color.down]) σ)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down, .down, .down]) :
    (Tensor.basis _).repr (permT σ hσ T) b =
      (Tensor.basis _).repr T ![b (σ 0), b (σ 1), b (σ 2), b (σ 3)] := by
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  have hp : (fun i : Fin 4 => b (IsReindexing.inv σ hσ i)) =
      ![b (σ 0), b (σ 1), b (σ 2), b (σ 3)] := by
    ext i
    rw [IsReindexing.inv_eq_self_of_involutive σ hinv]
    fin_cases i <;> rfl
  rw [hp]

private lemma basis_repr_skew_first {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hskew : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = -(Tensor.basis _).repr T ![σ, ρ, μ, ν] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hskew
  rw [basis_repr_perm_involutive (-T) ![1, 0, 2, 3] (fun j => by fin_cases j <;> rfl)] at h
  simpa using h

private lemma basis_repr_skew_last {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hskew : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = -(Tensor.basis _).repr T ![ρ, σ, ν, μ] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hskew
  rw [basis_repr_perm_involutive (-T) ![0, 1, 3, 2] (fun j => by fin_cases j <;> rfl)] at h
  simpa using h

lemma basis_repr_pair_symm {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hpair : {T | ρ σ μ ν = T | μ ν ρ σ}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = (Tensor.basis _).repr T ![μ, ν, ρ, σ] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hpair
  rw [basis_repr_perm_involutive T ![2, 3, 0, 1] (fun j => by fin_cases j <;> rfl)] at h
  exact h

private lemma basis_repr_first_bianchi {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hbianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] + (Tensor.basis _).repr T ![ρ, μ, ν, σ] +
      (Tensor.basis _).repr T ![ρ, ν, σ, μ] = 0 := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hbianchi
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
    permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_cycle_last_three_eq] at h
  have h1 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] i)) = ![ρ, μ, ν, σ] := by
    ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] (![0, 2, 3, 1] i))) = ![ρ, ν, σ, μ] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2] at h
  linarith [h]

/-- The covariant components of the Riemann curvature tensor are antisymmetric in their last two
indices. -/
lemma component_skew_last {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ ν = -R.component ρ σ ν μ :=
  basis_repr_skew_last R.tensor R.skew_last ρ σ μ ν

/-- The covariant components of the Riemann curvature tensor are symmetric under exchanging the
first and last pairs of indices. -/
lemma component_pair_symm {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ ν = R.component μ ν ρ σ :=
  basis_repr_pair_symm R.tensor R.pair_symm ρ σ μ ν

/-- The covariant components of the Riemann curvature tensor satisfy the cyclic first Bianchi
identity. -/
lemma component_first_bianchi {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ ν + R.component ρ μ ν σ + R.component ρ ν σ μ = 0 :=
  basis_repr_first_bianchi R.tensor R.first_bianchi ρ σ μ ν

/-!

### A.2. Pair symmetry and flat spacetime

Pair-exchange symmetry follows algebraically from antisymmetry in both index pairs together with
the first Bianchi identity; in flat spacetime, all curvature vanishes identically.

-/

private lemma pair_symm_of_skew_comp {ι : Type*} (comp : ι → ι → ι → ι → ℝ)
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

/-- Any covariant four-index tensor that is antisymmetric in both index pairs and satisfies the
first Bianchi identity is symmetric under exchanging the two pairs. -/
lemma pair_symm_of_skew {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (skew_first : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ)
    (skew_last : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ)
    (first_bianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) :
    {T | ρ σ μ ν = T | μ ν ρ σ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  have hb : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  rw [basis_repr_perm_involutive T ![2, 3, 0, 1] (fun j => by fin_cases j <;> rfl), hb]
  exact pair_symm_of_skew_comp (fun i j k l => (Tensor.basis _).repr T ![i, j, k, l])
    (basis_repr_skew_first T skew_first)
    (basis_repr_skew_last T skew_last)
    (basis_repr_first_bianchi T first_bianchi) (b 0) (b 1) (b 2) (b 3)

/-- Constructs a covariant Riemann curvature tensor from a four-index tensor that is antisymmetric
in both index pairs and satisfies the first Bianchi identity. -/
def ofSkew {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (skew_first : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ)
    (skew_last : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ)
    (first_bianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) :
    RiemannTensor d where
  tensor := T
  skew_last := skew_last
  pair_symm := pair_symm_of_skew T skew_first skew_last first_bianchi
  first_bianchi := first_bianchi

/-- The zero Riemann curvature tensor of flat spacetime. -/
def flat (d : ℕ := 3) : RiemannTensor d where
  tensor := 0
  skew_last := by simp
  pair_symm := by simp
  first_bianchi := by simp

/-- The flat-spacetime curvature tensor vanishes identically. -/
@[simp]
lemma flat_tensor {d : ℕ} : (flat d).tensor = 0 := rfl

/-- Every component of the flat-spacetime curvature tensor vanishes. -/
@[simp]
lemma flat_component {d : ℕ} (ρ σ μ ν : Fin 1 ⊕ Fin d) : (flat d).component ρ σ μ ν = 0 := by
  simp [component]

/-!

### A.3. Algebraic symmetries and vanishing components

The algebraic identities carried by a covariant Riemann tensor — antisymmetry in the last pair,
symmetry under exchange of the two pairs, and the first Bianchi identity — force antisymmetry in the
first pair and force every component with a repeated index to vanish.

-/

variable {d : ℕ} (R : RiemannTensor d)

/-- The covariant components of the Riemann curvature tensor are antisymmetric in their first two
indices. -/
lemma component_skew_first (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ ν = -R.component σ ρ μ ν := by
  have h1 : R.component σ ρ μ ν = R.component μ ν σ ρ := R.component_pair_symm σ ρ μ ν
  have h2 : R.component μ ν σ ρ = -R.component μ ν ρ σ := R.component_skew_last μ ν σ ρ
  have h3 : R.component μ ν ρ σ = R.component ρ σ μ ν := R.component_pair_symm μ ν ρ σ
  rw [h1, h2, h3]
  ring

/-- The covariant Riemann curvature tensor is antisymmetric in its first pair of indices. -/
lemma skew_first : {R.tensor | ρ σ μ ν = -(R.tensor | σ ρ μ ν)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply]
  rw [R.basis_repr_apply, R.basis_repr_apply]
  exact R.component_skew_first (b 0) (b 1) (b 2) (b 3)

/-- A covariant component of the Riemann curvature tensor vanishes when the two indices in the
first pair coincide. -/
lemma component_eq_zero_of_repeated_first (ρ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ ρ μ ν = 0 := by
  have h := R.component_skew_first ρ ρ μ ν
  linarith

/-- A covariant component of the Riemann curvature tensor vanishes when the two indices in the
last pair coincide. -/
lemma component_eq_zero_of_repeated_last (ρ σ μ : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ μ = 0 := by
  have h := R.component_skew_last ρ σ μ μ
  linarith

/-- Simultaneously swapping the indices within each pair preserves every covariant component of
the Riemann curvature tensor. -/
lemma component_swap_both_pairs (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.component ρ σ μ ν = R.component σ ρ ν μ := by
  rw [R.component_skew_first ρ σ μ ν, R.component_skew_last σ ρ μ ν]
  ring

/-- Simultaneously swapping the indices within each pair preserves the covariant Riemann curvature
tensor. -/
lemma swap_both_pairs : {R.tensor | ρ σ μ ν = R.tensor | σ ρ ν μ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  rw [R.basis_repr_apply, R.basis_repr_apply]
  exact R.component_swap_both_pairs (b 0) (b 1) (b 2) (b 3)

end RiemannTensor

end GeneralRelativity
