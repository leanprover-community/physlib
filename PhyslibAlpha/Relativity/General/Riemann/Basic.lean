/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Tensors.Reindexing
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
- `RiemannTensor.comp` : standard-basis components `R_{ρσμν}` indexed by `Fin 1 ⊕ Fin d`.
- `RiemannTensor.pair_symm_of_skew_comp`, `RiemannTensor.pair_symm_of_skew` : pair-exchange
  symmetry derived from antisymmetry in both index pairs and the first Bianchi identity.
- `RiemannTensor.ofSkew` : constructs a covariant Riemann tensor from both index-pair
  antisymmetries and the first Bianchi identity.
- `RiemannTensor.flat`, `RiemannTensor.flat_tensor`, `RiemannTensor.flat_comp` : the zero
  curvature tensor of flat spacetime.
- `RiemannTensor.skew_first`, `RiemannTensor.swap_mixed` : first-pair antisymmetry and
  simultaneous pair-internal swap symmetry.
- `RiemannTensor.zero_of_repeated_first`, `RiemannTensor.zero_of_repeated_last` : vanishing of
  components with repeated indices in either pair.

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

/-- Covariant component `R_{ρσμν}` in the standard basis. -/
noncomputable def comp {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr R.tensor ![ρ, σ, μ, ν]

/-- Standard-basis evaluation of a covariant Riemann tensor matches `comp`. -/
lemma basis_repr_apply {d : ℕ} (R : RiemannTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down, .down, .down]) :
    (Tensor.basis _).repr R.tensor b = R.comp (b 0) (b 1) (b 2) (b 3) := by
  have hb : b = ![b 0, b 1, b 2, b 3] := by
    ext i
    fin_cases i <;> rfl
  simpa [comp] using congrArg ((Tensor.basis _).repr R.tensor) hb

/-!

### A.1. Component symmetries of covariant four-index tensors

Translating index-permutation identities on any `(0, 4)` real Lorentz tensor into component
identities on the standard basis.

-/

/-- Extract first-pair antisymmetry on standard-basis components from a tensor identity. -/
lemma basis_repr_skew_first {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hskew : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = -(Tensor.basis _).repr T ![σ, ρ, μ, ν] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hskew
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)] at h
  have hp : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![1, 0, 2, 3] i)) = ![σ, ρ, μ, ν] := by
    ext i; fin_cases i <;> rfl
  simpa [hp] using h

/-- Extract last-pair antisymmetry on standard-basis components from a tensor identity. -/
lemma basis_repr_skew_last {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hskew : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = -(Tensor.basis _).repr T ![ρ, σ, ν, μ] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hskew
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)] at h
  have hp : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 1, 3, 2] i)) = ![ρ, σ, ν, μ] := by
    ext i; fin_cases i <;> rfl
  simpa [hp] using h

/-- Extract pair-exchange symmetry on standard-basis components from a tensor identity. -/
lemma basis_repr_pair_symm {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hpair : {T | ρ σ μ ν = T | μ ν ρ σ}ᵀ) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] = (Tensor.basis _).repr T ![μ, ν, ρ, σ] := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hpair
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)] at h
  have hp : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![2, 3, 0, 1] i)) = ![μ, ν, ρ, σ] := by
    ext i; fin_cases i <;> rfl
  simpa [hp] using h

/-- Extract the cyclic first Bianchi identity on standard-basis components from a tensor
identity. -/
lemma basis_repr_first_bianchi {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (hbianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![ρ, σ, μ, ν] + (Tensor.basis _).repr T ![ρ, μ, ν, σ] +
      (Tensor.basis _).repr T ![ρ, ν, σ, μ] = 0 := by
  have h := congrArg (fun t : ℝT[d, .down, .down, .down, .down] =>
    (Tensor.basis _).repr t ![ρ, σ, μ, ν]) hbianchi
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
    permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)] at h
  have h1 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] i)) = ![ρ, μ, ν, σ] := by
    ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 4 => ![ρ, σ, μ, ν] (![0, 2, 3, 1] (![0, 2, 3, 1] i))) = ![ρ, ν, σ, μ] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2] at h
  linarith [h]

/-- Component form of last-pair antisymmetry: `R_{ρσμν} = -R_{ρσνμ}`. -/
lemma comp_skew_last {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν = -R.comp ρ σ ν μ :=
  basis_repr_skew_last R.tensor R.skew_last ρ σ μ ν

/-- Component form of pair-exchange symmetry: `R_{ρσμν} = R_{μνρσ}`. -/
lemma comp_pair_symm {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν = R.comp μ ν ρ σ :=
  basis_repr_pair_symm R.tensor R.pair_symm ρ σ μ ν

/-- Component form of the first (algebraic) Bianchi identity:
`R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`. -/
lemma comp_first_bianchi {d : ℕ} (R : RiemannTensor d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    R.comp ρ σ μ ν + R.comp ρ μ ν σ + R.comp ρ ν σ μ = 0 :=
  basis_repr_first_bianchi R.tensor R.first_bianchi ρ σ μ ν

/-!

### A.2. Pair symmetry and flat spacetime

Pair-exchange symmetry follows algebraically from antisymmetry in both index pairs together with
the first Bianchi identity; in flat spacetime, all curvature vanishes identically.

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

/-- Pair-exchange symmetry `R_{ρσμν} = R_{μνρσ}` derived from antisymmetry in both index pairs
and the first Bianchi identity. -/
lemma pair_symm_of_skew {d : ℕ} (T : ℝT[d, .down, .down, .down, .down])
    (skew_first : {T | ρ σ μ ν = -(T | σ ρ μ ν)}ᵀ)
    (skew_last : {T | ρ σ μ ν = -(T | ρ σ ν μ)}ᵀ)
    (first_bianchi : {T | ρ σ μ ν + T | ρ μ ν σ + T | ρ ν σ μ}ᵀ = 0) :
    {T | ρ σ μ ν = T | μ ν ρ σ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  have hb : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  conv_rhs =>
    arg 2
    ext i
    rw [IsReindexing.inv_eq_of_rightInverse ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)]
  have hperm : (fun i : Fin 4 => b (![2, 3, 0, 1] i)) = ![b 2, b 3, b 0, b 1] := by
    ext i; fin_cases i <;> rfl
  rw [hperm, hb]
  exact pair_symm_of_skew_comp (fun i j k l => (Tensor.basis _).repr T ![i, j, k, l])
    (basis_repr_skew_first T skew_first)
    (basis_repr_skew_last T skew_last)
    (basis_repr_first_bianchi T first_bianchi) (b 0) (b 1) (b 2) (b 3)

/-- Construct a covariant Riemann tensor from antisymmetry in both index pairs and the first
Bianchi identity, deriving pair symmetry `R_{ρσμν} = R_{μνρσ}` by cyclic summation. -/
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
lemma flat_comp {d : ℕ} (ρ σ μ ν : Fin 1 ⊕ Fin d) : (flat d).comp ρ σ μ ν = 0 := by
  simp [comp, flat]

/-!

### A.3. Algebraic symmetries and vanishing components

The algebraic identities carried by a covariant Riemann tensor — antisymmetry in the last pair,
symmetry under exchange of the two pairs, and the first Bianchi identity — force antisymmetry in the
first pair and force every component with a repeated index to vanish.

-/

variable {d : ℕ} (R : RiemannTensor d)

/-- Two covariant Riemann tensors are equal when their underlying curvature tensors agree. -/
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

/-- Antisymmetry of the covariant Riemann tensor in its first index pair,
`R_{ρσμν} = -R_{σρμν}`. -/
lemma skew_first : {R.tensor | ρ σ μ ν = -(R.tensor | σ ρ μ ν)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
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

/-- Simultaneously swapping the two indices within each pair preserves the covariant Riemann tensor,
`R_{ρσμν} = R_{σρνμ}`. -/
lemma swap_mixed : {R.tensor | ρ σ μ ν = R.tensor | σ ρ ν μ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  rw [R.basis_repr_apply, R.basis_repr_apply]
  exact R.comp_swap_mixed (b 0) (b 1) (b 2) (b 3)

end RiemannTensor

end GeneralRelativity
