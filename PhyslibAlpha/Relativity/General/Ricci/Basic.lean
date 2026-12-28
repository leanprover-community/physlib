/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.Reindexing
public import Batteries.Linter.Simp
public import Physlib.Relativity.Tensors.RealTensor.Basic

/-!

# Ricci curvature tensor

All-covariant symmetric `(0, 2)` Ricci curvature tensor and its components.

## i. Overview

The Ricci tensor is the trace of the Riemann tensor over one pair of indices,
`Ric_{σν} = R^ρ_{σρν}`, and measures how volumes of geodesic bundles change along a flow. It is
symmetric in its two indices, which is why it is represented here as an all-covariant `(0, 2)` real
Lorentz tensor carrying the symmetry `Ric_{σν} = Ric_{νσ}` as a field, as `RiemannTensor` does for
its algebraic symmetries.

## ii. Key results

- `RicciTensor` : all-covariant `(0, 2)` Ricci curvature tensor with an explicit symmetry field.
- `RicciTensor.comp` : standard-basis components `Ric_{σν}` indexed by `Fin 1 ⊕ Fin d`.
- `RicciTensor.comp_symm` : symmetry of the components, `Ric_{σν} = Ric_{νσ}`.
- `RicciTensor.flat` : the vanishing Ricci tensor of flat spacetime.
- `RicciTensor.ext`, `RicciTensor.ext_comp` : equality from the underlying tensor or the components.

## iii. Table of contents

- A. The covariant Ricci tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. The covariant Ricci tensor

Carrying the symmetry as a field means every later statement about the Ricci tensor can use
`Ric_{σν} = Ric_{νσ}` without reproving it.

-/

/-- All-covariant `(0, 2)` Ricci curvature tensor in `(1 + d)` spacetime dimensions, carrying
symmetry in its two indices: `Ric_{σν} = Ric_{νσ}`. -/
structure RicciTensor (d : ℕ := 3) where
  /-- Underlying covariant `(0, 2)` tensor `Ric_{σν}`. -/
  tensor : ℝT[d, .down, .down]
  /-- Symmetry in the two indices: `Ric_{σν} = Ric_{νσ}`. -/
  symm : {tensor | σ ν = tensor | ν σ}ᵀ

-- The generated injectivity and `sizeOf` lemmas simplify through the tensor-valued field, where
-- `simp` exhausts its recursion budget; they are not useful rewrite rules in this form.
attribute [nolint simpNF] RicciTensor.mk.injEq RicciTensor.mk.sizeOf_spec

namespace RicciTensor

/-- Covariant component `Ric_{σν}` in the standard basis. -/
noncomputable def comp {d : ℕ} (S : RicciTensor d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr S.tensor ![σ, ν]

/-- Evaluating a covariant Ricci tensor in the standard basis gives the Ricci component
`Ric_{σν}`. -/
lemma basis_repr_apply {d : ℕ} (S : RicciTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down]) :
    (Tensor.basis _).repr S.tensor b = S.comp (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by
    ext i
    fin_cases i <;> rfl
  simpa [comp] using congrArg ((Tensor.basis _).repr S.tensor) hb

/-- The symmetry `Ric_{σν} = Ric_{νσ}` of the components in the standard basis, read from the
symmetry of the tensor. -/
lemma basis_repr_symm {d : ℕ} (T : ℝT[d, .down, .down])
    (hsymm : {T | σ ν = T | ν σ}ᵀ) (σ ν : Fin 1 ⊕ Fin d) :
    (Tensor.basis _).repr T ![σ, ν] = (Tensor.basis _).repr T ![ν, σ] := by
  have h := congrArg (fun t : ℝT[d, .down, .down] =>
    (Tensor.basis _).repr t ![σ, ν]) hsymm
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_swap_two_eq] at h
  have hp : (fun i : Fin 2 => ![σ, ν] (![1, 0] i)) = ![ν, σ] := by
    ext i; fin_cases i <;> rfl
  simpa [hp] using h

/-- Component form of symmetry: `Ric_{σν} = Ric_{νσ}`. -/
lemma comp_symm {d : ℕ} (S : RicciTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    S.comp σ ν = S.comp ν σ :=
  basis_repr_symm S.tensor S.symm σ ν

/-- Two covariant Ricci tensors are equal when their underlying curvature tensors agree. -/
@[ext]
lemma ext {S T : RicciTensor d} (h : S.tensor = T.tensor) : S = T := by
  cases S
  cases T
  subst h
  rfl

/-- Two covariant Ricci tensors are equal when all of their covariant components agree. -/
lemma ext_comp {S T : RicciTensor d}
    (h : ∀ σ ν, S.comp σ ν = T.comp σ ν) : S = T := by
  apply ext
  apply (Tensor.basis _).repr.injective
  ext b
  rw [S.basis_repr_apply, T.basis_repr_apply]
  exact h (b 0) (b 1)

/-- The zero Ricci curvature tensor of flat spacetime. -/
def flat (d : ℕ := 3) : RicciTensor d where
  tensor := 0
  symm := by simp

/-- The flat-spacetime Ricci tensor vanishes identically. -/
@[simp]
lemma flat_tensor {d : ℕ} : (flat d).tensor = 0 := rfl

/-- Every component of the flat-spacetime Ricci tensor vanishes. -/
@[simp]
lemma flat_comp {d : ℕ} (σ ν : Fin 1 ⊕ Fin d) : (flat d).comp σ ν = 0 := by
  simp [comp, flat]

end RicciTensor

end GeneralRelativity
