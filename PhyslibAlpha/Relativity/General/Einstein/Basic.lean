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

# Einstein curvature tensor

All-covariant symmetric `(0, 2)` Einstein tensor and its components.

## i. Overview

The Einstein tensor `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` packages the trace-reversed Ricci tensor
and is the curvature side of the Einstein field equations, its vanishing expressing the vacuum. The
subtracted trace is what fixes the trace of `G` itself to `-R` in four dimensions, as
`Einstein/Trace.lean` shows. The tensor is symmetric in its two indices, because the Ricci tensor
and the metric both are, which is why it is represented here as an all-covariant `(0, 2)` real
Lorentz tensor carrying the symmetry `G_{σν} = G_{νσ}` as a field, as `RicciTensor` and
`RiemannTensor` do for their symmetries.

## ii. Key results

- `EinsteinTensor` : all-covariant `(0, 2)` Einstein curvature tensor with an explicit symmetry
  field.
- `EinsteinTensor.comp` : standard-basis components `G_{σν}` indexed by `Fin 1 ⊕ Fin d`.
- `EinsteinTensor.comp_symm` : symmetry of the components, `G_{σν} = G_{νσ}`.
- `EinsteinTensor.flat` : the vanishing Einstein tensor of flat spacetime.
- `EinsteinTensor.ext`, `EinsteinTensor.ext_comp` : equality from the underlying tensor or the
  components.

## iii. Table of contents

- A. The covariant Einstein tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4, The Field Equations
  (https://arxiv.org/pdf/gr-qc/9712019#page=110). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. The covariant Einstein tensor

Carrying the symmetry as a field means every later statement about the Einstein tensor can use
`G_{σν} = G_{νσ}` without reproving it.

-/

/-- All-covariant `(0, 2)` Einstein curvature tensor `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` in
`(1 + d)` spacetime dimensions, carrying symmetry in its two indices: `G_{σν} = G_{νσ}`. -/
structure EinsteinTensor (d : ℕ := 3) where
  /-- Underlying covariant `(0, 2)` tensor `G_{σν}`. -/
  tensor : ℝT[d, .down, .down]
  /-- Symmetry in the two indices: `G_{σν} = G_{νσ}`. -/
  symm : {tensor | σ ν = tensor | ν σ}ᵀ

-- The generated injectivity and `sizeOf` lemmas simplify through the tensor-valued field, where
-- `simp` exhausts its recursion budget; they are not useful rewrite rules in this form.
attribute [nolint simpNF] EinsteinTensor.mk.injEq EinsteinTensor.mk.sizeOf_spec

namespace EinsteinTensor

/-- Covariant component `G_{σν}` in the standard basis. -/
noncomputable def comp {d : ℕ} (S : EinsteinTensor d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr S.tensor ![σ, ν]

/-- Evaluating a covariant Einstein tensor in the standard basis gives the Einstein component
`G_{σν}`. -/
lemma basis_repr_apply {d : ℕ} (S : EinsteinTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down]) :
    (Tensor.basis _).repr S.tensor b = S.comp (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by
    ext i
    fin_cases i <;> rfl
  simpa [comp] using congrArg ((Tensor.basis _).repr S.tensor) hb

/-- The symmetry `G_{σν} = G_{νσ}` of the components in the standard basis, read from the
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

/-- Component form of symmetry: `G_{σν} = G_{νσ}`. -/
lemma comp_symm {d : ℕ} (S : EinsteinTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    S.comp σ ν = S.comp ν σ :=
  basis_repr_symm S.tensor S.symm σ ν

/-- Two covariant Einstein tensors are equal when their underlying curvature tensors agree. -/
@[ext]
lemma ext {S T : EinsteinTensor d} (h : S.tensor = T.tensor) : S = T := by
  cases S
  cases T
  subst h
  rfl

/-- Two covariant Einstein tensors are equal when all of their covariant components agree. -/
lemma ext_comp {S T : EinsteinTensor d}
    (h : ∀ σ ν, S.comp σ ν = T.comp σ ν) : S = T := by
  apply ext
  apply (Tensor.basis _).repr.injective
  ext b
  rw [S.basis_repr_apply, T.basis_repr_apply]
  exact h (b 0) (b 1)

/-- The zero Einstein curvature tensor of flat spacetime. -/
def flat (d : ℕ := 3) : EinsteinTensor d where
  tensor := 0
  symm := by simp

/-- The flat-spacetime Einstein tensor vanishes identically. -/
@[simp]
lemma flat_tensor {d : ℕ} : (flat d).tensor = 0 := rfl

/-- Every component of the flat-spacetime Einstein tensor vanishes. -/
@[simp]
lemma flat_comp {d : ℕ} (σ ν : Fin 1 ⊕ Fin d) : (flat d).comp σ ν = 0 := by
  simp [comp, flat]

end EinsteinTensor

end GeneralRelativity
