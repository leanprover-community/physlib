/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Ricci.OfRiemann

/-!

# Ricci scalar

The Ricci scalar, the trace of the Ricci tensor against the inverse metric.

## i. Overview

The Ricci scalar `R = g^{σν} Ric_{σν}` is the single curvature invariant that enters the
Einstein–Hilbert action, and the one that survives when all other curvature information is averaged
out. It is computed here from the Ricci components of `Ricci/OfRiemann.lean` and the same
contravariant metric components, so it needs no further curvature data. For a diagonal inverse
metric it reduces to the sum `∑ σ, g^{σσ} Ric_{σσ}`, and it vanishes for the flat Riemann tensor.

## ii. Key results

- `ricciScalarOfRiemann` : the Ricci scalar `R = ∑ σ ν, g^{σν} Ric_{σν}`.
- `ricciScalarOfRiemann_eq_sum_ginvComp_comp` : the scalar as the trace
  `∑ σ ν, g^{σν} (ricciTensorOfRiemann ginv hginv R).comp σ ν` of the packaged Ricci tensor.
- `ricciScalarOfRiemann_comp_swap` : the scalar is unchanged by swapping the two Ricci indices.
- `ricciScalarOfRiemann_eq_diag` : reduction to `∑ σ, g^{σσ} Ric_{σσ}` for a diagonal inverse
  metric.
- `ricciScalarOfRiemann_flat` : the flat Riemann tensor gives a vanishing Ricci scalar.

## iii. Table of contents

- A. The Ricci scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. The Ricci scalar

The definition uses only `ricciOfRiemannComp`, so the scalar is available wherever the Ricci
components are.

-/

/-- The Ricci scalar `R = ∑ σ ν, g^{σν} Ric_{σν}`, the trace of the Ricci tensor against the
contravariant metric components. -/
noncomputable def ricciScalarOfRiemann {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) : ℝ :=
  ∑ σ, ∑ ν, ginv σ ν * ricciOfRiemannComp ginv R σ ν

/-- The Ricci scalar as the trace `∑ σ ν, g^{σν} Ric_{σν}` of the Ricci tensor against the
inverse metric. -/
lemma ricciScalarOfRiemann_def {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) :
    ricciScalarOfRiemann ginv R = ∑ σ, ∑ ν, ginv σ ν * ricciOfRiemannComp ginv R σ ν := rfl

/-- The Ricci scalar is the trace of the packaged Ricci tensor against the inverse metric:
`R = ∑ σ ν, g^{σν} (ricciTensorOfRiemann ginv hginv R).comp σ ν`. -/
lemma ricciScalarOfRiemann_eq_sum_ginvComp_comp {d : ℕ}
    (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (hginv : ∀ k l, ginv k l = ginv l k)
    (R : RiemannTensor d) :
    ricciScalarOfRiemann ginv R =
      ∑ σ, ∑ ν, ginv σ ν * (ricciTensorOfRiemann ginv hginv R).comp σ ν := by
  simp only [ricciScalarOfRiemann_def]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [← ricciTensorOfRiemann_comp]

/-- The Ricci scalar only sees the symmetric part of the Ricci components: for a symmetric inverse
metric, swapping the two Ricci indices leaves it unchanged. -/
lemma ricciScalarOfRiemann_comp_swap {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) :
    ricciScalarOfRiemann ginv R = ∑ σ, ∑ ν, ginv σ ν * ricciOfRiemannComp ginv R ν σ := by
  simp only [ricciScalarOfRiemann_def]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
    congrArg (fun x => ginv σ ν * x) (ricciOfRiemannComp_symm ginv hginv R σ ν)

/-- For a diagonal inverse metric the Ricci scalar reduces to `∑ σ, g^{σσ} Ric_{σσ}`. -/
lemma ricciScalarOfRiemann_eq_diag {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdiag : ∀ k l, k ≠ l → ginv k l = 0) (R : RiemannTensor d) :
    ricciScalarOfRiemann ginv R = ∑ σ, ginv σ σ * ricciOfRiemannComp ginv R σ σ := by
  simp only [ricciScalarOfRiemann_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · intro ν _ hνσ
    rw [hdiag σ ν hνσ.symm, zero_mul]
  · intro hσ
    exact absurd (Finset.mem_univ σ) hσ

/-- The flat Riemann tensor gives a vanishing Ricci scalar. -/
@[simp]
lemma ricciScalarOfRiemann_flat {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    ricciScalarOfRiemann ginv (RiemannTensor.flat d) = 0 := by
  simp [ricciScalarOfRiemann_def]

end GeneralRelativity
