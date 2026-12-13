/-
Copyright (c) 2026 Nicola Bernini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicola Bernini
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Gauge changes on chains and triangle Wilson loops

Changing site bases can trivialize an open chain, but a closed loop can obstruct this.

## i. Overview

We model links with elements of a group. The link from site i to site j transforms
as `Wᵢ⁻¹ * Uᵢⱼ * Wⱼ`. A based loop is conjugated, so centrality is independent
of these choices. In the example the links are spin rotations in `SU(2)`.

## ii. Key results

- `LatticeQFT.WilsonLoop.finiteOpenChain`: all nearest-neighbor links of an open chain can
  be made the identity.
- `LatticeQFT.WilsonLoop.triangleChangeBasis`: the ordered product is conjugated at its base.
- `LatticeQFT.WilsonLoop.exampleNoScalarGauge`: an exact triangle with no scalar gauge.

## iii. Table of contents

- A. Gauge changes on chains and triangles
- B. An exact SU(2) triangle

## iv. References

- Celada et al., *Wilson Loop as a Tool to Investigate Chirality-Induced Spin Selectivity:
  Role of Vibrations and Multiple Channels*, J. Phys. Chem. Lett. 17, 5629–5638 (2026),
  Eq. (1) and the Wilson Loop Analysis section. [ref: Celada:2026WilsonLoop]

-/

@[expose] public section

open scoped Matrix
open Matrix

namespace LatticeQFT.WilsonLoop

/-!
## A. Gauge changes on chains and triangles
-/

variable {G : Type*} [Group G]

/-- Express an oriented link in the new source and target bases. -/
def changeBasis (source link target : G) : G := source⁻¹ * link * target

/-- Build the site frames starting with the identity at site zero. -/
private def chainFrame (u : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => (u n)⁻¹ * chainFrame u n

/-- Site bases on an open chain with only nearest-neighbor bonds.
The statement holds simultaneously at every bond, hence for any finite prefix. -/
lemma openChain (u : ℕ → G) :
    ∃ w : ℕ → G, w 0 = 1 ∧ ∀ n, changeBasis (w n) (u n) (w (n + 1)) = 1 := by
  refine ⟨chainFrame u, rfl, ?_⟩
  intro n
  show (chainFrame u n)⁻¹ * u n * ((u n)⁻¹ * chainFrame u n) = 1
  group

/-- The finite-chain form: N bonds connect N + 1 consecutively numbered sites. -/
lemma finiteOpenChain {N : ℕ} (u : Fin N → G) :
    ∃ w : Fin (N + 1) → G, w 0 = 1 ∧
      ∀ j : Fin N, changeBasis (w j.castSucc) (u j) (w j.succ) = 1 := by
  let extLink (n : ℕ) : G := if h : n < N then u ⟨n, h⟩ else 1
  obtain ⟨w, h₀, hw⟩ := openChain extLink
  refine ⟨fun j => w j.val, h₀, ?_⟩
  intro j
  simpa [extLink, j.isLt] using hw j.val

/-- An ordered triangle loop transforms by conjugation at its base vertex. -/
lemma triangleChangeBasis (a b c u v w : G) :
    changeBasis a u b * changeBasis b v c * changeBasis c w a =
      a⁻¹ * (u * v * w) * a := by
  unfold changeBasis
  group

private lemma memCenter_of_conjugate {a u : G}
    (h : a⁻¹ * u * a ∈ Subgroup.center G) : u ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at h ⊢
  intro z
  have he := congrArg (fun x : G => a * x * a⁻¹) (h (a⁻¹ * z * a))
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
    mul_inv_cancel_right, inv_mul_cancel_right, mul_inv_cancel, mul_one] using he

/-- A noncentral loop prevents making all three links central by site rotations.
Scalar spin matrices are central, so this also obstructs making every bond spin-independent. -/
lemma triangleObstruction (u v w : G) (h : u * v * w ∉ Subgroup.center G)
    (a b c : G) :
    ¬ (changeBasis a u b ∈ Subgroup.center G ∧
      changeBasis b v c ∈ Subgroup.center G ∧ changeBasis c w a ∈ Subgroup.center G) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hc := (Subgroup.center G).mul_mem ((Subgroup.center G).mul_mem h₁ h₂) h₃
  rw [triangleChangeBasis] at hc
  exact h (memCenter_of_conjugate hc)

/-!
## B. An exact SU(2) triangle
-/

/-- Spin rotations in two complex dimensions. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- i times Pauli X. -/
noncomputable def xMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

/-- i times Pauli Y. -/
def yMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- The diagonal loop matrix for the example. -/
noncomputable def loopMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I, 0; 0, Complex.I]

lemma xMem : xMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  · simp [xMatrix, Matrix.det_fin_two, Complex.I_mul_I]

lemma yMem : yMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [yMatrix, Matrix.det_fin_two]

/-- First bond of the triangle. -/
noncomputable def x : SU2 := ⟨xMatrix, xMem⟩

/-- Second bond of the triangle. -/
noncomputable def y : SU2 := ⟨yMatrix, yMem⟩

lemma exampleLoop :
    ((x * y * (1 : SU2)).val : Matrix (Fin 2) (Fin 2) ℂ) = loopMatrix := by
  rw [mul_one]
  change xMatrix * yMatrix = loopMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xMatrix, yMatrix, loopMatrix, Matrix.mul_apply, Fin.sum_univ_two]

lemma exampleNoncentral : x * y * (1 : SU2) ∉ Subgroup.center SU2 := by
  intro hc
  have h := congrArg Subtype.val (Subgroup.mem_center_iff.mp hc x).symm
  change (x * y * (1 : SU2)).val * xMatrix =
    xMatrix * (x * y * (1 : SU2)).val at h
  rw [exampleLoop] at h
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
  have er := congrArg Complex.re e
  norm_num [xMatrix, loopMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] at er

/-- No local spin bases make all three links central in this example. -/
lemma exampleObstruction (a b c : SU2) :
    ¬ (changeBasis a x b ∈ Subgroup.center SU2 ∧
      changeBasis b y c ∈ Subgroup.center SU2 ∧ changeBasis c (1 : SU2) a ∈ Subgroup.center SU2) :=
  triangleObstruction x y 1 exampleNoncentral a b c

private lemma memCenter_of_scalar (u : SU2)
    (hu : ∃ z : ℂ, u.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    u ∈ Subgroup.center SU2 := by
  obtain ⟨z, hz⟩ := hu
  rw [Subgroup.mem_center_iff]
  intro v
  symm
  apply Subtype.ext
  change u.val * v.val = v.val * u.val
  rw [hz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- At least one bond remains nonscalar in any choice of local spin bases. -/
lemma exampleNoScalarGauge (a b c : SU2) :
    ¬ ((∃ z : ℂ, (changeBasis a x b).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
       (∃ z : ℂ, (changeBasis b y c).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
       (∃ z : ℂ, (changeBasis c (1 : SU2) a).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rintro ⟨h₁, h₂, h₃⟩
  exact exampleObstruction a b c
    ⟨memCenter_of_scalar _ h₁, memCenter_of_scalar _ h₂, memCenter_of_scalar _ h₃⟩

end LatticeQFT.WilsonLoop
