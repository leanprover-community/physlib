/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Basic

/-!
# The signature of a pseudo-inner product

The index and the coindex of a real pseudo-inner product count its negative and positive
directions, and they are locally constant in the form.

## i. Overview

The index of a real pseudo-inner product space `E` is the largest dimension of a subspace on
which the form is negative definite, Mathlib's `sigNeg` of the quadratic form
`v ↦ pseudoInner ℝ v v`; the coindex is the positive analogue `sigPos`. Nondegeneracy and
Sylvester's law of inertia give `coindex E + index E = finrank ℝ E`, and negating the form
exchanges the two. Near a form with trivial radical on a finite-dimensional normed space, every
continuous bilinear form has trivial radical and the same signature, which is what makes the
index of a pseudo-Riemannian metric locally constant.

O'Neill defines the index of a symmetric bilinear form on a finite-dimensional space. Here
`index` and `coindex` are `0` on an infinite-dimensional space, and `coindex_add_index_eq_finrank`
and `index_neg` hold in every dimension. The local constancy of the signature uses only the
quadratic form `v ↦ b v v`, so it needs no symmetry of `b`. Mathlib's `sigNeg` and `sigPos` need
ordered scalars, so the signature is stated over `ℝ`.

## ii. Key results

- `QuadraticForm.sigNeg_eq_of_negDef_of_posDef` : Sylvester's law of inertia, reading the index
  off a splitting into a negative definite and a positive definite subspace.
- `ContinuousLinearMap.eventually_sigNeg_eq` : the signature is locally constant on the forms
  with trivial radical.
- `PseudoInnerProductSpace.index` and `PseudoInnerProductSpace.coindex` : the numbers of negative
  and positive directions.
- `PseudoInnerProductSpace.coindex_add_index_eq_finrank` : they add up to the dimension.
- `PseudoInnerProductSpace.index_neg` : negating the form exchanges index and coindex.
- `Matrix.quadraticForm_equivalent_of_congruence` : congruent matrices define equivalent quadratic
  forms.

## iii. Table of contents

- A. Reading a signature off a splitting
- B. Perturbation of definite subspaces
- C. The index of a pseudo-inner product space
- D. Congruent matrices

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 2, Definition 18 and Lemma 26.

-/

@[expose] public section

open Filter Metric Module QuadraticMap
open scoped Topology

/-!

## A. Reading a signature off a splitting

-/

namespace QuadraticForm

variable {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [FiniteDimensional 𝕜 M] {Q : QuadraticForm 𝕜 M}
  {V W : Submodule 𝕜 M}

lemma sigPos_add_sigNeg_of_radical_eq_bot (hQ : Q.radical = ⊥) :
    sigPos Q + sigNeg Q = finrank 𝕜 M := by
  have h := sigPos_add_sigNeg_add_radical (Q := Q)
  rwa [hQ, finrank_bot, add_zero] at h

/-- **Sylvester's law of inertia**, read off a splitting: a form negative definite on `V` and
positive definite on `W`, of complementary dimensions, has index `finrank 𝕜 V`. -/
lemma sigNeg_eq_of_negDef_of_posDef (hV : ((-Q).restrict V).PosDef) (hW : (Q.restrict W).PosDef)
    (hdim : finrank 𝕜 V + finrank 𝕜 W = finrank 𝕜 M) : sigNeg Q = finrank 𝕜 V := by
  have h1 := le_sigNeg_of_negDef Q hV
  have h2 := le_sigPos_of_posDef Q hW
  have h3 := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- The positive part of `sigNeg_eq_of_negDef_of_posDef`. -/
lemma sigPos_eq_of_negDef_of_posDef (hV : ((-Q).restrict V).PosDef) (hW : (Q.restrict W).PosDef)
    (hdim : finrank 𝕜 V + finrank 𝕜 W = finrank 𝕜 M) : sigPos Q = finrank 𝕜 W := by
  have h1 := le_sigNeg_of_negDef Q hV
  have h2 := le_sigPos_of_posDef Q hW
  have h3 := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

end QuadraticForm

/-!

## B. Perturbation of definite subspaces

-/

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {b : F →L[ℝ] F →L[ℝ] ℝ} {V : Submodule ℝ F}

/-- A strict sign condition `0 < s * b v v` on the nonzero vectors of a subspace of a
finite-dimensional space is open in the bilinear form `b`. -/
lemma eventually_forall_pos_mul (s : ℝ) (hb : ∀ v ∈ V, v ≠ 0 → 0 < s * b v v) :
    ∀ᶠ c in 𝓝 b, ∀ v ∈ V, v ≠ 0 → 0 < s * c v v := by
  have hK : IsCompact ((V : Set F) ∩ sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left V.isClosed_of_finiteDimensional
  have hcont : Continuous fun p : (F →L[ℝ] F →L[ℝ] ℝ) × F ↦ s * p.1 p.2 p.2 := by fun_prop
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := fun c v ↦ 0 < s * c v v)
    fun v hv ↦ hcont.continuousAt.eventually <| lt_mem_nhds <|
      hb v hv.1 (ne_zero_of_mem_unit_sphere ⟨v, hv.2⟩)] with c hc v hv hv0
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv0)
  have hu := hc (‖v‖⁻¹ • v)
    ⟨V.smul_mem _ hv, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv0)⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at hu
  have key : 0 < ‖v‖⁻¹ * (‖v‖⁻¹ * (s * c v v)) := by linarith
  exact (mul_pos_iff_of_pos_left hn).mp ((mul_pos_iff_of_pos_left hn).mp key)

/-- Positive definiteness on a fixed subspace of a finite-dimensional space is an open condition
on the bilinear form. -/
lemma eventually_posDef_restrict (hb : (b.toBilinForm.toQuadraticMap.restrict V).PosDef) :
    ∀ᶠ c in 𝓝 b, (c.toBilinForm.toQuadraticMap.restrict V).PosDef := by
  filter_upwards [eventually_forall_pos_mul 1 fun v hv hv0 ↦ by
    simpa using hb ⟨v, hv⟩ (by simpa using hv0)] with c hc v hv
  simpa using hc v v.2 (by simpa using hv)

/-- Negative definiteness on a fixed subspace of a finite-dimensional space is an open condition
on the bilinear form. -/
lemma eventually_negDef_restrict (hb : ((-b.toBilinForm.toQuadraticMap).restrict V).PosDef) :
    ∀ᶠ c in 𝓝 b, ((-c.toBilinForm.toQuadraticMap).restrict V).PosDef := by
  filter_upwards [eventually_forall_pos_mul (-1) fun v hv hv0 ↦ by
    simpa using hb ⟨v, hv⟩ (by simpa using hv0)] with c hc v hv
  simpa using hc v v.2 (by simpa using hv)

/-- **The signature is locally constant.** Every continuous bilinear form near a form with trivial
radical has trivial radical and the same `sigPos` and `sigNeg`.

No symmetry is assumed: `sigPos`, `sigNeg` and `radical` only see the quadratic form
`v ↦ b v v`. -/
lemma eventually_sigNeg_eq (hb : b.toBilinForm.toQuadraticMap.radical = ⊥) :
    ∀ᶠ c in 𝓝 b, c.toBilinForm.toQuadraticMap.radical = ⊥ ∧
      sigPos c.toBilinForm.toQuadraticMap = sigPos b.toBilinForm.toQuadraticMap ∧
      sigNeg c.toBilinForm.toQuadraticMap = sigNeg b.toBilinForm.toQuadraticMap := by
  obtain ⟨W, hWdim, hW⟩ := exists_finrank_eq_sigPos_and_posDef b.toBilinForm.toQuadraticMap
  obtain ⟨V, hVdim, hV⟩ := exists_finrank_eq_sigNeg_and_negDef b.toBilinForm.toQuadraticMap
  have hb' := QuadraticForm.sigPos_add_sigNeg_of_radical_eq_bot hb
  filter_upwards [eventually_posDef_restrict hW, eventually_negDef_restrict hV] with c hcW hcV
  have h1 := le_sigPos_of_posDef _ hcW
  have h2 := le_sigNeg_of_negDef _ hcV
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := c.toBilinForm.toQuadraticMap)
  exact ⟨Submodule.finrank_eq_zero.mp (by omega), by omega, by omega⟩

end ContinuousLinearMap

/-!

## C. The index of a pseudo-inner product space

-/

namespace PseudoInnerProductSpace

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- The quadratic form `v ↦ pseudoInner ℝ v v`. -/
noncomputable def toQuadraticForm : QuadraticForm ℝ E :=
  (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.toQuadraticMap

@[simp]
lemma toQuadraticForm_apply (v : E) : toQuadraticForm E v = pseudoInner ℝ v v :=
  rfl

/-- The *index*: the largest dimension of a subspace on which the form is negative definite. It is
`0` when `E` is infinite-dimensional. -/
noncomputable def index : ℕ := sigNeg (toQuadraticForm E)

/-- The *coindex*: the largest dimension of a subspace on which the form is positive definite. It
is `0` when `E` is infinite-dimensional. -/
noncomputable def coindex : ℕ := sigPos (toQuadraticForm E)

lemma index_le_finrank : index E ≤ finrank ℝ E := by
  rw [index, ← sigPos_neg]
  exact sigPos_le_finrank _

lemma coindex_le_finrank : coindex E ≤ finrank ℝ E :=
  sigPos_le_finrank _

/-- Nondegeneracy, restated: the quadratic form `v ↦ pseudoInner ℝ v v` has trivial radical. -/
lemma radical_toQuadraticForm_eq_bot : (toQuadraticForm E).radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ext_pseudoInner_right (𝕜 := ℝ) fun w ↦ ?_
  have h := congr($(LinearMap.mem_ker.mp (QuadraticMap.radical_le_ker_polarBilin hv)) w)
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, toQuadraticForm_apply,
    pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_comm v w,
    LinearMap.zero_apply] at h
  rw [pseudoInner_zero_left]
  linarith

/-- The coindex and the index add up to the dimension. In infinite dimension both sides are `0`. -/
lemma coindex_add_index_eq_finrank : coindex E + index E = finrank ℝ E := by
  by_cases hE : FiniteDimensional ℝ E
  · exact QuadraticForm.sigPos_add_sigNeg_of_radical_eq_bot (radical_toQuadraticForm_eq_bot E)
  · have h1 := index_le_finrank E
    have h2 := coindex_le_finrank E
    rw [finrank_of_not_finite hE] at h1 h2 ⊢
    omega

lemma toQuadraticForm_neg : (letI := neg ℝ E; toQuadraticForm E) = -toQuadraticForm E :=
  rfl

/-- Negating the form exchanges the index and the coindex. -/
@[simp]
lemma index_neg : (letI := neg ℝ E; index E) = coindex E := by
  rw [index, toQuadraticForm_neg, sigNeg_neg, coindex]

/-- Negating the form exchanges the coindex and the index. -/
@[simp]
lemma coindex_neg : (letI := neg ℝ E; coindex E) = index E := by
  rw [coindex, toQuadraticForm_neg, sigPos_neg, index]

variable {E}

/-- A form of positive index lives on a finite-dimensional space. -/
lemma finiteDimensional_of_index_pos (h : 0 < index E) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (h.trans_le (index_le_finrank E))

/-- A form of positive coindex lives on a finite-dimensional space. -/
lemma finiteDimensional_of_coindex_pos (h : 0 < coindex E) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (h.trans_le (coindex_le_finrank E))

variable [FiniteDimensional ℝ E] {V W : Submodule ℝ E}

/-- **Computing the index.** A negative definite `V` and a positive definite `W` of complementary
dimensions determine the index, namely `finrank ℝ V`. -/
lemma index_eq_of_negDef_of_posDef (hV : ∀ v ∈ V, v ≠ 0 → pseudoInner ℝ v v < 0)
    (hW : ∀ w ∈ W, w ≠ 0 → 0 < pseudoInner ℝ w w)
    (hdim : finrank ℝ V + finrank ℝ W = finrank ℝ E) : index E = finrank ℝ V :=
  QuadraticForm.sigNeg_eq_of_negDef_of_posDef
    (fun v hv ↦ by simpa using hV v v.2 (by simpa using hv))
    (fun w hw ↦ by simpa using hW w w.2 (by simpa using hw)) hdim

/-- **Computing the coindex.** A negative definite `V` and a positive definite `W` of
complementary dimensions determine the coindex, namely `finrank ℝ W`. -/
lemma coindex_eq_of_negDef_of_posDef (hV : ∀ v ∈ V, v ≠ 0 → pseudoInner ℝ v v < 0)
    (hW : ∀ w ∈ W, w ≠ 0 → 0 < pseudoInner ℝ w w)
    (hdim : finrank ℝ V + finrank ℝ W = finrank ℝ E) : coindex E = finrank ℝ W :=
  QuadraticForm.sigPos_eq_of_negDef_of_posDef
    (fun v hv ↦ by simpa using hV v v.2 (by simpa using hv))
    (fun w hw ↦ by simpa using hW w w.2 (by simpa using hw)) hdim

end PseudoInnerProductSpace

/-!

## D. Congruent matrices

-/

open scoped Matrix in
/-- An invertible change of basis `P` makes the quadratic forms of `Pᵀ * g * P` and `g`
equivalent. -/
lemma Matrix.quadraticForm_equivalent_of_congruence {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g P : Matrix ι ι R) (hP : IsUnit P) :
    (Pᵀ * g * P).toBilin'.toQuadraticMap.Equivalent g.toBilin'.toQuadraticMap := by
  let e := P.toLinearEquiv' hP.nonempty_invertible.some
  refine ⟨⟨e, fun x ↦ ?_⟩⟩
  rw [← Matrix.toBilin'_comp]
  rfl
