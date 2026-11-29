/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

meta import Lean.Util.CollectAxioms
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Physlib.Cosmology.FLRW.Distances
public import Physlib.Mathematics.Geometry.Metric.Lorentzian.Defs
public import Physlib.Relativity.MinkowskiMatrix

/-!
# The Robertson–Walker metric in comoving polar coordinates

An FLRW model defines a Lorentzian metric on its regular comoving chart, and its
comoving-distance curve has null tangent in that metric.

## i. Overview

In cosmic time and comoving polar coordinates `(t, χ, θ, φ)`, the orthonormal coframe has
scale factors `c`, `a`, `a S(χ)`, and `a S(χ) sin θ`. Pulling Physlib's Minkowski matrix
back by this diagonal matrix gives the metric at times in the model interval for each of
the three spatial geometries. At polar coordinate singularities only the matrix formula extends.

## ii. Key results

- `metricMatrix_nondegenerate_iff` characterizes the regular polar locus at a model time.
- `isLorentzian_polar` identifies the signature of the tangent form with Minkowski signature.
- `isContMDiffPseudoRiemannianBundle_polar` gives the metric section the regularity supplied
  by the model. The regularity increases with that of the scale factor.
- `pseudoInner_comovingDistance_null` identifies the incoming light tangent for the same metric.

## iii. Table of contents

- A. The comoving coframe and its metric
- B. Radial light rays
- C. Lorentzian signature on the regular polar chart

## iv. References

See the Robertson–Walker metric references in the FLRW API map.
-/

@[expose] public section

namespace Cosmology.FLRW

open Matrix Time

variable (U : FLRW)

/-!
## A. The comoving coframe and its metric
-/

/-- The components of the comoving orthonormal coframe on the regular polar chart, in the
order `(t, χ, θ, φ)`. Here `χ` is comoving radial distance and `θ` is colatitude. -/
noncomputable def polarCoframe (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  diagonal (Sum.elim (fun _ => (c : ℝ))
    ![U.a t, U.a t * U.geometry.S χ, U.a t * U.geometry.S χ * Real.sin θ])

/-- The Robertson–Walker metric matrix in comoving polar coordinates, with positive time sign. -/
noncomputable def metricMatrix (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  (U.polarCoframe c t χ θ)ᵀ * minkowskiMatrix * U.polarCoframe c t χ θ

/-- The diagonal entries give the coefficients of `dt²`, `dχ²`, `dθ²` and `dφ²`. -/
lemma metricMatrix_eq_diagonal (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    U.metricMatrix c t χ θ = diagonal (Sum.elim (fun _ => (c : ℝ) ^ 2)
      ![-(U.a t) ^ 2, -(U.a t * U.geometry.S χ) ^ 2,
        -(U.a t * U.geometry.S χ * Real.sin θ) ^ 2]) := by
  rw [metricMatrix, polarCoframe, minkowskiMatrix.as_diagonal, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rcases i with i | i
  · simp [sq]
  · fin_cases i <;> simp [sq]

lemma metricMatrix_isSymm (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).IsSymm := by
  rw [U.metricMatrix_eq_diagonal]
  exact isSymm_diagonal _

/-- The determinant records both angular coordinate singularities. -/
lemma det_metricMatrix (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).det =
      -(c : ℝ) ^ 2 * U.a t ^ 6 * U.geometry.S χ ^ 4 * Real.sin θ ^ 2 := by
  rw [U.metricMatrix_eq_diagonal, det_diagonal, Fintype.prod_sum_type]
  simp [Fin.prod_univ_succ]
  ring

/-- On the time interval of the model the matrix is nondegenerate exactly where both
angular scale factors are nonzero. -/
lemma metricMatrix_nondegenerate_iff (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).Nondegenerate ↔ U.geometry.S χ ≠ 0 ∧ Real.sin θ ≠ 0 := by
  rw [Matrix.nondegenerate_iff_det_ne_zero, U.det_metricMatrix]
  simp [c.val_pos.ne', (U.a_pos t ht).ne']

/-!
## B. Radial light rays
-/

/-- A coordinate tangent with radial velocity `v` and cosmic-time component `τ`. -/
def radialTangent (τ v : ℝ) : (Fin 1 ⊕ Fin 3) → ℝ :=
  Sum.elim (fun _ => τ) ![v, 0, 0]

lemma metricMatrix_radial (c : SpeedOfLight) (t : Time) (χ θ τ v : ℝ) :
    (U.metricMatrix c t χ θ).toBilin' (radialTangent τ v) (radialTangent τ v) =
      ((c : ℝ) * τ) ^ 2 - (U.a t * v) ^ 2 := by
  rw [U.metricMatrix_eq_diagonal, Matrix.toBilin'_apply']
  simp [radialTangent, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring

/-- A radial tangent lies on the null cone exactly when its comoving components satisfy
`|dχ| = c |dt| / a(t)`. The formula also holds for the zero tangent. -/
lemma metricMatrix_radial_null_iff (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (χ θ τ v : ℝ) :
    (U.metricMatrix c t χ θ).toBilin' (radialTangent τ v) (radialTangent τ v) = 0 ↔
      |v| = (c : ℝ) * |τ| / U.a t := by
  rw [U.metricMatrix_radial, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_mul, abs_mul,
    abs_of_pos c.val_pos, abs_of_pos (U.a_pos t ht), eq_div_iff (U.a_pos t ht).ne']
  rw [mul_comm (U.a t) |v|]
  exact eq_comm

/-- The tangent to the comoving-distance curve has zero metric square. On a regular polar patch
this is the incoming light ray parametrized by cosmic time. The identity extends to its endpoint
at zero comoving distance. -/
lemma comovingDistance_null (c : SpeedOfLight) {t₀ t : Time} (ht₀ : t₀ ∈ U.I)
    (ht : t ∈ U.I) (θ : ℝ) :
    (U.metricMatrix c t (U.comovingDistance c t t₀) θ).toBilin'
      (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t))
      (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t)) = 0 := by
  rw [U.metricMatrix_radial_null_iff c ht, abs_one, mul_one, U.deriv_comovingDistance ht₀ ht,
    abs_div, abs_neg, abs_of_pos c.val_pos, abs_of_pos (U.a_pos t ht)]

/-!
## C. Lorentzian signature on the regular polar chart
-/

open scoped Manifold ContDiff
open Bundle

/-- The positive and negative inertia of Physlib's Minkowski matrix in arbitrary dimension. -/
lemma _root_.minkowskiMatrix.signature (d : ℕ) :
    sigPos (@minkowskiMatrix d).toBilin'.toQuadraticMap = 1 ∧
    sigNeg (@minkowskiMatrix d).toBilin'.toQuadraticMap = d := by
  rw [minkowskiMatrix.as_diagonal, Matrix.toQuadraticMap_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have hp : {i | (0 : ℝ) < Sum.elim (1 : Fin 1 → ℝ) (-1 : Fin d → ℝ) i} = {Sum.inl 0} := by
    ext i
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    · simp
  have hn : {i | Sum.elim (1 : Fin 1 → ℝ) (-1 : Fin d → ℝ) i < 0} =
      Set.range (Sum.inr : Fin d → Fin 1 ⊕ Fin d) := by
    ext i
    rcases i with i | i <;> simp
  rw [hp, hn, Set.ncard_singleton, Set.ncard_range_of_injective Sum.inr_injective]
  simp

/-- On the regular polar patch the coframe is an isometry of the metric quadratic form with
the Minkowski quadratic form. -/
lemma metricMatrix_equivalent_minkowski (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    {χ θ : ℝ} (hχ : U.geometry.S χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (U.metricMatrix c t χ θ).toBilin'.toQuadraticMap.Equivalent
      (@minkowskiMatrix 3).toBilin'.toQuadraticMap := by
  apply Matrix.quadraticForm_equivalent_of_congruence
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, polarCoframe, det_diagonal,
    Fintype.prod_sum_type]
  simp [Fin.prod_univ_succ, c.val_pos.ne', U.a_ne_zero ht, hχ, hθ]

/-- The pseudo-inner product of the FLRW tangent fibre on the regular polar patch. -/
@[instance_reducible]
noncomputable def polarPseudoInner (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    {χ θ : ℝ} (hχ : U.geometry.S χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    PseudoInnerProductSpace ((Fin 1 ⊕ Fin 3) → ℝ) :=
  .ofMatrix _ (U.metricMatrix_isSymm c t χ θ)
    ((U.metricMatrix_nondegenerate_iff c ht χ θ).mpr ⟨hχ, hθ⟩)

/-- The coindex and index of the regular FLRW tangent fibre are one and three. -/
lemma polarPseudoInner_signature (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    {χ θ : ℝ} (hχ : U.geometry.S χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    letI := U.polarPseudoInner c ht hχ hθ
    PseudoInnerProductSpace.coindex ((Fin 1 ⊕ Fin 3) → ℝ) = 1 ∧
      PseudoInnerProductSpace.index ((Fin 1 ⊕ Fin 3) → ℝ) = 3 := by
  change sigPos (U.metricMatrix c t χ θ).toBilin'.toQuadraticMap = 1 ∧
    sigNeg (U.metricMatrix c t χ θ).toBilin'.toQuadraticMap = 3
  have h := U.metricMatrix_equivalent_minkowski c ht hχ hθ
  rw [h.sigPos_eq, h.sigNeg_eq]
  exact minkowskiMatrix.signature 3

/-- The open subset of comoving coordinate space where the FLRW polar coefficients are regular. -/
def regularPolarDomain : TopologicalSpace.Opens ((Fin 1 ⊕ Fin 3) → ℝ) where
  carrier := {x | Time.toRealCLE.symm (x (.inl 0)) ∈ U.I ∧
    U.geometry.S (x (.inr 0)) ≠ 0 ∧ Real.sin (x (.inr 1)) ≠ 0}
  is_open' := by
    have hS (s : SpatialGeometry) : Continuous s.S := by
      cases s <;> unfold SpatialGeometry.S <;> fun_prop
    exact (U.isOpen_I.preimage (Time.toRealCLE.symm.continuous.comp (continuous_apply _))).inter
      ((isOpen_ne.preimage ((hS U.geometry).comp (continuous_apply _))).inter
        (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply _))))

/-- The metric in polar coordinates gives each tangent space of the regular domain its
pseudo-inner product. -/
@[instance_reducible]
noncomputable def polarTangentPseudoInner (c : SpeedOfLight) (x : U.regularPolarDomain) :
    PseudoInnerProductSpace (TangentSpace 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) x) :=
  U.polarPseudoInner c x.property.1 x.property.2.1 x.property.2.2

/-- The Robertson–Walker metric on the regular comoving chart is Lorentzian in Physlib's
positive-time convention. -/
lemma isLorentzian_polar (c : SpeedOfLight) :
    letI := U.polarTangentPseudoInner c
    PseudoRiemannian.IsLorentzian 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) U.regularPolarDomain := by
  let _ := U.polarTangentPseudoInner c
  exact ⟨fun x => (U.polarPseudoInner_signature c x.property.1 x.property.2.1 x.property.2.2).1⟩

/-- The incoming radial light tangent is null for the pseudo-inner product of the regular
Robertson–Walker metric. -/
lemma pseudoInner_comovingDistance_null (c : SpeedOfLight) {t₀ t : Time} (ht₀ : t₀ ∈ U.I)
    (ht : t ∈ U.I) {θ : ℝ} (hχ : U.geometry.S (U.comovingDistance c t t₀) ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    letI := U.polarPseudoInner c ht hχ hθ
    let v := radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t)
    pseudoInner v v = 0 :=
  U.comovingDistance_null c ht₀ ht θ

/-- The scale factor in real cosmic time is continuously differentiable throughout the interval
of the model. Its time derivative is differentiable there by the FLRW hypotheses. -/
lemma contDiffOn_scaleFactor_real :
    ContDiffOn ℝ 1 (fun τ : ℝ => U.a (Time.toRealCLE.symm τ)) (Time.toRealCLE.symm ⁻¹' U.I) := by
  let J := Time.toRealCLE.symm ⁻¹' U.I
  have hJ : IsOpen J := U.isOpen_I.preimage Time.toRealCLE.symm.continuous
  change ContDiffOn ℝ (0 + 1) _ J
  rw [contDiffOn_succ_iff_deriv_of_isOpen hJ]
  refine ⟨U.differentiableOn_a.comp Time.toRealCLE.symm.differentiable.differentiableOn
    (fun _ h => h), by simp, contDiffOn_zero.mpr ?_⟩
  apply (U.differentiableOn_deriv_a.continuousOn.comp Time.toRealCLE.symm.continuous.continuousOn
    (fun _ h => h)).congr
  intro τ hτ
  exact (Time.hasDerivAt_comp_toRealCLE_symm U.a τ
    (U.differentiableOn_a.differentiableAt (U.isOpen_I.mem_nhds hτ))).deriv

/-- With a scale factor of class `C^n` on the model interval, the FLRW metric is a `C^n`
section of the tangent bundle's bilinear forms on the regular polar domain. -/
lemma isContMDiffPseudoRiemannianBundle_polar_of_contDiffOn (c : SpeedOfLight) {n : ℕ∞ω}
    (ha : ContDiffOn ℝ n (fun τ : ℝ => U.a (Time.toRealCLE.symm τ)) (Time.toRealCLE.symm ⁻¹' U.I)) :
    letI := U.polarTangentPseudoInner c
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) n ((Fin 1 ⊕ Fin 3) → ℝ)
      (TangentSpace 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) : U.regularPolarDomain → Type _) := by
  let _ := U.polarTangentPseudoInner c
  let G (y : (Fin 1 ⊕ Fin 3) → ℝ) :=
    U.metricMatrix c (Time.toRealCLE.symm (y (.inl 0))) (y (.inr 0)) (y (.inr 1))
  refine ⟨fun x => (G x).toBilin'.toContinuousBilinearMap, fun x => ?_, fun _ _ _ => rfl⟩
  apply (TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff
    (g := fun y => (G y).toBilin'.toContinuousBilinearMap) (x₀ := x)).mpr
  have ht := ha.contDiffAt ((U.isOpen_I.preimage Time.toRealCLE.symm.continuous).mem_nhds
    x.property.1)
  have he : ContDiffAt ℝ n (fun y : (Fin 1 ⊕ Fin 3) → ℝ => y (.inl 0)) x.1 := by
    fun_prop
  have hA : ContDiffAt ℝ n (fun y : (Fin 1 ⊕ Fin 3) → ℝ =>
      U.a (Time.toRealCLE.symm (y (.inl 0)))) x.1 :=
    ht.comp (f := fun y : (Fin 1 ⊕ Fin 3) → ℝ => y (.inl 0))
      (g := fun τ : ℝ => U.a (Time.toRealCLE.symm τ)) x.1 he
  have hS (s : SpatialGeometry) : ContDiff ℝ n s.S := by
    cases s <;> unfold SpatialGeometry.S <;> fun_prop
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.mpr fun v => contDiffWithinAt_clm_apply.mpr fun w => ?_
  rw [contDiffWithinAt_univ]
  simp [G, U.metricMatrix_eq_diagonal, Matrix.toBilin'_apply', dotProduct, mulVec_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_succ]
  fun_prop

/-- Every FLRW model supplies a `C¹` pseudo-Riemannian bundle metric on its regular polar domain. -/
lemma isContMDiffPseudoRiemannianBundle_polar (c : SpeedOfLight) :
    letI := U.polarTangentPseudoInner c
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) 1 ((Fin 1 ⊕ Fin 3) → ℝ)
      (TangentSpace 𝓘(ℝ, (Fin 1 ⊕ Fin 3) → ℝ) : U.regularPolarDomain → Type _) :=
  U.isContMDiffPseudoRiemannianBundle_polar_of_contDiffOn c U.contDiffOn_scaleFactor_real

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``polarCoframe, ``metricMatrix, ``metricMatrix_eq_diagonal, ``metricMatrix_isSymm,
      ``det_metricMatrix, ``metricMatrix_nondegenerate_iff, ``radialTangent, ``metricMatrix_radial,
      ``metricMatrix_radial_null_iff, ``comovingDistance_null, ``minkowskiMatrix.signature,
      ``metricMatrix_equivalent_minkowski, ``polarPseudoInner_signature, ``isLorentzian_polar,
      ``pseudoInner_comovingDistance_null, ``contDiffOn_scaleFactor_real,
      ``isContMDiffPseudoRiemannianBundle_polar_of_contDiffOn,
      ``isContMDiffPseudoRiemannianBundle_polar] do
    let extra := (← collectAxioms decl).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError "{decl} depends on {extra}"

end Cosmology.FLRW
