/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Motion

/-!

# Lagrangian systems with external forces

An external force pushes a Lagrangian system by a covector that depends on its state of motion.

## i. Overview

A force field `F` assigns to every state of motion `v` at the position `q` a covector `F(v)` at
`q`. A trajectory `γ` is a motion of the Lagrangian `L` under the force `F` when its rate of change
of state `γ̈` obeys the Lagrange–d'Alembert equation

`ω_L(γ̈, w) = dE(w) - F(γ̇)(dπ w)`

for every tangent vector `w` of the tangent bundle, where `π : TQ → Q` is the projection. In a chart
it reads `d/dt ∂L/∂v = ∂L/∂q + F`. Without force it is Lagrange's equation. The force of a
potential `V` is `F = -dV`, and a motion under this force is a motion of the Lagrangian `L - V`.

## ii. Key results

- `ForceField` : A force field on a configuration manifold.
- `ForceField.ofPotential` : The force `-dV` of a potential `V`.
- `Lagrangian.IsMotionWithForce` : The Lagrange–d'Alembert equation.
- `Lagrangian.isMotionWithForce_zero_iff` : Without force the motions are those of `L`.
- `Lagrangian.isMotionWithForce_ofPotential_iff` : The motions under the force of a potential `V`
  are the motions of `L - V`.

## iii. Table of contents

- A. Force fields
- B. The Lagrange–d'Alembert equation
- C. Potential forces

## iv. References

- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.8 [ref: MarsdenRatiu1999].

-/

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-!

## A. Force fields

-/

variable (I Q) in
/-- A force field on the configuration manifold `Q`: to every state of motion `v` at the position
`q` it assigns a covector `F(v)` at `q`. -/
def ForceField : Type _ := (v : TangentBundle I Q) → TangentSpace I v.proj →L[ℝ] ℝ

namespace ForceField

instance : Zero (ForceField I Q) := inferInstanceAs (Zero ((v : TangentBundle I Q) → _))

omit [IsManifold I ∞ Q] in
/-- The zero force field exerts no force. -/
@[simp]
lemma zero_apply (v : TangentBundle I Q) : (0 : ForceField I Q) v = 0 := rfl

/-- The force `-dV` of a potential `V` on the configuration manifold. -/
def ofPotential (V : Q → ℝ) : ForceField I Q := fun v ↦ -mvfderiv I V v.proj

omit [IsManifold I ∞ Q] in
/-- The force of a potential `V` at a state of motion `v` is `-dV` at the position of `v`. -/
lemma ofPotential_apply (V : Q → ℝ) (v : TangentBundle I Q) :
    ofPotential V v = -mvfderiv I V v.proj := rfl

end ForceField

namespace Lagrangian

variable (L : Lagrangian I Q)

/-!

## B. The Lagrange–d'Alembert equation

-/

/-- A trajectory `γ` is a motion of the Lagrangian `L` under the force field `F` when its state of
motion changes differentiably in time and its rate of change `γ̈` obeys the Lagrange–d'Alembert
equation `ω_L(γ̈, w) = dE(w) - F(γ̇)(dπ w)` at every instant. -/
def IsMotionWithForce (F : ForceField I Q) (γ : Time → Q) : Prop :=
  ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t ∧
    ∀ w, SmoothBundleForm.eval₂ L.lagrangeForm (velocity I γ t)
      (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) w =
      mvfderiv I.tangent L.energy (velocity I γ t) w -
        F (velocity I γ t) (mfderiv I.tangent I (π E (TangentSpace I)) (velocity I γ t) w)

/-- Without external force the Lagrange–d'Alembert equation is Lagrange's equation. -/
lemma isMotionWithForce_zero_iff {γ : Time → Q} : L.IsMotionWithForce 0 γ ↔ L.IsMotion γ := by
  simp only [IsMotionWithForce, IsMotion, ForceField.zero_apply, zero_apply, sub_zero]

variable [I.Boundaryless] in
/-- The Lagrange–d'Alembert equation in the chart at the state of motion. Let `X` be a rate of
change of the state of motion `v` whose position part is the velocity of `v`. Then `X` obeys
`ω_L(X, w) = dE(w) - f(dπ w)` for every `w` exactly when in the chart at `v` the momentum changes by
the total force: `d(∂ℓ/∂v)(X) = ∂ℓ/∂q + f`, where `ℓ = L ∘ (chart at v)⁻¹`. -/
lemma forall_eval₂_lagrangeForm_eq_sub_iff (v : TangentBundle I Q) {X : TangentSpace I.tangent v}
    (hX₁ : X.1 = v.2) (f : E →L[ℝ] ℝ) :
    (∀ W, SmoothBundleForm.eval₂ L.lagrangeForm v X W =
        mvfderiv I.tangent L.energy v W - f (mfderiv I.tangent I (π E (TangentSpace I)) v W)) ↔
      (fderiv ℝ (linearLegendreMap (L ∘ (extChartAt I.tangent v).symm))
          (extChartAt I.tangent v v) X).2 =
        fderiv ℝ (fun q ↦ (L ∘ (extChartAt I.tangent v).symm) (q, (extChartAt I.tangent v v).2))
          (extChartAt I.tangent v v).1 + f := by
  have hL : ContDiffAt ℝ 2 (L ∘ (extChartAt I.tangent v).symm) (extChartAt I.tangent v v) :=
    ((L.contMDiff v).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)
  rw [← symplecticForm_fderiv_linearLegendreMap_apply_eq_sub_iff hL
    (hX₁.trans (Manifold.extChartAt_tangent_self_snd v).symm) f]
  refine forall_congr' fun W ↦ ?_
  rw [L.eval₂_lagrangeForm_eq_fderiv_linearLegendreMap v X W, L.mvfderiv_energy_eq_fderiv v,
    Bundle.mfderiv_proj]
  rfl

/-!

## C. Potential forces

-/

variable (I) in
/-- The potential energy `V ∘ π` of a smooth potential `V` on the configuration manifold, as a
Lagrangian. -/
def potential (V : C^∞⟮I, Q; ℝ⟯) : Lagrangian I Q :=
  ⟨V ∘ π E (TangentSpace I), V.contMDiff.comp (contMDiff_proj _)⟩

/-- The potential energy of a state of motion is the potential at its position. -/
@[simp]
lemma potential_apply (V : C^∞⟮I, Q; ℝ⟯) (v : TangentBundle I Q) :
    potential I V v = V v.proj := rfl

/-- The difference of two Lagrangians takes the difference of their values. -/
@[simp]
lemma sub_apply (L₁ L₂ : Lagrangian I Q) (v : TangentBundle I Q) :
    (L₁ - L₂) v = L₁ v - L₂ v := rfl

/-- Subtracting a potential energy does not change the Legendre map. -/
lemma legendre_sub_potential (V : C^∞⟮I, Q; ℝ⟯) : (L - potential I V).legendre = L.legendre := by
  funext v
  unfold legendre
  congr 1
  simp only [sub_apply, potential_apply]
  exact fderiv_sub_const (f := fun w : E ↦ L (TotalSpace.mk' E v.proj w)) (x := (v.2 : E)) _

/-- Subtracting a potential energy adds it to the energy. -/
lemma energy_sub_potential (V : C^∞⟮I, Q; ℝ⟯) (v : TangentBundle I Q) :
    (L - potential I V).energy v = L.energy v + V v.proj := by
  rw [energy_apply, energy_apply, legendre_sub_potential, sub_apply, potential_apply]
  ring

/-- Subtracting a potential energy does not change the Lagrange two-form. -/
lemma lagrangeForm_sub_potential (V : C^∞⟮I, Q; ℝ⟯) :
    (L - potential I V).lagrangeForm = L.lagrangeForm := by
  unfold lagrangeForm lagrangeOneForm
  congr 3
  -- Equal maps have equal pullbacks; the smoothness proofs are carried along.
  generalize (L - potential I V).contMDiff_legendre = hc
  revert hc
  rw [L.legendre_sub_potential V]
  exact fun _ ↦ rfl

/-- Subtracting a potential energy does not change the fibre Hessian. -/
lemma fiberHessian_sub_potential (V : C^∞⟮I, Q; ℝ⟯) :
    (L - potential I V).fiberHessian = L.fiberHessian := by
  funext v
  rw [fiberHessian_eq_fderiv_legendre, fiberHessian_eq_fderiv_legendre, legendre_sub_potential]

/-- Subtracting a potential energy keeps a Lagrangian regular. -/
lemma isRegular_sub_potential_iff (V : C^∞⟮I, Q; ℝ⟯) :
    (L - potential I V).IsRegular ↔ L.IsRegular := by
  simp only [isRegular_iff, fiberHessian_sub_potential]

/-- The motions of `L` under the force `-dV` of a potential `V` are the motions of the Lagrangian
`L - V`. -/
theorem isMotionWithForce_ofPotential_iff (V : C^∞⟮I, Q; ℝ⟯) {γ : Time → Q} :
    L.IsMotionWithForce (ForceField.ofPotential V) γ ↔ (L - potential I V).IsMotion γ := by
  -- `d(E + V ∘ π)(w) = dE(w) + dV(dπ w)`.
  have hE : ∀ (v : TangentBundle I Q) (w : TangentSpace I.tangent v),
      mvfderiv I.tangent (L - potential I V).energy v w =
        mvfderiv I.tangent L.energy v w +
          mvfderiv I V v.proj (mfderiv I.tangent I (π E (TangentSpace I)) v w) := by
    intro v w
    have hEV : (L - potential I V).energy = L.energy + V ∘ π E (TangentSpace I) :=
      funext (L.energy_sub_potential V)
    have hπ : MDifferentiableAt I.tangent I (π E (TangentSpace I)) v :=
      (contMDiff_proj (TangentSpace I) v).mdifferentiableAt one_ne_zero
    have hL : MDifferentiableAt I.tangent 𝓘(ℝ, ℝ) L.energy v :=
      (L.contMDiff_energy v).mdifferentiableAt (by simp)
    have hV : MDifferentiableAt I 𝓘(ℝ, ℝ) V v.proj :=
      (V.contMDiff v.proj).mdifferentiableAt (by simp)
    rw [hEV, mvfderiv_add hL (hV.comp v hπ), add_apply,
      mvfderiv_comp_apply v hV hπ w]
  refine forall_congr' fun t ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  rw [lagrangeForm_sub_potential, hE, ForceField.ofPotential_apply, neg_apply,
    sub_neg_eq_add]

end Lagrangian

end ClassicalMechanics.Geometric
