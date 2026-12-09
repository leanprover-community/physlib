/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.GaugeTransformation

/-!
# Connections on the trivial gauge bundle

Smooth connection forms on the product bundle correspond to smooth gauge potentials on spacetime.

## i. Overview

At `(x, g)` write a velocity as `(v, X)`, where its matrix velocity in the fiber is `g X`.
A connection form returns `X` on vertical velocities and is equivariant under right translation.
Restriction to the identity section gives the potential `A`. Equivariance and linearity then
force the connection at every other point: `ω (x, g) (v, X) = Ad(g⁻¹) (A x v) + X`.
Transporting the connection by `(x, g) ↦ (x, U x * g)` and restricting it to the identity
section gives the potential `Ad(U) A - (dU) U⁻¹`.

The group `G` is a closed subgroup of invertible matrices, and is not given manifold charts here.
A connection is therefore called smooth when it is smooth along every smooth family of points
and velocities, parametrized by a normed space; this is smoothness along plots, as in
diffeology. The condition is neither too weak nor too strong: by
`GlobalGaugeGroup.TrivialConnection.potentialEquiv` the smooth connections are exactly those
whose potential is jointly smooth in point and velocity, the usual condition in physics.

For a unitary gauge group, `A` is anti-Hermitian. The local formulation uses the Hermitian
potential `a = −i A`. Multiplying the connection law by `−i` gives
`a ↦ U a U⁻¹ + i (dU) U⁻¹`. Thus the additive shift is `i` times the right logarithmic
derivative; the unscaled `(dU) U⁻¹` is the quantity modeled on jets by
`GlobalGaugeGroup.maurerCartan`.

## ii. Key results

- `GlobalGaugeGroup.TrivialConnection.potentialEquiv` : restriction to the identity section is
  an equivalence between smooth connections and smooth gauge potentials.
- `GlobalGaugeGroup.TrivialConnection.transform_form` : the transformed connection is the inverse
  pullback under the gauge transformation.
- `GlobalGaugeGroup.TrivialConnection.potential_transform` : restriction to the identity section
  intertwines the gauge actions on connections and potentials.
- `GlobalGaugeGroup.GaugePotential.smul_form` : the resulting transformation law on potentials.
- `GlobalGaugeGroup.GaugePotential.neg_I_smul_smul_form` : the same law for the physics
  potential `a = −i A`, with shift `+i (dU) U⁻¹`.
- `GlobalGaugeGroup.GaugePotential.isHermitian_neg_I_smul_form` : for a unitary gauge group the
  physics potential is Hermitian.

## iii. Table of contents

- A. Smooth potentials and connection forms
- B. Restriction and reconstruction
- C. Gauge transformations

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle
open scoped ContDiff Matrix.Norms.Operator RightActions

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ] (G : GlobalGaugeGroup κ) (d : ℕ)

/-!
## A. Smooth potentials and connection forms
-/

/-- A Lie-algebra-valued spacetime one-form whose evaluation is smooth in point and velocity. -/
@[ext] structure GaugePotential where
  /-- The linear map at each spacetime point. -/
  form : SpaceTime d → SpaceTime d →ₗ[ℝ] G.lieAlgebra
  /-- The matrix `A x v` depends smoothly on the point `x` and the velocity `v` together. -/
  smooth : ContDiff ℝ ∞ fun z : SpaceTime d × SpaceTime d => (form z.1 z.2 : Matrix κ κ ℂ)

/-- A smooth principal connection form in left-translated fiber velocity coordinates: at
  `(x, g)` a velocity is written `(v, X)`, with matrix velocity `g X` in the fiber. -/
@[ext] structure TrivialConnection where
  /-- The connection evaluated on spacetime and fiber velocities. -/
  form : TotalSpace G.toSubgroup (G.TrivialBundle d) →
    (SpaceTime d × G.lieAlgebra) →ₗ[ℝ] G.lieAlgebra
  /-- On a vertical velocity `(0, X)` the connection returns the generator `X`. -/
  vertical : ∀ z X, form z (0, X) = X
  /-- Right translation by `h` acts on the values of the connection by `Ad(h⁻¹)`. -/
  equivariant : ∀ z (h : G.toSubgroup) v X, form (z <• h) (v, G.adjoint h⁻¹ X) =
    G.adjoint h⁻¹ (form z (v, X))
  /-- The connection is smooth along every smooth family of points and velocities. Since `G`
    has no manifold charts here, smoothness is tested along such families (plots). Parameter
    spaces in `Type` are enough: those used here are spacetime and its products. -/
  smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E → SpaceTime d) (g : E → G.toSubgroup) (X : E → G.lieAlgebra),
    ContDiff ℝ ∞ x → ContDiff ℝ ∞ v → ContDiff ℝ ∞ (fun e => ((g e).1 : Matrix κ κ ℂ)) →
    ContDiff ℝ ∞ (fun e => (X e : Matrix κ κ ℂ)) →
    ContDiff ℝ ∞ fun e => (form ⟨x e, g e⟩ (v e, X e) : Matrix κ κ ℂ)

variable {G d}

/-!
## B. Restriction and reconstruction
-/

/-- Pull a connection back along the identity section `x ↦ (x, 1)`. -/
noncomputable def TrivialConnection.potential (c : G.TrivialConnection d) : G.GaugePotential d where
  form x := (c.form ⟨x, 1⟩).comp (LinearMap.inl ℝ _ _)
  smooth := c.smooth Prod.fst Prod.snd (fun _ => 1) (fun _ => 0)
    contDiff_fst contDiff_snd contDiff_const contDiff_const

@[simp]
lemma TrivialConnection.potential_form (c : G.TrivialConnection d) (x v : SpaceTime d) :
    c.potential.form x v = c.form ⟨x, 1⟩ (v, 0) := rfl

/-- Equivariance fixes the spacetime component; vertical reproduction fixes the rest. -/
lemma TrivialConnection.form_eq (c : G.TrivialConnection d) (x : SpaceTime d)
    (g : G.toSubgroup) (v : SpaceTime d) (X : G.lieAlgebra) :
    c.form ⟨x, g⟩ (v, X) = G.adjoint g⁻¹ (c.potential.form x v) + X := by
  have h := c.equivariant ⟨x, 1⟩ g v 0
  simp only [TotalSpace.smul_mk, op_smul_eq_mul, one_mul, adjoint_zero] at h
  simpa only [map_add, c.vertical, h, TrivialConnection.potential_form] using
    congrArg (c.form ⟨x, g⟩) (show (v, X) = (v, 0) + (0, X) by simp)

/-- Extend a spacetime potential to the bundle by equivariance and vertical reproduction. -/
noncomputable def GaugePotential.connection (A : G.GaugePotential d) : G.TrivialConnection d where
  form z := ((G.adjointLinear z.snd⁻¹).comp (A.form z.proj)).coprod LinearMap.id
  vertical z X := by simp
  equivariant z h v X := by
    simp only [TotalSpace.proj_smul, TotalSpace.snd_smul, op_smul_eq_mul,
      LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.id_apply, adjointLinear_apply,
      mul_inv_rev, adjoint_mul, adjoint_add]
  smooth x v g X hx hv hg hX := by
    have hi := contDiff_val_inv hg
    exact ((hi.mul (A.smooth.comp (hx.prodMk hv))).mul hg).add hX

@[simp]
lemma GaugePotential.connection_form (A : G.GaugePotential d) (x : SpaceTime d)
    (g : G.toSubgroup) (v : SpaceTime d) (X : G.lieAlgebra) :
    A.connection.form ⟨x, g⟩ (v, X) = G.adjoint g⁻¹ (A.form x v) + X := rfl

/-- Restricting the reconstructed connection to the identity section returns the potential. -/
@[simp]
lemma GaugePotential.potential_connection (A : G.GaugePotential d) :
    A.connection.potential = A := by
  apply GaugePotential.ext
  funext x
  apply LinearMap.ext
  intro v
  simp

/-- A connection is reconstructed from its restriction to the identity section. -/
@[simp]
lemma TrivialConnection.connection_potential (c : G.TrivialConnection d) :
    c.potential.connection = c := by
  apply TrivialConnection.ext
  funext ⟨x, g⟩
  apply LinearMap.ext
  rintro ⟨v, X⟩
  exact (c.form_eq x g v X).symm

/-- Smooth connections on the trivial bundle correspond to smooth spacetime potentials. -/
noncomputable def TrivialConnection.potentialEquiv :
    G.TrivialConnection d ≃ G.GaugePotential d where
  toFun := TrivialConnection.potential
  invFun := GaugePotential.connection
  left_inv := TrivialConnection.connection_potential
  right_inv := GaugePotential.potential_connection

@[simp]
lemma TrivialConnection.potentialEquiv_apply (c : G.TrivialConnection d) :
    TrivialConnection.potentialEquiv c = c.potential := rfl

@[simp]
lemma TrivialConnection.potentialEquiv_symm_apply (A : G.GaugePotential d) :
    TrivialConnection.potentialEquiv.symm A = A.connection := rfl

/-!
## C. Gauge transformations
-/

local notation "R[" U "]" => rightLogDeriv (G.toDifferentiableLocalGaugeTransform d U)

/-- Pull a connection form back by the inverse of `(x, g) ↦ (x, U x * g)`. Differentiating
  `U x * g` shows that this map sends the velocity `(v, X)` to
  `(v, X + Ad((U x * g)⁻¹) (R(U)(v)))`; at each bundle point the transformed form undoes this
  shift and evaluates the original connection at the preimage. -/
noncomputable def TrivialConnection.transform (c : G.TrivialConnection d)
    (U : G.smoothLocalGaugeTransforms d) : G.TrivialConnection d where
  form z := (c.form (GaugeTransform.ofContinuousMap (U⁻¹).1 z)).comp
    ((LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ _ _ -
      ((G.adjointLinear z.snd⁻¹).comp (R[U] z.proj)).comp (LinearMap.fst ℝ _ _)))
  vertical z X := by simp [c.vertical]
  equivariant z h v X := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.sub_apply, adjointLinear_apply, TotalSpace.proj_smul,
      TotalSpace.snd_smul, op_smul_eq_mul, (GaugeTransform.ofContinuousMap (U⁻¹).1).map_op_smul,
      ← c.equivariant, mul_inv_rev, adjoint_mul, sub_eq_add_neg, adjoint_add, adjoint_neg]
  smooth x v g X hx hv hg hX := by
    have hi : ContDiff ℝ ∞ fun x => ((U⁻¹.1 x).1 : Matrix κ κ ℂ) := U⁻¹.2
    have hR := (contDiff_rightLogDeriv U).comp (hx.prodMk hv)
    exact c.smooth x v (fun e => U⁻¹.1 (x e) * g e)
      (fun e => X e - G.adjoint (g e)⁻¹ (R[U] (x e) (v e))) hx hv ((hi.comp hx).mul hg)
      (hX.sub (((contDiff_val_inv hg).mul hR).mul hg))

@[simp]
lemma TrivialConnection.transform_form_apply (c : G.TrivialConnection d)
    (U : G.smoothLocalGaugeTransforms d) (x : SpaceTime d) (g : G.toSubgroup)
    (v : SpaceTime d) (X : G.lieAlgebra) :
    (c.transform U).form ⟨x, g⟩ (v, X) =
      c.form ⟨x, (U.1 x)⁻¹ * g⟩ (v, X - G.adjoint g⁻¹ (R[U] x v)) := rfl

/-- Restricting the transformed connection to the identity section gives the inhomogeneous gauge
  transformation law. -/
lemma TrivialConnection.potential_transform_form (c : G.TrivialConnection d)
    (U : G.smoothLocalGaugeTransforms d) (x v : SpaceTime d) :
    (c.transform U).potential.form x v = G.adjoint (U.1 x) (c.potential.form x v) -
      R[U] x v := by
  rw [TrivialConnection.potential_form, TrivialConnection.transform_form_apply]
  simp only [mul_one, inv_one, adjoint_one, zero_sub]
  simpa only [inv_inv, sub_eq_add_neg] using c.form_eq x (U.1 x)⁻¹ v (-R[U] x v)

/-- Evaluating the transformed connection on the image velocity recovers the original form.
  This characterizes inverse pullback on the whole bundle, not only on the identity section. -/
lemma TrivialConnection.transform_form (c : G.TrivialConnection d)
    (U : G.smoothLocalGaugeTransforms d) (z : TotalSpace G.toSubgroup (G.TrivialBundle d))
    (v : SpaceTime d) (X : G.lieAlgebra) :
    (c.transform U).form (GaugeTransform.ofContinuousMap U.1 z)
      (v, X + G.adjoint (U.1 z.proj * z.snd)⁻¹ (R[U] z.proj v)) = c.form z (v, X) := by
  obtain ⟨x, g⟩ := z
  simp

noncomputable instance : SMul (G.smoothLocalGaugeTransforms d) (G.GaugePotential d) where
  smul U A := (A.connection.transform U).potential

/-- In the canonical section a smooth gauge transformation acts by `Ad(U) A - (dU) U⁻¹`. -/
lemma GaugePotential.smul_form (U : G.smoothLocalGaugeTransforms d) (A : G.GaugePotential d)
    (x v : SpaceTime d) :
    (U • A).form x v = G.adjoint (U.1 x) (A.form x v) - R[U] x v := by
  have h := A.connection.potential_transform_form U x v
  rwa [GaugePotential.potential_connection] at h

/-- In the physics convention `a = −i A`, the additive shift is `+i (dU) U⁻¹`. The identity
  holds in the ambient matrices; `a` is Hermitian when the gauge group is unitary
  (`GaugePotential.isHermitian_neg_I_smul_form`). -/
lemma GaugePotential.neg_I_smul_smul_form (U : G.smoothLocalGaugeTransforms d)
    (A : G.GaugePotential d) (x v : SpaceTime d) :
    (-Complex.I) • ((U • A).form x v : Matrix κ κ ℂ) =
      ((U.1 x).1 : Matrix κ κ ℂ) * ((-Complex.I) • (A.form x v : Matrix κ κ ℂ)) *
        (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) + Complex.I • (R[U] x v : Matrix κ κ ℂ) := by
  rw [GaugePotential.smul_form, Submodule.coe_sub, adjoint_val, smul_sub, mul_smul_comm,
    smul_mul_assoc, neg_smul, neg_smul, sub_neg_eq_add]

/-- For a unitary gauge group the physics potential `a = −i A` is Hermitian, since `A` takes
  values in the anti-Hermitian generators. -/
lemma GaugePotential.isHermitian_neg_I_smul_form
    (hG : ∀ g ∈ G.toSubgroup, star (g : Matrix κ κ ℂ) * g = 1) (A : G.GaugePotential d)
    (x v : SpaceTime d) : ((-Complex.I) • (A.form x v : Matrix κ κ ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
    star_eq_neg_of_mem_lieAlgebra G hG (A.form x v).2]
  simp

noncomputable instance : MulAction (G.smoothLocalGaugeTransforms d) (G.GaugePotential d) where
  one_smul A := by
    apply GaugePotential.ext
    funext x
    apply LinearMap.ext
    intro v
    simp [GaugePotential.smul_form]
  mul_smul U V A := by
    apply GaugePotential.ext
    funext x
    apply LinearMap.ext
    intro v
    simp only [GaugePotential.smul_form, map_mul, rightLogDeriv_mul, Subgroup.coe_mul,
      ContinuousMap.mul_apply, adjoint_mul, sub_eq_add_neg, adjoint_add, adjoint_neg]
    abel

/-- Restriction to the identity section intertwines the gauge actions on connections and
  potentials. -/
@[simp]
lemma TrivialConnection.potential_transform (c : G.TrivialConnection d)
    (U : G.smoothLocalGaugeTransforms d) :
    (c.transform U).potential = U • c.potential :=
  congrArg (fun c' => (c'.transform U).potential) c.connection_potential.symm

/-- Transforming a connection by the identity gauge transformation leaves it unchanged. -/
@[simp]
lemma TrivialConnection.transform_one (c : G.TrivialConnection d) :
    c.transform 1 = c :=
  TrivialConnection.potentialEquiv.injective <| by simp

/-- Successive gauge transformations on a connection compose via group multiplication. -/
lemma TrivialConnection.transform_mul (c : G.TrivialConnection d)
    (U V : G.smoothLocalGaugeTransforms d) :
    c.transform (U * V) = (c.transform V).transform U :=
  TrivialConnection.potentialEquiv.injective <| by simp [mul_smul]

noncomputable instance : SMul (G.smoothLocalGaugeTransforms d) (G.TrivialConnection d) where
  smul U c := c.transform U

noncomputable instance : MulAction (G.smoothLocalGaugeTransforms d) (G.TrivialConnection d) where
  one_smul := TrivialConnection.transform_one
  mul_smul U V c := TrivialConnection.transform_mul c U V

/-- Restriction to the identity section is equivariant with respect to the gauge action. -/
@[simp]
lemma TrivialConnection.potential_smul (U : G.smoothLocalGaugeTransforms d)
    (c : G.TrivialConnection d) :
    (U • c).potential = U • c.potential :=
  c.potential_transform U

end GlobalGaugeGroup
