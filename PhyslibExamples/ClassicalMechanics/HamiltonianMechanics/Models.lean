/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.LiouvilleTheorem
import Mathlib

/-!
# Elementary Hamiltonian systems

## i. Overview

Hamilton's equations describe the evolution of a point in phase space. For a
system with one degree of freedom, the state is specified by the momentum $p$
and position $q$. We adopt the momentum-first convention $z = (p,q)$, as in
the canonical coordinates of the Hamiltonian mechanics library.

Given a Hamiltonian $H$, the equations of motion in this convention are

$$
\dot p = -\frac{\partial H}{\partial q},
\qquad
\dot q = \frac{\partial H}{\partial p}.
$$

The Hamiltonian vector field is therefore

$$
X_H(z) = J\nabla H(z), \qquad
J = \begin{pmatrix}0 & -1 \\ 1 & 0\end{pmatrix}.
$$

We consider three elementary Hamiltonians: a constant, a free particle of
unit mass, and a harmonic oscillator of unit mass and unit spring constant.
For the two nonconstant Hamiltonians, we compute the vector field, verify the
analytical solutions of Hamilton's equations, and apply Poincaré's and
Liouville's theorems.

These examples illustrate two geometrically different evolutions: a shear
of phase space and a rotation of phase space. Both preserve the symplectic
form and phase-space area.

## ii. Key results

* A constant Hamiltonian has a vanishing Hamiltonian vector field.
* The free particle has constant momentum and position linear in time.
* The harmonic oscillator has a restoring force proportional to the negative
  displacement, and its phase-space trajectories are circles in the chosen units.
* The spatial Jacobians of both exact flows are symplectic, by
  `ClassicalMechanics.symplectic_spatial_jacobian_of_hamiltonian_flow`.
* Both flows preserve the volume of measurable regions on which they are
  injective, by `ClassicalMechanics.hamiltonian_flow_measure_image`.

## iii. Table of contents

* A. Canonical coordinates
* B. Hamiltonians and their differentials
* C. Hamiltonian vector fields
* D. Exact time evolution
* E. Poincaré's theorem
* F. Liouville's theorem

## iv. References

The formal results used in these examples are developed in
`PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics`, in particular the
modules defining the Hamiltonian vector field, Poincaré's theorem and
Liouville's theorem.
-/

open ClassicalMechanics Matrix Module MeasureTheory

namespace HamiltonianExamples

/-!
## A. Canonical coordinates

Phase space is the two-dimensional real vector space with coordinates
indexed by `Unit ⊕ Unit`. The first summand labels the momentum coordinate,
the second the position coordinate. This is the one-degree-of-freedom case
of the library's general indexing of canonical momenta and positions.

The coordinate projections `p` and `q` are continuous linear maps from
phase space to the reals. The vectors `ep` and `eq` are the corresponding
canonical basis vectors; any state $z$ has the decomposition
$z = p(z)e_p + q(z)e_q$.
-/

abbrev Phase := (Unit ⊕ Unit) → ℝ
noncomputable def basis : Basis (Unit ⊕ Unit) ℝ Phase := Pi.basisFun ℝ _
noncomputable def p : Phase →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl ())
noncomputable def q : Phase →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inr ())
noncomputable def ep : Phase := basis (Sum.inl ())
noncomputable def eq : Phase := basis (Sum.inr ())

/-!
## B. Hamiltonians and their differentials

### B.1. Constant Hamiltonian

If $H(z) = c$ throughout phase space, then both partial derivatives of
$H$ vanish. Hamilton's equations reduce to $\dot p = \dot q = 0$, and
every initial state is an equilibrium. This is a first check that the
Hamiltonian vector field vanishes for a Hamiltonian with no dependence
on the canonical variables.
-/

example (c : ℝ) (z : Phase) :
    hamiltonianVectorField basis (fun _ => c) z = 0 := by
  simp [hamiltonianVectorField]

/-!
### B.2. Free particle and harmonic oscillator

The Hamiltonian of a free particle is its kinetic energy, $H = p^2/(2m)$.
For a harmonic oscillator centred at the origin, the potential energy
is $kq^2/2$, where $k$ is the spring constant. We set $m = 1$ in both
models and $k = 1$ for the oscillator, so that

$$
H_{\mathrm{free}}(p,q) = \tfrac12 p^2,
\qquad
H_{\mathrm{osc}}(p,q) = \tfrac12(p^2+q^2).
$$

The oscillator then has angular frequency $\omega = \sqrt{k/m} = 1$.
These choices of units simplify the expressions for the trajectories.
-/

noncomputable def freeParticleHamiltonian (z : Phase) : ℝ := p z * p z / 2
noncomputable def harmonicOscillatorHamiltonian (z : Phase) : ℝ := (p z * p z + q z * q z) / 2

/-!
### B.3. Differentials of the Hamiltonians

For an infinitesimal variation $\delta z = (\delta p,\delta q)$, the
differentials evaluated at $z = (p,q)$ are

$$
\begin{aligned}
\mathrm{d}H_{\mathrm{free}}(z)[\delta z] &= p\,\delta p, \\
\mathrm{d}H_{\mathrm{osc}}(z)[\delta z] &= p\,\delta p + q\,\delta q.
\end{aligned}
$$

The differential is linear in the variation, even though the Hamiltonian
is quadratic in the state. In Lean it is a continuous linear map,
represented by `p z • p` for the free particle and by
`p z • p + q z • q` for the oscillator. The product and sum rules for
Fréchet derivatives establish these expressions. Here `HasFDerivAt`
certifies the proposed derivative at a specified state.
-/

private lemma hasFDerivAt_freeParticleHamiltonian (z : Phase) :
    HasFDerivAt freeParticleHamiltonian (p z • p) z := by
  convert (p.hasFDerivAt.mul p.hasFDerivAt).mul_const
    (1 / 2 : ℝ) using 1
  · funext w
    unfold freeParticleHamiltonian
    simp only [Pi.mul_apply]
    ring
  · ext w
    simp
    ring

private lemma hasFDerivAt_harmonicOscillatorHamiltonian (z : Phase) :
    HasFDerivAt harmonicOscillatorHamiltonian
      (p z • p + q z • q) z := by
  convert ((p.hasFDerivAt.mul p.hasFDerivAt).add
    (q.hasFDerivAt.mul q.hasFDerivAt)).mul_const
    (1 / 2 : ℝ) using 1
  · funext w
    unfold harmonicOscillatorHamiltonian
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · ext w
    simp
    ring

/-!
## C. Hamiltonian vector fields

The differential of $H$ gives the partial derivatives needed in Hamilton's
equations. The coordinate theorem for `hamiltonianVectorField` converts
these derivatives into the components of the vector field, using the
canonical signs.

### C.1. Free particle

Substituting the free-particle differential into Hamilton's equations gives

$$
\dot p = 0, \qquad \dot q = p,
\qquad X_{H_{\mathrm{free}}}(p,q) = (0,p).
$$

The momentum is conserved because the Hamiltonian does not depend on
position. The position changes at a constant velocity equal to the
momentum in our units.
-/

private lemma freeX (z : Phase) :
    hamiltonianVectorField basis freeParticleHamiltonian z = p z • eq := by
  have h := hamiltonianVectorField_coordinates basis freeParticleHamiltonian z
  rw [(hasFDerivAt_freeParticleHamiltonian z).fderiv] at h
  funext i
  cases i with
  | inl i => cases i; simpa [basis, p, q, ep, eq, Pi.basisFun_apply] using congrFun h (Sum.inl ())
  | inr i => cases i; simpa [basis, p, q, ep, eq, Pi.basisFun_apply] using congrFun h (Sum.inr ())

/-!
### C.2. Harmonic oscillator

For the oscillator, Hamilton's equations instead give

$$
\dot p = -q, \qquad \dot q = p,
\qquad X_{H_{\mathrm{osc}}}(p,q) = (-q,p).
$$

The momentum derivative is the restoring force. In particular,
$\ddot q = -q$, the equation of motion of a unit-frequency harmonic
oscillator. The two components of this vector field are useful for
checking both signs in the momentum-first canonical convention.
-/

private lemma oscillatorX (z : Phase) :
    hamiltonianVectorField basis harmonicOscillatorHamiltonian z = -q z • ep + p z • eq := by
  have h := hamiltonianVectorField_coordinates basis harmonicOscillatorHamiltonian z
  rw [(hasFDerivAt_harmonicOscillatorHamiltonian z).fderiv] at h
  funext i
  cases i with
  | inl i => cases i; simpa [basis, p, q, ep, eq, Pi.basisFun_apply] using congrFun h (Sum.inl ())
  | inr i => cases i; simpa [basis, p, q, ep, eq, Pi.basisFun_apply] using congrFun h (Sum.inr ())

/-!
## D. Exact time evolution

### D.1. Analytical solutions

Let $F(t,z_0)$ denote the state at time $t$ for an initial state
$z_0 = (p_0,q_0)$ at time zero. At a fixed time, the map
$F_t : z_0 \mapsto F(t,z_0)$ describes the evolution of the whole phase
space, rather than that of a single trajectory.

For the free particle, integrating the equation for constant momentum gives

$$
F^{\mathrm{free}}_t(p_0,q_0) = (p_0, q_0 + t p_0).
$$

The transformation is a shear: points at different momenta have different
position displacements, while their momentum coordinates remain unchanged.

For the oscillator, the solution is

$$
F^{\mathrm{osc}}_t(p_0,q_0) =
(p_0\cos t - q_0\sin t,\ p_0\sin t + q_0\cos t).
$$

In the ordered $(p,q)$ plane, this is a rotation through angle $t$.
The squared radius $p^2+q^2$ is constant on each trajectory, corresponding
to conservation of the oscillator's energy.

We encode the solutions as functions of a pair consisting of time and
initial state. They are exact analytical flows, not discretised trajectories.
-/

noncomputable def freeFlow (x : ℝ × Phase) : Phase := x.2 + (x.1 * p x.2) • eq
noncomputable def oscillatorFlow (x : ℝ × Phase) : Phase :=
    Real.cos x.1 • x.2 + Real.sin x.1 • (-q x.2 • ep + p x.2 • eq)

/-!
### D.2. Initial conditions

Both solutions satisfy $F(0,z_0) = z_0$ for every initial state. In the
oscillator case this follows from $\cos 0 = 1$ and $\sin 0 = 0$.
-/

private lemma freeInit (z : Phase) : freeFlow (0,z) = z := by simp [freeFlow]
private lemma oscillatorInit (z : Phase) : oscillatorFlow (0,z) = z := by simp [oscillatorFlow]

/-!
### D.3. Verification of Hamilton's equations

A proposed solution must satisfy the differential equation throughout
its time domain as well as the initial condition. With the initial
state held fixed, we verify

$$
\frac{\mathrm{d}}{\mathrm{d}t}F(t,z_0) = X_H(F(t,z_0)).
$$

For the free particle, the derivative is $(0,p_0)$, which agrees with
the vector field at the evolved state because its momentum is $p_0$.

For the oscillator, differentiation gives

$$
\frac{\mathrm{d}}{\mathrm{d}t}F^{\mathrm{osc}}(t,z_0)
=
(-p_0\sin t - q_0\cos t,\ p_0\cos t - q_0\sin t).
$$

This is precisely $(-q(t),p(t))$. The Lean proofs use
`HasDerivAt` for a derivative with respect to scalar time, in contrast
to the Fréchet derivatives with respect to the phase-space coordinates
used above.
-/

private lemma freeODE (t : ℝ) (z : Phase) :
    HasDerivAt (fun v => freeFlow (v,z))
      (hamiltonianVectorField basis freeParticleHamiltonian
        (freeFlow (t,z))) t := by
  rw [freeX]
  convert (hasDerivAt_const t z).add
    (((hasDerivAt_id t).mul_const (p z)).smul_const eq) using 1
  · rfl
  · simp [freeFlow, p, eq, basis, Pi.basisFun_apply]

private lemma oscillatorODE (t : ℝ) (z : Phase) :
    HasDerivAt (fun v => oscillatorFlow (v,z))
      (hamiltonianVectorField basis harmonicOscillatorHamiltonian
        (oscillatorFlow (t,z))) t := by
  rw [oscillatorX]
  convert ((Real.hasDerivAt_cos t).smul_const z).add
    ((Real.hasDerivAt_sin t).smul_const
      (-q z • ep + p z • eq)) using 1
  · rfl
  · funext i
    cases i with
    | inl i =>
      cases i
      simp [oscillatorFlow, p, q, ep, eq, basis, Pi.basisFun_apply]
    | inr i =>
      cases i
      simp [oscillatorFlow, p, q, ep, eq, basis, Pi.basisFun_apply]
      ring

/-!
## E. Poincaré's theorem

The temporal derivative of a trajectory describes its velocity. A different
derivative, the spatial Jacobian $M(t,z_0) = D_{z_0} F(t,z_0)$, describes
how an infinitesimal perturbation of the initial state evolves.

The two analytical solutions above are linear in the initial state. Their
spatial Jacobians, written in the ordered basis $(e_p,e_q)$, are

$$
M_{\mathrm{free}}(t) =
\begin{pmatrix}1 & 0 \\ t & 1\end{pmatrix},
\qquad
M_{\mathrm{osc}}(t) =
\begin{pmatrix}\cos t & -\sin t \\ \sin t & \cos t\end{pmatrix}.
$$

Poincaré's theorem gives the symplectic condition

$$
M(t,z_0)^{\mathsf T} J M(t,z_0) = J.
$$

In this example it means that the oriented infinitesimal area in phase
space is preserved by the flow. More generally, in higher dimensional
phase space it is preservation of the symplectic form, a stronger
property than preservation of phase-space volume.

The variational equation underlying the general theorem is

$$
\dot M = J\,D^2 H(F(t,z_0))\,M, \qquad M(0,z_0) = I.
$$

It follows by differentiating Hamilton's equations with respect to the
initial state. Because the Hessian $D^2 H$ is symmetric and $J$ is
antisymmetric, the derivative of $M^{\mathsf T}JM$ vanishes. Its initial
value is $J$, which establishes the symplectic condition at all times.

The examples below obtain symplecticity from the general Poincaré theorem
rather than from direct multiplication of the two explicit Jacobian
matrices. To apply it, we take the time domain to be $\mathbb{R}$
(an open, preconnected set) and the initial time to be zero. The
Hamiltonians and flows are smooth, the initial conditions are given by
`freeInit` and `oscillatorInit`, and the equations of motion by
`freeODE` and `oscillatorODE`. The conclusion is membership of the
spatial Jacobian in `Matrix.symplecticGroup Unit ℝ`. Here
`fderiv ℝ (fun w => freeFlow (t,w)) z` differentiates the time map
with respect to its initial state at fixed time, and `LinearMap.toMatrix`
expresses the resulting linear map in the canonical basis. The
`fun_prop` tactic establishes the required differentiability conditions
from the explicit formulas.

The autonomous Hamiltonians in these examples are passed to the theorem as
functions of time and state that are constant in time.
-/

example (t : ℝ) (z : Phase) :
    LinearMap.toMatrix basis basis (fderiv ℝ (fun w => freeFlow (t,w)) z).toLinearMap ∈
      Matrix.symplecticGroup Unit ℝ := by
  apply symplectic_spatial_jacobian_of_hamiltonian_flow basis
    (H := fun _ => freeParticleHamiltonian) (F := freeFlow) (s := Set.univ) (t₀ := 0)
  · exact isOpen_univ
  · exact isPreconnected_univ
  · intro u hu; unfold freeParticleHamiltonian; fun_prop
  · unfold freeFlow; fun_prop
  · simp
  · exact freeInit
  · intro u hu z; exact freeODE u z
  · simp

example (t : ℝ) (z : Phase) :
    LinearMap.toMatrix basis basis (fderiv ℝ (fun w => oscillatorFlow (t,w)) z).toLinearMap ∈
      Matrix.symplecticGroup Unit ℝ := by
  apply symplectic_spatial_jacobian_of_hamiltonian_flow basis
    (H := fun _ => harmonicOscillatorHamiltonian) (F := oscillatorFlow) (s := Set.univ) (t₀ := 0)
  · exact isOpen_univ
  · exact isPreconnected_univ
  · intro u hu; unfold harmonicOscillatorHamiltonian; fun_prop
  · unfold oscillatorFlow; fun_prop
  · simp
  · exact oscillatorInit
  · intro u hu z; exact oscillatorODE u z
  · simp

/-!
## F. Liouville's theorem

### F.1. Phase-space volume

Liouville's theorem states that a Hamiltonian flow preserves phase-space
volume. If $A$ is a measurable region of the initial phase space,
its volume in canonical coordinates is

$$
\mu(A) = \int_A \mathrm{d}p\,\mathrm{d}q.
$$

Let $F_t(A)$ be the region obtained by evolving every point of $A$ for
time $t$. In Lean this image is expressed by
`(fun z => freeFlow (t,z)) '' A` for the free particle, and analogously
for the oscillator. The theorem gives

$$
\mu(F_t(A)) = \mu(A).
$$

For an injective smooth flow map, the change-of-variables formula relates
this statement to the determinant of the spatial Jacobian:

$$
\mu(F_t(A)) =
\int_A \left|\det D_{z_0}F(t,z_0)\right|\,\mathrm{d}p_0\,\mathrm{d}q_0.
$$

Indeed, the free-particle shear has determinant $1$, and the oscillator
rotation has determinant $\cos^2 t + \sin^2 t = 1$. The two evolutions
can change the shape or orientation of a region, but not its area.
The symplecticity result provides the underlying general reason for
this preservation.

### F.2. Application to the free particle and the harmonic oscillator

The two following examples use `hamiltonian_flow_measure_image` with
the same Hamiltonians, flows, smoothness and evolution equations used for
Poincaré's theorem. We additionally provide the measurability of $A$ and
injectivity of the time map on $A$.

For both explicit solutions the inverse time map is $F_{-t}$: the free
particle's displacement is reversed by changing the sign of time, and
the oscillator's rotation is undone by rotating through angle $-t$.
Consequently, both maps are globally injective. The examples take
injectivity on $A$ as the hypothesis `hinj`.

Volume preservation is the property that allows the phase-space volume
measure to be used as an invariant measure under Hamiltonian evolution.
This need not be a probability measure: the volume of the entire
unbounded phase space is infinite.
In statistical mechanics, for example, for an integrable observable
$g$, invariance yields the identity

$$
\int g(F_t(z))\,\mathrm{d}\mu(z) =
\int g(z)\,\mathrm{d}\mu(z)
$$

over the entire phase space. Such identities are the starting point for
relating ensemble averages and dynamical correlation functions.
-/

example (t : ℝ) (A : Set Phase) (hA : MeasurableSet A)
    (hinj : Set.InjOn (fun z => freeFlow (t,z)) A) :
    volume ((fun z => freeFlow (t,z)) '' A) = volume A := by
  apply hamiltonian_flow_measure_image basis (H := fun _ => freeParticleHamiltonian)
    (F := freeFlow) (s := Set.univ) (t₀ := 0)
  · exact isOpen_univ
  · exact isPreconnected_univ
  · intro u hu; unfold freeParticleHamiltonian; fun_prop
  · unfold freeFlow; fun_prop
  · simp
  · exact freeInit
  · intro u hu z; exact freeODE u z
  · simp
  · exact hA
  · exact hinj

example (t : ℝ) (A : Set Phase) (hA : MeasurableSet A)
    (hinj : Set.InjOn (fun z => oscillatorFlow (t,z)) A) :
    volume ((fun z => oscillatorFlow (t,z)) '' A) = volume A := by
  apply hamiltonian_flow_measure_image basis (H := fun _ => harmonicOscillatorHamiltonian)
    (F := oscillatorFlow) (s := Set.univ) (t₀ := 0)
  · exact isOpen_univ
  · exact isPreconnected_univ
  · intro u hu; unfold harmonicOscillatorHamiltonian; fun_prop
  · unfold oscillatorFlow; fun_prop
  · simp
  · exact oscillatorInit
  · intro u hu z; exact oscillatorODE u z
  · simp
  · exact hA
  · exact hinj

/-!
### F.3. Identity flow

The constant Hamiltonian considered in B.1 leaves every state unchanged.
The corresponding identity map sends any set $A$ to itself; equality of
its volume is a direct consequence of equality of sets.
-/

example (A : Set Phase) : volume (id '' A) = volume A := by simp

end HamiltonianExamples
