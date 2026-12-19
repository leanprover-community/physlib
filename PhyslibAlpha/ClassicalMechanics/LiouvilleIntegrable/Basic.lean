/-
Copyright (c) 2026 Rithwik Ranganathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rithwik Ranganathan
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.Basic
public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-!

# Liouville integrable systems

Liouville integrability on an open dense domain and conservation along Hamiltonian trajectories.

## i. Overview

A Hamiltonian system on a `2d`-dimensional phase space is *Liouville integrable* when it carries
`d` conserved quantities, one per degree of freedom, that are

- smooth,
- pairwise Poisson-commuting ("in involution"), and
- functionally independent, i.e. their phase-space gradients are linearly independent.

Functional independence need not hold at every point of phase space: the
gradient of the Hamiltonian of the harmonic oscillator vanishes at the equilibrium, and the Kepler
Hamiltonian is singular at the origin of position space. The definition therefore asks for the
conditions on an open *domain* `U` of phase space, which must be dense so that the conditions hold
generically. Without density the empty domain would make every Hamiltonian integrable.

The first integrals give local transverse coordinates on the regular domain. Their
Hamiltonian velocities form a basis of the common kernel of the differentials. Compact
connected components of joint levels trap every Hamiltonian trajectory meeting them.
The invariant torus and its linear motion are constructed in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus`.
The Liouville–Arnold theorem, including canonical coordinates on a neighbourhood of
the component, is proved in `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.ActionAngle`.

With one degree of freedom the conditions collapse: the Hamiltonian is the only conserved quantity,
involution is automatic, and independence says only that the gradient of the Hamiltonian does not
vanish. `LiouvilleIntegrableOn.oneDegreeOfFreedom` records this, and is how the harmonic oscillator
and the simple pendulum are shown to be integrable.

Following the convention of `poissonBracket`, a phase-space function `f : X → X → ℝ` is read as
`f p q` for a momentum `p` and a position `q`. Since PhysLib has no existing precedent for a
`FiniteDimensional`/`Module.finrank` hypothesis on an abstract phase space, position space is fixed
concretely as `EuclideanSpace ℝ (Fin d)` for an explicit `d : ℕ`, matching the indexing convention
already used for e.g. `RigidBody (d : ℕ)`.

## ii. Key results

- `LiouvilleIntegrableOn` : the structure of a Liouville integrable system for a Hamiltonian `H`
  on an open dense domain `U` of phase space.
- `HamiltonianSystem.LiouvilleIntegrabilityData` : an autonomous coordinate Hamiltonian and its
  integrability data, related to a Hamiltonian system on a coordinate domain.
- `HamiltonianSystem.IsLiouvilleIntegrableOn` : coordinate integrability for a Hamiltonian system,
  including agreement with an autonomous Hamiltonian on the integrability domain.
- `LiouvilleIntegrableOn.deriv_comp_eq_zero` : each conserved quantity has zero time derivative
  along a solution of Hamilton's equations for `H` which stays in `U`.
- `LiouvilleIntegrableOn.oneDegreeOfFreedom` : a system with one degree of freedom is Liouville
  integrable wherever its Hamiltonian is smooth with non-vanishing gradient.
- `LiouvilleIntegrableOn.mem_compact_component` : invariance of a compact regular component.
- `LiouvilleIntegrableOn.span_velocity_eq_levelKernel` : the Hamiltonian frame spans the kernel.
- `LiouvilleIntegrableOn.exists_levelChart` : local product coordinates near a regular point.

## iii. Table of contents

- A. The definition of Liouville integrability
  - A.1. Integrability of Hamiltonian systems
- B. Conservation along the flow
- C. Systems with one degree of freedom
- D. Invariance of compact regular components
- E. The Hamiltonian frame of a regular level
- F. Regularity and local coordinates for the joint levels

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10.
-/

@[expose] public section

namespace ClassicalMechanics

open Time
open scoped ContDiff Manifold

/-!

## A. The definition of Liouville integrability

-/

/-- A Liouville integrable system for a Hamiltonian `H` on an open dense domain `U` of the
`2d`-dimensional phase space `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`, whose points
are read as `(p, q)`: `d` smooth conserved quantities, one per degree of freedom, that are pairwise
in involution and functionally independent at every point of `U`. -/
structure LiouvilleIntegrableOn {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- The domain on which the system is integrable is open. -/
  isOpen : IsOpen U
  /-- The domain on which the system is integrable is dense, i.e. integrability holds
  generically. -/
  dense : Dense U
  /-- The `d` conserved quantities, one per degree of freedom. -/
  f : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The conserved quantities are smooth on `U`. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) U
  /-- The Hamiltonian itself is one of the conserved quantities. -/
  exists_hamiltonian : ∃ i, f i = H
  /-- The conserved quantities pairwise Poisson-commute on `U`, i.e. are in involution. -/
  involutive : ∀ i j, ∀ x ∈ U, poissonBracket (f i) (f j) x.1 x.2 = 0
  /-- The conserved quantities are functionally independent on `U`: their phase-space gradients
  (the `p`- and `q`-partials together) are linearly independent. -/
  independent : ∀ x ∈ U, LinearIndependent ℝ
    (fun i => (gradient (fun p' => f i p' x.2) x.1, gradient (fun q' => f i x.1 q') x.2))

/-!
### A.1. Integrability of Hamiltonian systems
-/

/-- An autonomous coordinate Hamiltonian and its Liouville integrability data, related to a
Hamiltonian system on a coordinate domain. -/
structure HamiltonianSystem.LiouvilleIntegrabilityData {d : ℕ}
    (S : HamiltonianSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⟨EuclideanSpace ℝ (Fin d)⟩)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) where
  /-- The autonomous Hamiltonian in momentum-position coordinates. -/
  coordinateHamiltonian : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The system agrees with the coordinate Hamiltonian on the domain at every time. -/
  hamiltonian_eq : ∀ t p q, (p, q) ∈ U →
    S.hamiltonian (t, PhaseSpace.ofInnerProductSpace p q) = coordinateHamiltonian p q
  /-- Coordinate states in the integrability domain belong to the system's domain. -/
  domain_subset : ∀ p q, (p, q) ∈ U → PhaseSpace.ofInnerProductSpace p q ∈ S.domain
  /-- The coordinate Hamiltonian has the Liouville integrability data. -/
  integrable : LiouvilleIntegrableOn U coordinateHamiltonian

/-- A Hamiltonian system is Liouville integrable on a coordinate domain when that domain lies
inside the system's domain and, for every time, the system agrees there with an autonomous
coordinate Hamiltonian satisfying the Liouville integrability conditions. -/
def HamiltonianSystem.IsLiouvilleIntegrableOn {d : ℕ}
    (S : HamiltonianSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ⟨EuclideanSpace ℝ (Fin d)⟩)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  Nonempty (S.LiouvilleIntegrabilityData U)

/-!

## B. Conservation along the flow

-/

/-- Each conserved quantity of a Liouville integrable system has zero time derivative along a
solution of Hamilton's equations for `H` which lies in the domain `U` at time `t`. -/
lemma LiouvilleIntegrableOn.deriv_comp_eq_zero {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (LI : LiouvilleIntegrableOn U H)
    (p q : Time → EuclideanSpace ℝ (Fin d)) (t : Time) (i : Fin d)
    (heq : hamiltonEqOp (fun _ => H) p q = 0)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) (hU : (p t, q t) ∈ U) :
    ∂ₜ (fun t => LI.f i (p t) (q t)) t = 0 := by
  obtain ⟨i₀, hi₀⟩ := LI.exists_hamiltonian
  have hf : DifferentiableAt ℝ (Function.uncurry (LI.f i)) (p t, q t) :=
    ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hU)).differentiableAt (by simp)
  have hderiv := deriv_comp_eq_poissonBracket (fun _ => H) p q (LI.f i) t heq hp hq hf
  have hinv := LI.involutive i i₀ (p t, q t) hU
  rw [hi₀] at hinv
  rw [hderiv]
  exact hinv

/-!

## C. Systems with one degree of freedom

-/

/-- A Hamiltonian system with one degree of freedom is Liouville integrable, with the Hamiltonian as
its single conserved quantity, on any open dense domain on which the Hamiltonian is smooth and has
non-vanishing phase-space gradient. -/
def LiouvilleIntegrableOn.oneDegreeOfFreedom
    {U : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hU : IsOpen U) (hdense : Dense U) (hH : ContDiffOn ℝ ∞ (Function.uncurry H) U)
    (hgrad : ∀ x ∈ U,
      (gradient (fun p' => H p' x.2) x.1, gradient (fun q' => H x.1 q') x.2) ≠ 0) :
    LiouvilleIntegrableOn U H where
  isOpen := hU
  dense := hdense
  f := fun _ => H
  contDiffOn := fun _ => hH
  exists_hamiltonian := ⟨0, rfl⟩
  involutive := fun _ _ _ _ => poissonBracket_self _ _ _
  independent := fun x hx => linearIndependent_unique_iff.mpr (hgrad x hx)

/-!

## D. Invariance of compact regular components

-/

namespace LiouvilleIntegrableOn

variable {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
  {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (LI : LiouvilleIntegrableOn U H)

/-- The common level set of the first integrals inside the regular domain. -/
def jointLevel (c : Fin d → ℝ) :=
  {x ∈ U | ∀ i, LI.f i x.1 x.2 = c i}

variable {p q : Time → EuclideanSpace ℝ (Fin d)}

/-- On a connected open time domain, the trajectory stays in a single joint level. -/
lemma mem_jointLevel {S : Set Time} (hS : IsOpen S) (hconn : IsPreconnected S)
    (heq : hamiltonEqOp (fun _ => H) p q = 0)
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (hU : ∀ t ∈ S, (p t, q t) ∈ U) {c : Fin d → ℝ}
    {t₀ : Time} (ht₀ : t₀ ∈ S) (hx : (p t₀, q t₀) ∈ LI.jointLevel c)
    {t : Time} (ht : t ∈ S) : (p t, q t) ∈ LI.jointLevel c := by
  refine ⟨hU t ht, fun i => ?_⟩
  have hf : DifferentiableOn ℝ (fun s => LI.f i (p s) (q s)) S := by
    intro s hs
    have hd := ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds (hU s hs))).differentiableAt
      (by simp)
    exact (hd.comp s ((hp s).prodMk (hq s))).differentiableWithinAt
  exact (Time.eq_of_deriv_eq_zero_on hS hconn hf (fun s hs =>
    LI.deriv_comp_eq_zero p q s i heq (hp s) (hq s) (hU s hs)) ht ht₀).trans (hx.2 i)

/-- A trajectory starting on a compact component of a regular joint level cannot leave it.
In particular, no assumption that the trajectory stays in the regular domain is needed. -/
lemma mem_compact_component {c : Fin d → ℝ} {x}
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (heq : hamiltonEqOp (fun _ => H) p q = 0)
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    {t₀ : Time} (hx : (p t₀, q t₀) ∈ connectedComponentIn (LI.jointLevel c) x)
    (t : Time) : (p t, q t) ∈ connectedComponentIn (LI.jointLevel c) x := by
  let γ := fun s => (p s, q s)
  have hγ : Continuous γ := hp.continuous.prodMk hq.continuous
  let K := connectedComponentIn (LI.jointLevel c) x
  have ho : IsOpen (γ ⁻¹' K) := by
    refine isOpen_iff_forall_mem_open.mpr fun s hs => ?_
    have hlevel : γ s ∈ LI.jointLevel c := connectedComponentIn_subset _ _ hs
    let V := connectedComponentIn (γ ⁻¹' U) s
    have hsV : s ∈ V := mem_connectedComponentIn hlevel.1
    have hV : IsOpen V := (LI.isOpen.preimage hγ).connectedComponentIn
    have hconn : IsPreconnected V := isPreconnected_connectedComponentIn
    refine ⟨V, ?_, hV, hsV⟩
    have hsub : γ '' V ⊆ LI.jointLevel c := by
      rintro _ ⟨r, hr, rfl⟩
      exact LI.mem_jointLevel hV hconn heq hp hq
        (fun _ hu => connectedComponentIn_subset (γ ⁻¹' U) s hu) hsV hlevel hr
    intro r hr
    change γ r ∈ connectedComponentIn (LI.jointLevel c) x
    rw [connectedComponentIn_eq (show γ s ∈ connectedComponentIn (LI.jointLevel c) x from hs)]
    exact (hconn.image γ hγ.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem γ hsV) hsub (Set.mem_image_of_mem γ hr)
  have hcl : IsClopen (γ ⁻¹' K) := ⟨hc.isClosed.preimage hγ, ho⟩
  change t ∈ γ ⁻¹' K
  rw [hcl.eq_univ ⟨t₀, hx⟩]
  exact Set.mem_univ _

end LiouvilleIntegrableOn

/-!

## E. The Hamiltonian frame of a regular level

-/

namespace LiouvilleIntegrableOn

open InnerProductSpace Module

local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}
variable {U : Set (Coord(d) × Coord(d))} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H)

/-- The velocity generated by integral `i`, in momentum-position order. -/
noncomputable def velocity (x : Coord(d) × Coord(d)) (i : Fin d) : Coord(d) × Coord(d) :=
  (-gradient (LI.f i x.1) x.2, gradient (fun p => LI.f i p x.2) x.1)

/-- The common kernel of the differentials of the first integrals. -/
noncomputable def levelKernel (x : Coord(d) × Coord(d)) : Submodule ℝ (Coord(d) × Coord(d)) :=
  ⨅ i, LinearMap.ker (fderiv ℝ (Function.uncurry (LI.f i)) x).toLinearMap

variable {x : Coord(d) × Coord(d)}

/-- Rotating all gradients by the canonical symplectic matrix preserves independence. -/
lemma independent_velocity (hx : x ∈ U) : LinearIndependent ℝ (LI.velocity x) := by
  let J : (Coord(d) × Coord(d)) ≃ₗ[ℝ] (Coord(d) × Coord(d)) :=
    (LinearEquiv.prodComm ℝ Coord(d) Coord(d)).trans
      ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ Coord(d)))
  exact (LI.independent x hx).map' J.toLinearMap (LinearMap.ker_eq_bot.mpr J.injective)

/-- Involution makes each Hamiltonian velocity tangent to every level constraint. -/
lemma velocity_mem_levelKernel (hx : x ∈ U) (i : Fin d) :
    LI.velocity x i ∈ LI.levelKernel x := by
  refine (Submodule.mem_iInf _).mpr fun j => ?_
  have hf := ((LI.contDiffOn j).contDiffAt (LI.isOpen.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (Function.uncurry (LI.f j)) x (LI.velocity x i) = 0
  refine (fderiv_uncurry (LI.f j) x (LI.velocity x i) hf).trans ?_
  simp only [velocity, ← inner_gradient_left, inner_neg_right, neg_add_eq_sub]
  exact LI.involutive j i x hx

/-- A vector tangent to all constraints and in the span of their gradients must vanish. -/
lemma gradients_disjoint_levelKernel (hx : x ∈ U) :
    Disjoint (Submodule.span ℝ (Set.range fun i =>
      (gradient (fun p => LI.f i p x.2) x.1, gradient (LI.f i x.1) x.2))) (LI.levelKernel x) := by
  refine Submodule.disjoint_def.mpr fun v hv hker => ?_
  have horth : ∀ w ∈ Submodule.span ℝ (Set.range fun i =>
      (gradient (fun p => LI.f i p x.2) x.1, gradient (LI.f i x.1) x.2)),
      ⟪w.1, v.1⟫_ℝ + ⟪w.2, v.2⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have hi : fderiv ℝ (Function.uncurry (LI.f i)) x v = 0 :=
        (Submodule.mem_iInf _).mp hker i
      have hf := ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).differentiableAt (by simp)
      replace hi := (fderiv_uncurry (LI.f i) x v hf).symm.trans hi
      rw [← inner_gradient_left, ← inner_gradient_left] at hi
      exact hi
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      exact (add_add_add_comm _ _ _ _).trans (by rw [ha, hb, add_zero])
    | smul r a _ ha =>
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, ← mul_add, ha, mul_zero]
  have h := horth v hv
  have h₁ : 0 ≤ ⟪v.1, v.1⟫_ℝ := real_inner_self_nonneg
  have h₂ : 0 ≤ ⟪v.2, v.2⟫_ℝ := real_inner_self_nonneg
  exact Prod.ext (inner_self_eq_zero.mp (show ⟪v.1, v.1⟫_ℝ = 0 by linarith))
    (inner_self_eq_zero.mp (show ⟪v.2, v.2⟫_ℝ = 0 by linarith))

/-- The Hamiltonian velocities span exactly the infinitesimal variations preserving
all first integrals at a regular point. -/
lemma span_velocity_eq_levelKernel (hx : x ∈ U) :
    Submodule.span ℝ (Set.range (LI.velocity x)) = LI.levelKernel x := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (LI.velocity_mem_levelKernel hx))
  · have h := Submodule.finrank_add_finrank_le_of_disjoint (LI.gradients_disjoint_levelKernel hx)
    rw [finrank_span_eq_card (LI.independent x hx), finrank_prod, finrank_euclideanSpace] at h
    rw [finrank_span_eq_card (LI.independent_velocity hx)]
    omega

/-!

## F. Regularity and local coordinates for the joint levels

-/

/-- The map collecting the values of all first integrals. -/
def integralMap (z : Coord(d) × Coord(d)) (i : Fin d) : ℝ := LI.f i z.1 z.2

/-- The differential of the map of first integrals. -/
noncomputable def integralDifferential (z : Coord(d) × Coord(d)) :
    (Coord(d) × Coord(d)) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => fderiv ℝ (Function.uncurry (LI.f i)) z

lemma hasStrictFDerivAt_integralMap (hx : x ∈ U) :
    HasStrictFDerivAt LI.integralMap (LI.integralDifferential x) x :=
  (hasStrictFDerivAt_pi (φ := fun i => Function.uncurry (LI.f i))).mpr fun i =>
    ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).hasStrictFDerivAt_fderiv (by simp)

lemma ker_integralDifferential (z : Coord(d) × Coord(d)) :
    (LI.integralDifferential z).ker = LI.levelKernel z := by
  ext v
  rw [LinearMap.mem_ker, funext_iff, levelKernel, Submodule.mem_iInf]
  rfl

/-- Regular joint levels have exactly one tangent direction per degree of freedom. -/
lemma finrank_ker_integralDifferential (hx : x ∈ U) :
    finrank ℝ (LI.integralDifferential x).ker = d := by
  rw [LI.ker_integralDifferential, ← LI.span_velocity_eq_levelKernel hx,
    finrank_span_eq_card (LI.independent_velocity hx), Fintype.card_fin]

/-- The first integrals give a submersion on the regular domain. -/
lemma range_integralDifferential (hx : x ∈ U) :
    (LI.integralDifferential x).range = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := (LI.integralDifferential x).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (LI.integralDifferential x).range +
    finrank ℝ (LI.integralDifferential x).ker = _ at h
  rw [LI.finrank_ker_integralDifferential hx, finrank_prod, finrank_euclideanSpace,
    Fintype.card_fin] at h
  rw [finrank_pi, Fintype.card_fin]
  omega

/-- Local product coordinates centred at a regular point, with the first integrals as
the transverse coordinates. The second coordinate ranges in their common tangent space. -/
lemma exists_levelChart (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph (Coord(d) × Coord(d))
      ((Fin d → ℝ) × (LI.integralDifferential x).ker),
      x ∈ e.source ∧ e x = (LI.integralMap x, 0) ∧ ∀ z, (e z).1 = LI.integralMap z := by
  have hf := LI.hasStrictFDerivAt_integralMap hx
  have hr := LI.range_integralDifferential hx
  exact ⟨hf.implicitToOpenPartialHomeomorph _ _ hr,
    hf.mem_implicitToOpenPartialHomeomorph_source hr,
    hf.implicitToOpenPartialHomeomorph_self hr, hf.implicitToOpenPartialHomeomorph_fst hr⟩

end LiouvilleIntegrableOn

end ClassicalMechanics
