/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Newtonian.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CovariantDerivative.LeviCivita

/-!

# Newton's law and the Lagrange–d'Alembert principle

Newton's law under a force is the Lagrange–d'Alembert equation of the kinetic energy.

## i. Overview

The kinetic energy `T(v) = ½⟨v, v⟩` of the mass metric is a regular Lagrangian. Its momentum is the
covector `⟨v, ·⟩` and its fibre Hessian is the mass metric.

A trajectory is a motion under a force field `F` in the sense of Newton exactly when it is a motion
of the kinetic energy under `F` in the sense of Lagrange–d'Alembert. In the chart at the current
position, with metric components `G` and Christoffel symbols `Γ` of the Levi-Civita connection read
as the bilinear map `(v, w) ↦ Γ(v, w)`, both read the
same equation `G(c̈ + Γ(ċ, ċ), ·) = F`. On the Lagrangian side it comes from metric compatibility
`DG(u)(v, w) = G(Γ(v, u), w) + G(v, Γ(w, u))` and the symmetry of `Γ`. A force `-dV` of a potential
`V` gives the motions of the Lagrangian `T - V`.

## ii. Key results

- `Lagrangian.kineticEnergy` : The kinetic energy `½⟨v, v⟩` of the mass metric.
- `Lagrangian.isRegular_kineticEnergy` : The kinetic energy is a regular Lagrangian.
- `ForceField.isMotion_iff_isMotionWithForce` : Newton's law is the Lagrange–d'Alembert equation of
  the kinetic energy.
- `ForceField.isMotion_ofPotential_iff` : Under the force of a potential `V` the motions in the
  sense of Newton are the motions of the Lagrangian `T - V`.

## iii. Table of contents

- A. The kinetic energy
- B. Newton's law in a chart
- C. Newton's law is the Lagrange–d'Alembert equation

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.7
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  sections 7.7 and 7.8 [ref: MarsdenRatiu1999].

-/

@[expose] public section

noncomputable section

open Bundle Set Filter Manifold ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

namespace Lagrangian

/-!

## A. The kinetic energy

-/

variable (I Q) in
/-- The kinetic energy `T(v) = ½⟨v, v⟩` of the mass metric, as a Lagrangian. -/
def kineticEnergy : Lagrangian I Q :=
  ⟨fun v ↦ 2⁻¹ * inner ℝ v.2 v.2,
    (contDiff_const.mul contDiff_id).contMDiff.comp
      (ContMDiff.inner_bundle (v := fun v : TangentBundle I Q ↦ v.2) contMDiff_id contMDiff_id)⟩

omit [FiniteDimensional ℝ E] in
/-- The kinetic energy of a state of motion is half the squared length of its velocity. -/
@[simp]
lemma kineticEnergy_apply (v : TangentBundle I Q) :
    kineticEnergy I Q v = 2⁻¹ * inner ℝ v.2 v.2 := rfl

omit [FiniteDimensional ℝ E] in
/-- The momentum of the kinetic energy is the covector `⟨v, ·⟩` of the velocity. -/
lemma legendre_kineticEnergy_snd_apply (v : TangentBundle I Q) (w : TangentSpace I v.proj) :
    ((kineticEnergy I Q).legendre v).2 w = inner ℝ v.2 w := by
  rw [legendre_snd]
  -- On the fibre over `v.proj` the kinetic energy is the quadratic form of the mass metric.
  set B : E →L[ℝ] E →L[ℝ] ℝ := ContMDiffNondegenerateMetric.ofRiemannianBundle I Q v.proj
  have h : (fun u : E ↦ kineticEnergy I Q (TotalSpace.mk' E v.proj u)) = fun u ↦ 2⁻¹ * B u u :=
    funext fun u ↦ by
      rw [kineticEnergy_apply]
      exact congrArg _ (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q v.proj u u).symm
  rw [h, ((B.hasFDerivAt_apply_self v.2).const_mul 2⁻¹).fderiv]
  change 2⁻¹ * (B w v.2 + B v.2 w) = _
  have h₁ : B w v.2 = inner ℝ w v.2 :=
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q v.proj w v.2
  have h₂ : B v.2 w = inner ℝ v.2 w :=
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q v.proj v.2 w
  linear_combination 2⁻¹ * h₁ + 2⁻¹ * h₂ + 2⁻¹ * real_inner_comm v.2 w

omit [FiniteDimensional ℝ E] in
/-- The fibre Hessian of the kinetic energy is the mass metric. -/
lemma fiberHessian_kineticEnergy_apply (v : TangentBundle I Q) (u w : TangentSpace I v.proj) :
    (kineticEnergy I Q).fiberHessian v u w = inner ℝ u w := by
  -- Along the fibre the momentum is the linear map `u ↦ ⟨u, ·⟩`.
  set B : E →L[ℝ] E →L[ℝ] ℝ := ContMDiffNondegenerateMetric.ofRiemannianBundle I Q v.proj
  have h : fderiv ℝ (fun u : E ↦ kineticEnergy I Q (TotalSpace.mk' E v.proj u)) = B :=
    funext fun u ↦ ContinuousLinearMap.ext fun w ↦
      (legendre_kineticEnergy_snd_apply (TotalSpace.mk' E v.proj u) w).trans
        (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q v.proj u w).symm
  have hB : fderiv ℝ B (v.2 : E) = B := B.fderiv
  rw [fiberHessian_eq_fderiv_fderiv, h]
  exact (DFunLike.congr_fun (DFunLike.congr_fun hB u) w).trans
    (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q v.proj u w)

/-- The kinetic energy is a regular Lagrangian: its fibre Hessian, the mass metric, is positive
definite. -/
lemma isRegular_kineticEnergy : (kineticEnergy I Q).IsRegular := fun v ↦
  ContinuousLinearMap.isInvertible_of_pos fun u hu ↦ by
    rw [fiberHessian_kineticEnergy_apply]
    exact real_inner_self_pos.2 hu

end Lagrangian

/-!

## B. Newton's law in a chart

-/

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
/-- The position part of the rate of change of the state of motion of a curve is its velocity. -/
lemma fst_eq_of_hasMFDerivAt_state {c : ℝ → Q} {s : ℝ}
    {X : TangentSpace I.tangent (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent
      (fun τ ↦ (⟨c τ, mfderiv 𝓘(ℝ, ℝ) I c τ (1 : ℝ)⟩ : TangentBundle I Q)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    X.1 = mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) := by
  have hπ : MDifferentiableAt I.tangent I (π E (TangentSpace I))
      (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q) :=
    (contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero
  have h := congrArg (fun φ ↦ φ (1 : ℝ)) (mfderiv_comp s hπ hc.mdifferentiableAt)
  rw [hc.mfderiv, Bundle.mfderiv_proj] at h
  have h₁ : ((ContinuousLinearMap.fst ℝ E E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) (1 : ℝ) = X.1 :=
    congrArg Prod.fst (one_smul ℝ X)
  exact (h.trans h₁).symm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
/-- The velocity part of the rate of change of the state of motion of a curve is the derivative of
the velocity read in the trivialization at the current point. -/
lemma hasDerivAt_sectionCoord_of_hasMFDerivAt_state {c : ℝ → Q} {s : ℝ}
    {X : TangentSpace I.tangent (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent
      (fun τ ↦ (⟨c τ, mfderiv 𝓘(ℝ, ℝ) I c τ (1 : ℝ)⟩ : TangentBundle I Q)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    HasDerivAt (sectionCoord ℝ (F := E) c (curveVelocityWithin I c univ) (c s)) X.2 s := by
  have hchart := hasDerivAt_extChartAt_comp_curve hc
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c s :=
    ((contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero).comp s hc.mdifferentiableAt
  -- Near `s` the curve stays in the base set of the trivialization at `c s`, where the tangent
  -- chart reads velocities through that trivialization.
  have hbase : ∀ᶠ τ in 𝓝 s, c τ ∈ (trivializationAt E (TangentSpace I) (c s)).baseSet :=
    hcd.continuousAt.eventually ((trivializationAt E (TangentSpace I) (c s)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (c s)))
  refine (hasFDerivAt_snd.comp_hasDerivAt s hchart).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with τ hτ
  rw [sectionCoord, curveVelocityWithin, mfderivWithin_univ,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hτ, FiberBundle.extChartAt]
  simp
namespace Lagrangian

omit [FiniteDimensional ℝ E] in
/-- The kinetic energy read in the tangent-bundle chart at `v` is the quadratic form `½ G(q)(u, u)`
of the chart metric `G` at the position of `v`. -/
lemma kineticEnergy_extChartAt_symm (v : TangentBundle I Q) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent v).target) :
    kineticEnergy I Q ((extChartAt I.tangent v).symm y) =
      2⁻¹ * (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj
        y.1 y.2 y.2 := by
  set w := (extChartAt I.tangent v).symm y
  obtain ⟨hb, h2⟩ := extChartAt_tangent_symm_mem_baseSet_and_snd v hy
  have hsrc : w.proj ∈ (extChartAt I v.proj).source := by
    rw [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I)]
    exact hb
  -- The chart reads the position of `w` in the chart at `v.proj` and its velocity in the
  -- trivialization there.
  have h1 : extChartAt I v.proj w.proj = y.1 := by
    have hfst : (extChartAt I.tangent v w).1 = extChartAt I v.proj w.proj := by
      rw [FiberBundle.extChartAt]
      simp
    rw [← hfst]
    exact congrArg Prod.fst ((extChartAt I.tangent v).right_inv hy)
  have hw2 : w.2 = (trivializationAt E (TangentSpace I) v.proj).symm w.proj y.2 := by
    rw [← h2]
    exact ((trivializationAt E (TangentSpace I) v.proj).symm_apply_apply_mk hb w.2).symm
  rw [kineticEnergy_apply, ← h1,
    ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hsrc,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, ← hw2]

variable [I.Boundaryless]

/-- The Lagrange–d'Alembert equation of the kinetic energy in the chart at the state of motion `v`.
Let `X` be a rate of change of `v` whose position part is the velocity of `v`. Then `X` obeys the
Lagrange–d'Alembert equation under the covector `f` exactly when `G(X.2 + Γ(v, v), w) = f(w)` for
every `w`. Here `G` is the chart metric at the centre of the chart at the position of `v` and `Γ`
is the bilinear map of Christoffel symbols of the Levi-Civita connection in the trivialization
there. -/
lemma forall_eval₂_lagrangeForm_kineticEnergy_iff (v : TangentBundle I Q)
    {X : TangentSpace I.tangent v} (hX₁ : X.1 = v.2) (f : E →L[ℝ] ℝ) :
    (∀ W, SmoothBundleForm.eval₂ (kineticEnergy I Q).lagrangeForm v X W =
        mvfderiv I.tangent (kineticEnergy I Q).energy v W -
          f (mfderiv I.tangent I (π E (TangentSpace I)) v W)) ↔
      ∀ w : E, (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj
        (extChartAt I v.proj v.proj) (X.2 + christoffelMap (Module.finBasis ℝ E)
          ((CovariantDerivative.leviCivitaConnection I Q).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) v.proj).baseSet)) v.proj v.2 v.2) w =
        f w := by
  rw [(kineticEnergy I Q).forall_eval₂_lagrangeForm_eq_sub_iff v hX₁ f]
  have hx₁ : (extChartAt I.tangent v v).1 = extChartAt I v.proj v.proj := by
    rw [FiberBundle.extChartAt]
    simp
  have hx₂ : (extChartAt I.tangent v v).2 = v.2 := extChartAt_tangent_self_snd v
  -- Near `v` the kinetic energy in the chart is the quadratic form of the chart metric `G`.
  have hℓ : (kineticEnergy I Q ∘ (extChartAt I.tangent v).symm) =ᶠ[𝓝 (extChartAt I.tangent v v)]
      fun y ↦ 2⁻¹ * (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj
        y.1 y.2 y.2 :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds v) fun y hy ↦
      kineticEnergy_extChartAt_symm v hy
  have htgt : (extChartAt I v.proj).target ∈ 𝓝 (extChartAt I.tangent v v).1 :=
    hx₁ ▸ extChartAt_target_mem_nhds v.proj
  have hG : DifferentiableAt ℝ
      ((ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj)
      (extChartAt I.tangent v v).1 :=
    (((ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).contDiffOn_chartMetric
      v.proj).contDiffAt htgt).differentiableAt (by simp)
  have hsymm : ∀ᶠ q in 𝓝 (extChartAt I.tangent v v).1, ∀ u w,
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj q u w =
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric v.proj q w u :=
    Filter.mem_of_superset htgt fun q hq u w ↦ by
      have hsrc := (extChartAt I v.proj).map_target hq
      rw [← (extChartAt I v.proj).right_inv hq,
        ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hsrc,
        ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hsrc,
        ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
        ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, real_inner_comm]
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [snd_fderiv_linearLegendreMap_of_eventuallyEq_quadratic hG hsymm hℓ X,
    add_apply, add_apply,
    fderiv_slice_left_apply_of_eventuallyEq_quadratic hG hℓ w, hx₁, hx₂, hX₁, map_add,
    add_apply]
  -- Metric compatibility `DG(u)(v, w) = G(Γ(v, u), w) + G(v, Γ(w, u))`, the symmetry of `Γ` and
  -- the symmetry of `G` reduce both sides to `G(X.2 + Γ(v, v), w) = f(w)`.
  have hLC :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I Q
  have hcomp := hLC.isMetricCompatible.fderiv_chartMetric_apply (Module.finBasis ℝ E)
    (mem_extChartAt_source v.proj) (by simp [ModelWithCorners.Boundaryless.range_eq_univ])
  have : IsManifold I (minSmoothness ℝ 2) Q := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hΓ := christoffelMap_comm
    ((CovariantDerivative.isTorsionFree_iff _).2
      ((CovariantDerivative.torsion_eq_zero_iff _).1 hLC.torsion))
    (Module.finBasis ℝ E) v.proj (mem_extChartAt_source v.proj) w v.2
  have hsym := hsymm.self_of_nhds
  rw [hx₁] at hsym
  rw [hcomp v.2 v.2 w, hcomp w v.2 v.2, hΓ, hsym (christoffelMap (Module.finBasis ℝ E)
    ((CovariantDerivative.leviCivitaConnection I Q).isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) v.proj).baseSet)) v.proj v.2 w) v.2]
  constructor <;> intro h <;> linarith

/-- Newton's law for a curve `c` at the parameter `s`, read in the chart at `c s`, is the
Lagrange–d'Alembert equation of the kinetic energy at the state of motion of `c` at `s`. Here `X`
is the rate of change of that state, `f` the force covector, and both sides read
`G(c̈ + Γ(ċ, ċ), w) = f(w)` in the chart, where `G` is the chart metric at its centre. -/
lemma forall_chartMetric_accelerationWithin_eq_iff {c : ℝ → Q} {s : ℝ}
    {X : TangentSpace I.tangent (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent
      (fun τ ↦ (⟨c τ, mfderiv 𝓘(ℝ, ℝ) I c τ (1 : ℝ)⟩ : TangentBundle I Q)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (f : E →L[ℝ] ℝ) :
    (∀ w : E, (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q).chartMetric (c s)
        (extChartAt I (c s) (c s))
        (CovariantDerivative.accelerationWithin (CovariantDerivative.leviCivitaConnection I Q) c
          univ s) w = f w) ↔
      ∀ W, SmoothBundleForm.eval₂ (kineticEnergy I Q).lagrangeForm
          (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q) X W =
        mvfderiv I.tangent (kineticEnergy I Q).energy
            (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q) W -
          f (mfderiv I.tangent I (π E (TangentSpace I))
            (⟨c s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)⟩ : TangentBundle I Q) W) := by
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c s :=
    ((contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero).comp s hc.mdifferentiableAt
  rw [forall_eval₂_lagrangeForm_kineticEnergy_iff _ (fst_eq_of_hasMFDerivAt_state hc) f,
    CovariantDerivative.accelerationWithin_univ_eq hcd
      (hasDerivAt_sectionCoord_of_hasMFDerivAt_state hc),
    curveVelocityWithin, mfderivWithin_univ]

end Lagrangian

/-!

## C. Newton's law is the Lagrange–d'Alembert equation

-/

variable [I.Boundaryless]

/-- Newton's law is the Lagrange–d'Alembert equation of the kinetic energy: a trajectory is a
motion under the force field `F` in the sense of Newton exactly when it is a motion of the kinetic
energy under `F`. -/
theorem ForceField.isMotion_iff_isMotionWithForce (F : ForceField I Q) (γ : Time → Q) :
    F.IsMotion γ ↔ (Lagrangian.kineticEnergy I Q).IsMotionWithForce F γ := by
  refine forall_congr' fun t ↦ and_congr_right fun hγ ↦ ?_
  -- Read the trajectory in the time `τ` measured from `t`.
  have hstate : (fun τ : ℝ ↦ (⟨γ (τ +ᵥ t), mfderiv 𝓘(ℝ, ℝ) I (fun σ ↦ γ (σ +ᵥ t)) τ (1 : ℝ)⟩ :
      TangentBundle I Q)) = fun τ ↦ velocity I γ (τ +ᵥ t) :=
    funext fun τ ↦ by rw [Time.mfderiv_comp_vadd_apply]; rfl
  have hc := hasMFDerivAt_velocity_comp_vadd hγ
  rw [← hstate] at hc
  have h := Lagrangian.forall_chartMetric_accelerationWithin_eq_iff hc (F (velocity I γ t))
  rw [Time.mfderiv_comp_vadd_apply, zero_vadd] at h
  refine Iff.trans (forall_congr' fun w ↦ ?_) h
  rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_chartMetric_self_apply]
  rfl

/-- Under the force `-dV` of a potential `V` the motions in the sense of Newton are the motions of
the Lagrangian `T - V`. -/
theorem ForceField.isMotion_ofPotential_iff (V : C^∞⟮I, Q; ℝ⟯) (γ : Time → Q) :
    (ForceField.ofPotential (I := I) V).IsMotion γ ↔
      (Lagrangian.kineticEnergy I Q - Lagrangian.potential I V).IsMotion γ :=
  (isMotion_iff_isMotionWithForce _ γ).trans
    ((Lagrangian.kineticEnergy I Q).isMotionWithForce_ofPotential_iff V)

end ClassicalMechanics.Geometric
