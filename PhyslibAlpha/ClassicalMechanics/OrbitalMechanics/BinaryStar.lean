/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Physlib.ClassicalMechanics.OrbitalMechanics.VisViva
public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.CenterOfMass
public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.KeplerPeriod
public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.NewtonianGravity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Module

/-!
# The Newtonian two-body reduction
The center of mass, relative displacement and reflex motion of two stars in an inertial frame.

## i. Overview

An equivalence with `Fin 2` labels the two particle occurrences. Their center of mass moves
uniformly in the absence of external forces. Together with the relative displacement, the center
of mass determines both positions. If their internal forces are the pairwise Newtonian
forces, the relative displacement from star zero to star one satisfies the Kepler equation at
each time of positive separation. The gravitational parameter is `G` times the sum of the masses.
For positive `G` the relative acceleration points towards zero displacement.
In two dimensions the signed specific angular momentum remains constant on collision-free
intervals. The relative position then sweeps out equal signed areas in equal times.
If the specific energy is negative and the angular momentum is nonzero at the start,
the relative position lies on a fixed ellipse with one focus at zero displacement.
If the bodies stay separated for all time, the square of the least positive period of
this displacement is proportional to the cube of the semi-major axis.
Take the first particle to be a star and the second a companion, such as a planet. The star then
moves about the center of mass on a reflex orbit, a copy of the relative orbit reversed and scaled
by the companion's share of the total mass. Divided by the distance from the observer to the
center of mass, the size of this displacement is, for small angles, the angle it subtends. For a
circular orbit it equals the astrometric signature that astrometric planet searches look for.

## ii. Key results

- `centerOfMass_eq_of_two_particles` gives the mass-weighted position of the binary.
- `positions_eq_centerOfMass_relativePosition` recovers both positions from the center of mass
  and the displacement from the first particle to the second.
- `hasDerivAt_deriv_relativePosition_of_gravity` gives the relative acceleration.
- `binary_kepler_first_law` gives the two-focus description of the relative orbit.
- `binarySignedSweptArea_eq_of_eq_duration` gives Kepler's second law for a planar binary.
- `binary_kepler_third_law` gives the least period in terms of the semi-major axis.
- `reflexPosition_eq_neg_smul_relativePosition` gives the star's reflex displacement from the
  relative displacement.
- `norm_reflexPosition` gives the size of the reflex displacement.
- `norm_reflexPosition_eq_reflexRadius` derives the reflex radius of `VisViva` from the center of
  mass.
- `angularReflexDisplacement_eq` gives the angle of the reflex displacement in terms of the masses,
  the separation and the distance.

## iii. Table of contents

- A. The center of mass of a binary
- B. Relative motion under gravity
- C. Planar binary motion
  - C.1. Kepler's first law
  - C.2. Kepler's second law
  - C.3. Kepler's third law
- D. Astrometric reflex motion

## iv. References

* [ref: goldstein_classicalmechanics], Chapter 3.
* Perryman, The Exoplanet Handbook, 2nd ed., chapter 3 (Astrometry).
  [ref: perryman_exoplanet_handbook]
* Perryman, Hartman, Bakos & Lindegren, Astrometric exoplanet detection with Gaia, ApJ 797, 14
  (2014), section 2.2, equations 5 and 6 (https://arxiv.org/pdf/1411.1173#page=4), and section 2.3,
  footnote 2 (https://arxiv.org/pdf/1411.1173#page=5). [ref: perryman2014_astrometric_gaia]
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

section Reduction

variable {d : ℕ} (system : NewtonianSystem d) (e : Fin 2 ≃ system.Particle)

/-!
## A. The center of mass of a binary
-/

/-- The center of mass of two labelled particles, in the system's frame coordinates. -/
lemma centerOfMass_eq_of_two_particles (t : ℝ) :
    system.centerOfMass t = ((e 0).mass.val + (e 1).mass.val)⁻¹ •
      ((e 0).mass.val • (e 0).pos t + (e 1).mass.val • (e 1).pos t) := by
  change (∑ p : system.Particle, p.mass.val)⁻¹ • (∑ p : system.Particle, p.mass.val • p.pos t) = _
  rw [← e.sum_comp (fun p => p.mass.val), ← e.sum_comp (fun p => p.mass.val • p.pos t)]
  simp only [Fin.sum_univ_two]

/-- The two positions are recovered from their center of mass and relative displacement.
Each offset from the center of mass is weighted by the other particle's mass. -/
lemma positions_eq_centerOfMass_relativePosition (t : ℝ) :
    let r := (e 1).pos t - (e 0).pos t
    let M := (e 0).mass.val + (e 1).mass.val
    (e 0).pos t = system.centerOfMass t - ((e 1).mass.val / M) • r ∧
      (e 1).pos t = system.centerOfMass t + ((e 0).mass.val / M) • r := by
  dsimp only
  rw [system.centerOfMass_eq_of_two_particles e t]
  have hM := ne_of_gt (add_pos (e 0).mass.property (e 1).mass.property)
  constructor <;> match_scalars <;> field_simp [hM] <;> ring

/-!
## B. Relative motion under gravity
-/

variable (G : ℝ)

private lemma acceleration_eq_pairGravityAcceleration
    (hi : system.internalForces = gravityForces G system.particles)
    (he : system.externalForces = 0) (i j : Fin 2) (hij : j ≠ i) (t : ℝ) :
    (e i).acceleration t = pairGravityAcceleration G system.particles (e j) (e i) t := by
  have ha : (e i).acceleration t = gravityAcceleration G system.particles (e i) t :=
    (acceleration_eq_gravity_iff G system.particles (e i) t).mpr (by
      rw [← hi, ← he]
      exact congrFun (system.newton_second_law (e i)) t)
  rw [ha, gravityAcceleration]
  let source : {p : system.Particle // p ≠ e i} := ⟨e j, e.injective.ne hij⟩
  have only_source (p : {p : system.Particle // p ≠ e i}) : p = source := by
    obtain ⟨k, hk⟩ := e.surjective p.val
    have hki : k ≠ i := fun h => p.property (hk.symm.trans (congrArg e h))
    have hkj : k = j := by omega
    exact Subtype.ext (hk.symm.trans (congrArg e hkj))
  exact Finset.sum_eq_single_of_mem source (Finset.mem_univ _) fun b _ h =>
    (h (only_source b)).elim

/-- At a collision-free time the relative displacement of two mutually gravitating particles
satisfies the Kepler equation with gravitational parameter `G` times their total mass. -/
lemma hasDerivAt_deriv_relativePosition_of_gravity
    (hi : system.internalForces = gravityForces G system.particles)
    (he : system.externalForces = 0) {t : ℝ} (hne : (e 1).pos t ≠ (e 0).pos t) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    HasDerivAt (deriv r)
      (-(G * ((e 0).mass.val + (e 1).mass.val) / ‖r t‖ ^ 3) • r t) t := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  change HasDerivAt (deriv r) _ t
  have hp (i : Fin 2) (s : ℝ) : HasDerivAt (e i).pos ((e i).velocity s) s :=
    (e i).1.pos_twice_differentiable.1 s |>.hasDerivAt
  have hv (i : Fin 2) : HasDerivAt (e i).velocity ((e i).acceleration t) t :=
    (e i).1.pos_twice_differentiable.2 t |>.hasDerivAt
  have hr : deriv r = fun s => (e 1).velocity s - (e 0).velocity s :=
    funext fun s => ((hp 1 s).sub (hp 0 s)).deriv
  rw [hr]
  convert (hv 1).sub (hv 0) using 1
  rw [acceleration_eq_pairGravityAcceleration system e G hi he 1 0 (by decide) t,
    acceleration_eq_pairGravityAcceleration system e G hi he 0 1 (by decide) t]
  change -(G * ((e 0).mass.val + (e 1).mass.val) / ‖r t‖ ^ 3) • r t =
    (G * (e 0).mass.val / ‖(e 0).pos t - (e 1).pos t‖ ^ 3) • ((e 0).pos t - (e 1).pos t) -
    (G * (e 1).mass.val / ‖r t‖ ^ 3) • r t
  rw [show (e 0).pos t - (e 1).pos t = -r t by simp [r], norm_neg, smul_neg, ← neg_smul,
    ← sub_smul]
  congr 1
  have hrpos : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  field_simp [hrpos]
  ring

end Reduction

/-!
## C. Planar binary motion
-/

section Planar

open Set MeasureTheory

variable (system : NewtonianSystem 2) (e : Fin 2 ≃ system.Particle)

/-- The signed angular momentum per unit reduced mass of the relative motion. -/
def binarySpecificAngularMomentum (t : ℝ) : ℝ :=
  let r := fun s => (e 1).pos s - (e 0).pos s
  let toPlane := Vector.dispIsometry (frame := system.frame) 0
  let position := toPlane (r t)
  let velocity := toPlane (deriv r t)
  position 0 * velocity 1 - position 1 * velocity 0

/-!
### C.1. Kepler's first law
-/

open scoped RealInnerProductSpace

/-- Specific energy of the relative displacement in the gravitational field of the total mass. -/
def binarySpecificEnergy (G t : ℝ) : ℝ :=
  let r := fun s => (e 1).pos s - (e 0).pos s
  Kepler.specificEnergy (G * ((e 0).mass.val + (e 1).mass.val)) (r t) (deriv r t)

/-- The square of the signed specific angular momentum is the Gram determinant of the
relative position and velocity. -/
lemma binarySpecificAngularMomentum_sq (t : ℝ) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    system.binarySpecificAngularMomentum e t ^ 2 =
      Kepler.specificAngularMomentumSq (r t) (deriv r t) := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  let T := Vector.dispIsometry (frame := system.frame) 0
  change (T (r t) 0 * T (deriv r t) 1 - T (r t) 1 * T (deriv r t) 0) ^ 2 =
    ‖r t‖ ^ 2 * ‖deriv r t‖ ^ 2 - ⟪r t, deriv r t⟫ ^ 2
  rw [← T.norm_map (r t), ← T.norm_map (deriv r t), ← T.inner_map_map (r t) (deriv r t)]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- Kepler's first law for a planar Newtonian binary. On a collision-free interval,
negative initial specific energy and nonzero initial angular momentum place the relative
displacement on a fixed ellipse with one focus at zero. The distance between the foci is
strictly less than the major axis length, excluding a degenerate line segment. -/
theorem binary_kepler_first_law (G : ℝ) (hG : 0 < G)
    (hi : system.internalForces = gravityForces G system.particles)
    (he : system.externalForces = 0) {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ t ∈ Icc a b, (e 1).pos t ≠ (e 0).pos t)
    (hbound : system.binarySpecificEnergy e G a < 0)
    (hnr : system.binarySpecificAngularMomentum e a ≠ 0) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    let μ := G * ((e 0).mass.val + (e 1).mass.val)
    let D := μ / (-system.binarySpecificEnergy e G a)
    ∃ F : system.Vector, ‖F‖ < D ∧ ∀ t ∈ Icc a b, ‖r t‖ + ‖r t - F‖ = D := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  have hr (t : ℝ) : DifferentiableAt ℝ r t :=
    ((e 1).1.pos_twice_differentiable.1 t).sub ((e 0).1.pos_twice_differentiable.1 t)
  have hμ := mul_pos hG (add_pos (e 0).mass.property (e 1).mass.property)
  refine Kepler.exists_second_focus (x := r) (v := deriv r) hab hμ
    (fun t _ => (hr t).hasDerivAt)
    (fun t ht => system.hasDerivAt_deriv_relativePosition_of_gravity e G hi he (hsep t ht))
    (fun t ht => sub_ne_zero.mpr (hsep t ht)) hbound ?_
  exact (system.binarySpecificAngularMomentum_sq e a) ▸ sq_pos_of_ne_zero hnr

/-!
### C.2. Kepler's second law
-/

/-- The signed area swept by the relative displacement over the oriented time interval. -/
def binarySignedSweptArea (u v : ℝ) : ℝ :=
  ∫ t in u..v, system.binarySpecificAngularMomentum e t / 2

variable (G : ℝ)
variable (hi : system.internalForces = gravityForces G system.particles)
variable (he : system.externalForces = 0)

include G hi he

private lemma hasDerivAt_binarySpecificAngularMomentum_eq_zero {t : ℝ}
    (hsep : (e 1).pos t ≠ (e 0).pos t) :
    HasDerivAt (system.binarySpecificAngularMomentum e) 0 t := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  let k := -(G * ((e 0).mass.val + (e 1).mass.val) / ‖r t‖ ^ 3)
  let component (i : Fin 2) : system.Vector →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (Vector.dispIsometry (frame := system.frame) 0).toLinearIsometry.toContinuousLinearMap
  have hr : DifferentiableAt ℝ r t :=
    ((e 1).1.pos_twice_differentiable.1 t).sub ((e 0).1.pos_twice_differentiable.1 t)
  have hv : HasDerivAt (deriv r) (k • r t) t :=
    system.hasDerivAt_deriv_relativePosition_of_gravity e G hi he hsep
  have hpos (i : Fin 2) :
      HasDerivAt (fun s => component i (r s)) (component i (deriv r t)) t :=
    (component i).hasFDerivAt.comp_hasDerivAt t hr.hasDerivAt
  have hvel (i : Fin 2) :
      HasDerivAt (fun s => component i (deriv r s)) (k * component i (r t)) t := by
    have h := (component i).hasFDerivAt.comp_hasDerivAt t hv
    change HasDerivAt (fun s => component i (deriv r s)) (component i (k • r t)) t at h
    rwa [map_smul, smul_eq_mul] at h
  change HasDerivAt (fun s =>
    component 0 (r s) * component 1 (deriv r s) - component 1 (r s) * component 0 (deriv r s)) 0 t
  convert ((hpos 0).mul (hvel 1)).sub ((hpos 1).mul (hvel 0)) using 1
  ring

/-- The signed specific angular momentum is constant on a collision-free interval. -/
lemma binarySpecificAngularMomentum_eq_of_gravity {a b t : ℝ}
    (hsep : ∀ s ∈ Icc a b, (e 1).pos s ≠ (e 0).pos s) (ht : t ∈ Icc a b) :
    system.binarySpecificAngularMomentum e t = system.binarySpecificAngularMomentum e a := by
  have hderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (system.binarySpecificAngularMomentum e) 0 s :=
    hasDerivAt_binarySpecificAngularMomentum_eq_zero system e G hi he (hsep s hs)
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht

/-- On a collision-free interval, the area swept per unit time is half the signed specific
angular momentum. -/
lemma binarySignedSweptArea_eq_of_gravity {a b u v : ℝ}
    (hsep : ∀ t ∈ Icc a b, (e 1).pos t ≠ (e 0).pos t) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    system.binarySignedSweptArea e u v =
      (v - u) * (system.binarySpecificAngularMomentum e a / 2) := by
  unfold binarySignedSweptArea
  calc
    _ = ∫ _ in u..v, system.binarySpecificAngularMomentum e a / 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun x : ℝ => x / 2)
        (system.binarySpecificAngularMomentum_eq_of_gravity e G hi he hsep
          (uIcc_subset_Icc hu hv ht))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Kepler's second law for a binary. Equal time intervals of the same collision-free motion
sweep out equal signed areas. -/
lemma binarySignedSweptArea_eq_of_eq_duration {a b u v u' v' : ℝ}
    (hsep : ∀ t ∈ Icc a b, (e 1).pos t ≠ (e 0).pos t)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hu' : u' ∈ Icc a b) (hv' : v' ∈ Icc a b)
    (hduration : v - u = v' - u') :
    system.binarySignedSweptArea e u v = system.binarySignedSweptArea e u' v' := by
  rw [system.binarySignedSweptArea_eq_of_gravity e G hi he hsep hu hv,
    system.binarySignedSweptArea_eq_of_gravity e G hi he hsep hu' hv', hduration]

/-!
### C.3. Kepler's third law
-/

/-- Kepler's third law for a collision-free planar binary with negative initial specific
energy and nonzero initial angular momentum. The least positive period `T` of the relative
displacement satisfies `T² μ = 4π² a³`, where `μ` is `G` times the sum of the masses.
On that cycle the sum of distances to the two foci is `2 a`, so `a` is the geometric
semi-major axis. -/
theorem binary_kepler_third_law (hG : 0 < G) (hsep : ∀ t, (e 1).pos t ≠ (e 0).pos t)
    (hbound : system.binarySpecificEnergy e G 0 < 0)
    (hnr : system.binarySpecificAngularMomentum e 0 ≠ 0) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    let μ := G * ((e 0).mass.val + (e 1).mass.val)
    let a := μ / (-2 * system.binarySpecificEnergy e G 0)
    ∃ T : ℝ, IsLeast {P : ℝ | 0 < P ∧ Function.Periodic r P} T ∧
      T ^ 2 * μ = 4 * Real.pi ^ 2 * a ^ 3 ∧
      ∃ F : system.Vector, ‖F‖ < 2 * a ∧ ∀ t ∈ Icc 0 T, ‖r t‖ + ‖r t - F‖ = 2 * a := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  let μ := G * ((e 0).mass.val + (e 1).mass.val)
  have hr (t : ℝ) : DifferentiableAt ℝ r t :=
    ((e 1).1.pos_twice_differentiable.1 t).sub ((e 0).1.pos_twice_differentiable.1 t)
  have h : Kepler.IsBoundOrbit μ r (deriv r) :=
    ⟨mul_pos hG (add_pos (e 0).mass.property (e 1).mass.property),
      fun t => sub_ne_zero.mpr (hsep t), fun t => (hr t).hasDerivAt,
      fun t => system.hasDerivAt_deriv_relativePosition_of_gravity e G hi he (hsep t), hbound⟩
  have hv : deriv r 0 ≠ 0 := by
    intro hz
    have hL : system.binarySpecificAngularMomentum e 0 ^ 2 =
        Kepler.specificAngularMomentumSq (r 0) (deriv r 0) :=
      system.binarySpecificAngularMomentum_sq e 0
    simp [hz, Kepler.specificAngularMomentumSq, hnr] at hL
  obtain ⟨T, hT, hlaw⟩ := h.period_law hv
  refine ⟨T, hT, hlaw, ?_⟩
  have hfocus := system.binary_kepler_first_law e G hG hi he hT.1.1.le
    (fun t _ => hsep t) hbound hnr
  have haxis : 2 * (μ / (-2 * system.binarySpecificEnergy e G 0)) =
      μ / (-system.binarySpecificEnergy e G 0) := by ring
  rw [haxis]
  exact hfocus

end Planar

/-!
## D. Astrometric reflex motion

The first particle is the star and the second its companion. The results hold at each instant
and use the full displacement. Projection onto the plane of the sky and the orbital elements are
not modelled here.
-/

section Astrometry

variable {d : ℕ} (system : NewtonianSystem d) (e : Fin 2 ≃ system.Particle)

/-- The reflex displacement of the first particle, the star, from the center of mass of the
binary. Astrometry measures the projection of this displacement on the plane of the sky. -/
def reflexPosition (t : ℝ) : system.Vector := (e 0).pos t - system.centerOfMass t

/-- The star's reflex displacement points opposite to the relative displacement, scaled by the
companion's share of the total mass. -/
lemma reflexPosition_eq_neg_smul_relativePosition (t : ℝ) :
    system.reflexPosition e t = -(((e 1).mass.val / ((e 0).mass.val + (e 1).mass.val)) •
      ((e 1).pos t - (e 0).pos t)) := by
  have h := (system.positions_eq_centerOfMass_relativePosition e t).1
  rw [reflexPosition]
  conv_lhs => rw [h]
  abel

/-- The size of the star's reflex displacement is the separation times the companion's share of
the total mass, `‖x⋆‖ = m₁ r / (m₀ + m₁)`, with `r` the star-companion separation at that instant.
Perryman et al. (2014, equation 5 and footnote 2) give the same proportion for the semi-major axes,
`a⋆ : aₚ : a_rel = m₁ : m₀ : (m₀ + m₁)`. -/
lemma norm_reflexPosition (t : ℝ) :
    ‖system.reflexPosition e t‖ =
      (e 1).mass.val / ((e 0).mass.val + (e 1).mass.val) * ‖(e 1).pos t - (e 0).pos t‖ := by
  rw [reflexPosition_eq_neg_smul_relativePosition, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (e 1).mass.property (add_pos (e 0).mass.property (e 1).mass.property))]

/-- The reflex radius that `VisViva` takes as a definition follows from the two-body center of
mass, when its central and orbiting masses are the star and its companion. -/
lemma norm_reflexPosition_eq_reflexRadius (sys : VisViva) (hM : sys.M = (e 0).mass.val)
    (hm : sys.m = (e 1).mass.val) (t : ℝ) :
    ‖system.reflexPosition e t‖ = sys.reflexRadius { r := ‖(e 1).pos t - (e 0).pos t‖ } := by
  rw [norm_reflexPosition, VisViva.reflexRadius, hM, hm]
  ring

/-- The angle of the star's reflex displacement seen from a distance `distance` to the center of
mass, assumed positive, the size of the displacement divided by the distance. It is the angle in
radians in the small-angle approximation `tan θ ≈ θ`, when the displacement is perpendicular to the
line of sight. Displacement and distance are in the same unit. It changes along the orbit. For a
circular orbit it is constant and equals the astrometric signature `α` of Perryman et al. (2014,
equation 6). -/
def angularReflexDisplacement (distance t : ℝ) : ℝ := ‖system.reflexPosition e t‖ / distance

/-- The angle of the reflex displacement is `θ = m₁ r / ((m₀ + m₁) distance)`. At a fixed
positive separation and a positive distance it grows with the companion's mass and falls with the
star's mass and the distance. Perryman et al. (2014, equation 6) write the astrometric signature in
arcseconds with lengths in au and distances in pc, since 1 au at 1 pc subtends 1 arcsec. -/
lemma angularReflexDisplacement_eq (distance t : ℝ) :
    system.angularReflexDisplacement e distance t =
      (e 1).mass.val * ‖(e 1).pos t - (e 0).pos t‖ /
        (((e 0).mass.val + (e 1).mass.val) * distance) := by
  rw [angularReflexDisplacement, norm_reflexPosition, ← div_div]
  ring

end Astrometry

end ClassicalMechanics.PointParticle.NewtonianSystem
