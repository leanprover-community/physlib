# Configuration space for pendulum

## Abstract (Alpha)

A pendulum is a mass swinging under gravity on a string or a rod. Its configuration is fixed by the
angles it makes and, when the support can move, by the position of the support, so its configuration
space is naturally a product of circles and lines in the sense of the general configuration space of
a mechanical system. A simple pendulum needs one angle, a sliding pendulum also needs the support
position, and a coplanar double pendulum needs two angles.

## Content (Alpha)

The configuration space {1} of the sliding pendulum {2} is given by two generalized coordinates: the
horizontal position of the support and the angle the string makes with the vertical. [1]

The configuration space of the simple pendulum {3} is a manifold. [2] It maps into physical space
{4}, giving the position of the bob there. [3] A trajectory of the simple pendulum is a curve in its
configuration space, and every lift of the angle to the real line describes one. [4] The Lagrangian
of the simple pendulum is a function of the lifted angle and angular velocity, and along a
differentiable lift it agrees with the constrained Lagrangian of the bob moving in physical space.
[5][6]

The coplanar double pendulum {2} has two fixed string lengths, two bob masses and a
gravitational acceleration. Its configuration gives the two angles from the downward vertical,
each modulo a full turn. The second bob's position is the sum of the two string displacements.
[7] Each string keeps its length, and for nonzero lengths the two positions determine the
configuration. [8] With the pivot at height zero, the potential energy of the two bobs is lowest
when both strings point straight down, and for positive lengths only there. [9] Along a
differentiable lift of each angle, the second bob's velocity is the first bob's velocity plus the
tangential velocity due to rotation of the second string. If the second string is momentarily not
rotating, the two bobs have the same velocity. [10] Squaring gives the speeds, with a cross term
in the second bob's speed from the motion of the first bob. [11] In the kinetic energy the first
angular velocity enters with the total mass, since the first string carries both bobs. [12] The
Lagrangian in the chart of the two angles is the kinetic minus the potential energy along a
motion. [13] Its gradients give the generalized momenta and forces, which couple the two angles
through the difference `φ₁ - φ₂`. [14] The equations of motion are the Euler–Lagrange equations of this
Lagrangian, and for a smooth motion they hold exactly when the action is stationary. [15]
Written out, they are two coupled second-order equations for the angles. [16]
The kinetic term is a quadratic form in the angular velocities whose matrix, the mass matrix,
is positive definite. [17]
Linearized about the hanging configuration the motion obeys `M q̈ + K q = 0`, where the
stiffness matrix `K` is positive definite and is minus the derivative of the generalized force
there. [18]
Along a normal mode `K a = μ M a` the linearized motion is a harmonic oscillator whose mass and
spring constant are the modal mass `aᵀ M a` and the modal stiffness `aᵀ K a`. [19]
The squared angular frequencies of the normal modes are the roots of the quadratic
characteristic polynomial `det (K - μ M)`. [20]
For equal masses on strings of equal length `ℓ` the squared frequencies are `(2 ∓ √2) g / ℓ`,
with the in-phase mode `(1, √2)` the slower and the anti-phase mode `(1, -√2)` the faster. [21]
The energy, the kinetic plus the potential energy, changes at the rate given by the angular
velocities paired with the left sides of the equations of motion. [22]
Along smooth solutions of the equations of motion the energy is conserved. [23]
Holding both angles fixed solves them exactly when each string points straight down or straight
up, giving four equilibria. [24]

## Lean References

1. Physlib/ClassicalMechanics/Pendulum/SlidingPendulum.lean — `ConfigurationSpace`
2. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Basic.lean — `SimplePendulum.ConfigurationSpace.instIsManifold`
3. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Basic.lean — `SimplePendulum.ConfigurationSpace.toSpace`
4. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Trajectory.lean — `SimplePendulum.Trajectory`,
   `SimplePendulum.Trajectory.ofLift`
5. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean — `SimplePendulum.lagrangian`
6. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/PhysicalSpace.lean — `SimplePendulum.lagrangian_eq_space`
7. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum`,
   `CoplanarDoublePendulum.ConfigurationSpace`, `CoplanarDoublePendulum.ConfigurationSpace.toSpace`
8. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.ConfigurationSpace.norm_toSpace_fst`,
   `CoplanarDoublePendulum.ConfigurationSpace.norm_toSpace_snd_sub_fst`,
   `CoplanarDoublePendulum.ConfigurationSpace.toSpace_injective`
9. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_eq`,
   `CoplanarDoublePendulum.ConfigurationSpace.hanging`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_hanging_le`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_eq_hanging_iff`
10. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.spaceTrajectory`,
   `CoplanarDoublePendulum.deriv_spaceTrajectory_fst`,
   `CoplanarDoublePendulum.deriv_spaceTrajectory_snd`,
   `CoplanarDoublePendulum.deriv_spaceTrajectory_snd_eq_fst_of_deriv_eq_zero`
11. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.norm_sq_deriv_spaceTrajectory_fst`,
   `CoplanarDoublePendulum.norm_sq_deriv_spaceTrajectory_snd`
12. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.kineticEnergy`,
   `CoplanarDoublePendulum.kineticEnergy_eq`, `CoplanarDoublePendulum.kineticEnergy_nonneg`
13. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.lagrangian`,
   `CoplanarDoublePendulum.potentialEnergy_ofLift`,
   `CoplanarDoublePendulum.lagrangian_eq_kineticEnergy_sub_potentialEnergy`
14. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.gradient_lagrangian_velocity_eq`,
   `CoplanarDoublePendulum.gradient_lagrangian_position_eq`
15. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.EquationOfMotion`,
   `CoplanarDoublePendulum.eulerLagrangeOp_lagrangian_eq`,
   `CoplanarDoublePendulum.gradLagrangian_eq_eulerLagrangeOp`,
   `CoplanarDoublePendulum.equationOfMotion_iff_gradLagrangian_eq_zero`
16. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.eulerLagrangeOp_lagrangian_eq_of_differentiable`,
   `CoplanarDoublePendulum.equationOfMotion_iff`
17. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Basic.lean — `CoplanarDoublePendulum.massMatrix`,
   `CoplanarDoublePendulum.lagrangian_eq_massMatrix`, `CoplanarDoublePendulum.det_massMatrix`,
   `CoplanarDoublePendulum.posDef_massMatrix`
18. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/SmallAngle.lean — `CoplanarDoublePendulum.stiffnessMatrix`,
   `CoplanarDoublePendulum.posDef_stiffnessMatrix`,
   `CoplanarDoublePendulum.fderiv_gradient_lagrangian_position_zero`,
   `CoplanarDoublePendulum.LinearizedEquationOfMotion`
19. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/SmallAngle.lean — `CoplanarDoublePendulum.modeOscillator`,
   `CoplanarDoublePendulum.linearizedEquationOfMotion_of_modeOscillator`
20. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/SmallAngle.lean — `CoplanarDoublePendulum.det_stiffnessMatrix_sub_smul_massMatrix`,
   `CoplanarDoublePendulum.exists_normalMode_iff`
21. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/SmallAngle.lean — `CoplanarDoublePendulum.exists_normalMode_iff_of_eq`,
   `CoplanarDoublePendulum.stiffnessMatrix_mulVec_inPhase`,
   `CoplanarDoublePendulum.stiffnessMatrix_mulVec_antiPhase`
22. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Energy.lean — `CoplanarDoublePendulum.energy`,
   `CoplanarDoublePendulum.energy_eq`, `CoplanarDoublePendulum.energy_deriv`
23. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Energy.lean — `CoplanarDoublePendulum.deriv_angles`,
   `CoplanarDoublePendulum.energy_conservation_of_equationOfMotion`
24. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum/Equilibria.lean — `CoplanarDoublePendulum.equationOfMotion_const_iff`

## References

1. Configuration Space API map — Physlib/ClassicalMechanics/Lagrangian/API-map.md
2. Landau & Lifshitz, *Mechanics*, 3rd Edition, Chapter 1 (The Equations of motion), Section 5 (The
   Lagrangian for a system of particles).
3. Simple pendulum API map — Physlib/ClassicalMechanics/Pendulum/SimplePendulum/API-map.md
4. Space API map — Physlib/SpaceAndTime/Space/API-map.md
