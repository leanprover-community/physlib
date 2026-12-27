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
Linearized about the hanging configuration the motion obeys `M q̈ + K q = 0`, with a positive
definite stiffness matrix `K`, and a normal mode `cos (ω t) • a` solves it exactly when `a` lies
in the kernel of `K - ω² M`. [18]
A normal mode with nonzero amplitude exists exactly when `ω²` is a root of the quadratic
characteristic polynomial `det (K - ω² M)`. [19]
For equal masses on strings of equal length `ℓ` the two frequencies are
`ω² = (2 ∓ √2) g / ℓ`. [20]
The slower mode swings the two bobs in the same direction with amplitudes `(1, √2)`, the
faster one in opposite directions with amplitudes `(1, -√2)`. [21]

## Lean References

1. Physlib/ClassicalMechanics/Pendulum/SlidingPendulum.lean — `ConfigurationSpace`
2. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Basic.lean — `SimplePendulum.ConfigurationSpace.instIsManifold`
3. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Basic.lean — `SimplePendulum.ConfigurationSpace.toSpace`
4. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/Trajectory.lean — `SimplePendulum.Trajectory`,
   `SimplePendulum.Trajectory.ofLift`
5. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean — `SimplePendulum.lagrangian`
6. Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Geometric/PhysicalSpace.lean — `SimplePendulum.lagrangian_eq_space`
7. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum`,
   `CoplanarDoublePendulum.ConfigurationSpace`, `CoplanarDoublePendulum.ConfigurationSpace.toSpace`
8. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.ConfigurationSpace.norm_toSpace_fst`,
   `CoplanarDoublePendulum.ConfigurationSpace.norm_toSpace_snd_sub_fst`,
   `CoplanarDoublePendulum.ConfigurationSpace.toSpace_injective`
9. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_eq`,
   `CoplanarDoublePendulum.ConfigurationSpace.hanging`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_hanging_le`,
   `CoplanarDoublePendulum.ConfigurationSpace.potentialEnergy_eq_hanging_iff`
10. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.spaceTrajectory`,
   `CoplanarDoublePendulum.deriv_spaceTrajectory_fst`,
   `CoplanarDoublePendulum.deriv_spaceTrajectory_snd`,
   `CoplanarDoublePendulum.velocity_eq_of_snd_angularVelocity_eq_zero`
11. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.norm_sq_deriv_spaceTrajectory_fst`,
   `CoplanarDoublePendulum.norm_sq_deriv_spaceTrajectory_snd`
12. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.kineticEnergy`,
   `CoplanarDoublePendulum.kineticEnergy_eq`, `CoplanarDoublePendulum.kineticEnergy_nonneg`
13. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.lagrangian`,
   `CoplanarDoublePendulum.potentialEnergy_ofLift`,
   `CoplanarDoublePendulum.lagrangian_eq_kineticEnergy_sub_potentialEnergy`
14. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.gradient_lagrangian_velocity_eq`,
   `CoplanarDoublePendulum.gradient_lagrangian_position_eq`
15. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.EquationOfMotion`,
   `CoplanarDoublePendulum.eulerLagrangeOp_lagrangian_eq`,
   `CoplanarDoublePendulum.gradLagrangian_eq_eulerLagrangeOp`,
   `CoplanarDoublePendulum.equationOfMotion_iff_gradLagrangian_eq_zero`
16. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.deriv_momentum`,
   `CoplanarDoublePendulum.eulerLagrangeOp_lagrangian_eq_of_differentiable`,
   `CoplanarDoublePendulum.equationOfMotion_iff`
17. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.massMatrix`,
   `CoplanarDoublePendulum.lagrangian_eq_massMatrix`, `CoplanarDoublePendulum.det_massMatrix`,
   `CoplanarDoublePendulum.posDef_massMatrix`
18. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.stiffnessMatrix`,
   `CoplanarDoublePendulum.posDef_stiffnessMatrix`, `CoplanarDoublePendulum.LinearizedEquationOfMotion`,
   `CoplanarDoublePendulum.linearizedEquationOfMotion_cos_mul_smul_iff`
19. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.det_stiffnessMatrix_sub_smul_massMatrix`,
   `CoplanarDoublePendulum.exists_normalMode_iff`
20. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.exists_normalMode_iff_of_eq`
21. Physlib/ClassicalMechanics/Pendulum/CoplanarDoublePendulum.lean — `CoplanarDoublePendulum.linearizedEquationOfMotion_inPhase`,
   `CoplanarDoublePendulum.linearizedEquationOfMotion_antiPhase`

## References

1. Configuration Space API map — Physlib/ClassicalMechanics/Lagrangian/API-map.md
2. Landau & Lifshitz, *Mechanics*, 3rd Edition, Chapter 1 (The Equations of motion), Section 5 (The
   Lagrangian for a system of particles).
3. Simple pendulum API map — Physlib/ClassicalMechanics/Pendulum/SimplePendulum/API-map.md
4. Space API map — Physlib/SpaceAndTime/Space/API-map.md
