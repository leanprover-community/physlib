# Newtonian systems of point particles

## Abstract (Alpha)

A Newtonian system describes finitely many point particles in an inertial frame. Each particle
accelerates under the forces acting on it. Internal forces come in equal and opposite pairs,
so they cancel when summed over the system. The total momentum determines the velocity of
the center of mass, which is constant in the absence of external forces.

## Content (Alpha)

### Particles and forces in an inertial frame

A particle has a constant positive mass and a position that depends on time. In an inertial
frame the position is twice differentiable. Its first derivative is the velocity and its
second derivative is the acceleration. [1]

A Newtonian system collects the particles and the forces acting on them in one inertial
frame. Each force has a time-dependent vector value and a target particle. An internal force
also has a source particle distinct from its target. The net force on a particle is the sum
of all internal and external forces on that target, counting each occurrence. [2][3]

Newton's second law identifies this net force with the particle's mass times its acceleration.
Newton's third law pairs each internal force with its reverse, which swaps the source and
target and negates the force. The two occur with the same multiplicity, so the sum of all
internal forces vanishes at each time {1}. [2][4]

### Total quantities and the center of mass

Summing the particle masses gives the total mass M. Summing their momenta gives the total
momentum P(t). The net external force sums the forces applied from outside the system. [5]

The total kinetic energy is the sum of the individual particle kinetic energies. It splits into
the translational kinetic energy of the center of mass and the kinetic energy of the particles
relative to it. [13]

For positive M, the center of mass R(t) is the mass-weighted average of the particle positions
and its velocity is R′(t) = P(t) / M. [6] If the collection of external forces is empty, the
center of mass moves at constant velocity. Its position at any time t is
R(t) = R(t₀) + (t − t₀) P(t₀) / M for any reference time t₀ {1}. [7]

### Instantaneous virial identity

The scalar virial G(t) is the sum of each position paired with its momentum.
Its time derivative is 2 T + W, where T is total kinetic energy and W is the sum of
positions paired with the net forces on the particles. [11]

The mass-weighted squared radius I(t) is the sum of mᵢ ‖rᵢ(t)‖². It satisfies I′ = 2 G and the Lagrange-Jacobi identity
I″ = 4 T + 2 W in arbitrary spatial dimension. [12]

### Angular momentum and torque

In three spatial dimensions, angular momentum about the frame origin is the sum of each
position crossed with its momentum. If internal forces act along the line joining their
particles, their torques cancel in pairs by Newton's third law. The derivative of total
angular momentum is then the net external torque. When that torque vanishes, total angular
momentum is conserved. The vectors are expressed in fixed geometric coordinates obtained
from the frame's displacement isometry. [14][15][16]

### An isolated binary star

Consider two stars of masses m₀ and m₁ at positions x₀(t) and x₁(t), interacting only
through gravity. The gravitational forces on the two stars are equal and opposite. [8]
Their center of mass R(t) = (m₀ x₀(t) + m₁ x₁(t)) / M, where M = m₀ + m₁, moves at
constant velocity because there are no external forces. [7][9] Let G be the gravitational constant and
r(t) = x₁(t) − x₀(t) the relative displacement. Whenever r(t) ≠ 0, the relative motion
satisfies the inverse-square equation r″(t) = −G M r(t) / ‖r(t)‖³ {1}. [10]

## Lean References

1. Physlib/ClassicalMechanics/PointParticle/Basic.lean — `Particle`, `velocity`, `acceleration`
2. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean —
   `NewtonianSystem`, `reverse_count_eq`, `internalForce_sum_zero`
3. Physlib/ClassicalMechanics/Force.lean — `Force`, `InternalForce`, `netForce`
4. Physlib/ClassicalMechanics/Force.lean — `InternalForce.reverse`
5. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean —
   `mass`, `momentum`, `netExternalForce`
6. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean —
   `centerOfMass`, `hasDerivAt_centerOfMass`
7. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean —
   `centerOfMass_eq_of_noExternalForces`
8. PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/NewtonianGravity.lean —
   `pairGravity`, `pairGravity_reverse`
9. PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/BinaryStar.lean —
   `centerOfMass_eq_of_two_particles`
10. PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/BinaryStar.lean —
    `hasDerivAt_deriv_relativePosition_of_gravity`
11. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Virial.lean —
    `Particle.virial`, `virial`, `forceVirial`, `hasDerivAt_virial`
12. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/MomentOfInertia.lean —
    `Particle.momentOfInertia`, `momentOfInertia`, `hasDerivAt_momentOfInertia`,
    `deriv_deriv_momentOfInertia`
13. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/KineticEnergy.lean —
    `Particle.kineticEnergy`, `kineticEnergy`, `kineticEnergy_eq_centerOfMass_add_relative`
14. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/AngularMomentum.lean —
    `Particle.angularMomentum`, `angularMomentum`, `hasDerivAt_angularMomentum`,
    `angularMomentum_eq_of_netExternalTorque_eq_zero`
15. Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Torque.lean —
    `netExternalTorque`, `internalTorque_sum_zero`
16. Physlib/SpaceAndTime/ReferenceFrame.lean — `ReferenceFrame.spatialCoords`

## References

1. H. Goldstein, C. P. Poole and J. L. Safko, *Classical Mechanics*, 3rd ed.,
   Addison-Wesley, 2002, §§1.2, 3.1 and 3.7.
