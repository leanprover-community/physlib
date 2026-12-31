# Kinetic theory

## Abstract (Alpha)

Kinetic theory describes a gas or a plasma by the distribution of its particles over velocity and
position. The distribution function determines the density, the mean velocity, the pressure and the
heat flux as integrals over velocity. It changes in time by the motion of the particles and by their
collisions, and the equations of fluid dynamics follow from the moments of this change. The subject
stands beside statistical mechanics, which describes thermal equilibrium by ensembles. The two meet
in the Maxwellian, the distribution of velocities in equilibrium. Binary collisions enter through
cross sections, which kinetic theory takes as given and averages over velocity.

## Content (Alpha)

### Velocity distributions and their moments

A velocity distribution {1} is a real function f of the velocity in three dimensions. Its integral
is the number density n, and its first moment determines the mean velocity u, which is zero by
convention where the density vanishes. [1] If a nonnegative integrable distribution has density
zero, it vanishes almost everywhere. [2]

For particles of mass m the second moments give the momentum flux and, relative to the mean
velocity, the pressure tensor, whose trace is three times the scalar pressure p. [3] The momentum
flux is the sum of m n u u and the pressure tensor. [4] The pressure tensor is symmetric, and it is
positive semidefinite for a nonnegative distribution. [5] The density of kinetic energy is the
energy m n |u|² / 2 of the mean motion plus 3 p / 2. [6] The third moments give the heat flux and
the energy flux. [7] The energy flux is the sum of the energy carried by the mean motion, the work
done by the pressure and the heat flux. [8] The heat flux vanishes for a distribution that is
symmetric about its mean velocity. [9] The results assume that the moments in them are integrable,
and the decompositions of the momentum flux, the energy density and the energy flux that the density
is not zero.

A Gaussian distribution has a density, a mean velocity and a variance for each component of the
velocity. [10] If the density and the variances are not zero, its pressure tensor is diagonal, with
the mass density times the variances as entries, and its heat flux vanishes. [11]

### The Maxwellian

The Maxwellian is the Gaussian distribution whose three variances equal k T / m, with the absolute
temperature T {2} and the Boltzmann constant k. [12] At positive temperature and with a parameter n
that is not zero, its density is n and its mean velocity is the parameter u. Its heat flux vanishes,
and its pressure is p = n k T, the ideal gas law. [13] Divided by the density, it is the probability
density of the canonical ensemble {3} for the velocity of one particle. [14]

The thermal speed √(2 k T / m) is the speed at which the kinetic energy of a particle is k T. It is
√2 times the root mean square √(k T / m) of one velocity component. [15] The moments of the speed
relative to the mean velocity are the thermal speed to the same power times a ratio of Gamma
functions, and the mean of this speed is 2 / √π times the thermal speed. [16]

In a bi-Maxwellian the temperatures along and across a given direction differ. Its pressure tensor
is diagonal with these two temperatures, and its scalar pressure is that of the mean
temperature. [17]

### Entropy

The entropy density is -k ∫ f log (f / f₀) dv with a constant reference value f₀. A change of this
value adds a multiple of the density. [18] The relative entropy of a nonnegative distribution f and
a positive distribution g with the same density is ∫ f log (f / g) dv. It is not negative, and
vanishes only if f and g are equal almost everywhere. It is the Kullback–Leibler divergence of the
two. [19]

The entropy density of a Maxwellian is determined by the entropy of the canonical ensemble for one
particle and the density. [20] Among the nonnegative distributions with given density, mean velocity
and pressure the Maxwellian has the largest entropy, and it is the only one up to a set of measure
zero. The difference of the entropies is k times the relative entropy. [21]

### The kinetic equation

The distribution function f(t, x, v) satisfies ∂f/∂t + v · ∇f + (F / m) · ∂f/∂v = C, with the mass m
of the particles, the force F on a particle and the rate of change C by collisions. For charged
particles F is the Lorentz force. [TODO] The left side is the rate of change of f along the
trajectory of a particle. [TODO] Without collisions this is the Vlasov equation, whose solutions are
constant along trajectories. [TODO] The motion in smooth electric and magnetic fields preserves the
volume of phase space, which is Liouville's theorem. [TODO]

A differentiable function of constants of the motion solves the Vlasov equation {4}. [TODO] In a
static electric potential φ the distribution can be a function of the energy m |v|² / 2 + q φ. If
this function decreases with energy, there are fewer particles where their potential energy is
higher. [TODO] In thermal equilibrium the velocity distribution at each position is a Maxwellian,
with a density proportional to exp (-q φ / (k T)). [TODO]

Without forces the particles move freely, and the variations of the density in space decay in time
because particles of different velocities separate. This is phase mixing. [TODO]

The moments of the kinetic equation are the balance equations of particles, momentum and energy, and
each of them contains the next higher moment as a flux. [TODO] A closure expresses the highest flux
by lower moments, and gives the equations of fluid dynamics {5}. [TODO]

### Rate coefficients

The cross section of a binary collision measures its probability, as a function of the relative
speed of the two particles. Kinetic theory takes cross sections as given. Their definition and their
calculation from the interaction belong to scattering theory, in classical or quantum mechanics.

The rate coefficient is the average of the cross section times the relative speed over the velocity
distributions of the two species. [TODO] The number of collisions per unit volume and time is the
product of the two densities and the rate coefficient. [TODO] The relative velocity of two
Maxwellians with equal temperatures has a Maxwellian distribution with the reduced mass. [TODO] If
their mean velocities are equal too, the rate coefficient is an integral over the energy of the
relative motion. [TODO] Detailed balance relates the rate coefficients of a process and its inverse
in thermal equilibrium. [TODO]

### Collision operators and transport

The Boltzmann collision operator is an integral over binary collisions with a given differential
cross section. [TODO] It conserves particles, momentum and energy. [TODO] It does not decrease the
entropy, which is the H-theorem, and the production of entropy vanishes for Maxwellians. [TODO] The
Bhatnagar–Gross–Krook operator replaces the integral by a relaxation to the local Maxwellian. [TODO]

For collisions that are frequent the solution is close to a local Maxwellian, and the Chapman–Enskog
expansion {1} gives the viscosity, the thermal conductivity and the diffusion coefficients. [TODO]

## Lean References

1. PhyslibAlpha/KineticTheory/VelocityDistribution/Basic.lean — `VelocityDistribution`, `density`,
   `meanVelocity`
2. PhyslibAlpha/KineticTheory/VelocityDistribution/Basic.lean — `ae_eq_zero_of_density_eq_zero`
3. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `momentumFlux`,
   `pressureTensor`, `pressure`
4. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `momentumFlux_eq`
5. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `pressureTensor_transpose`,
   `pressureTensor_posSemidef`
6. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `kineticEnergyDensity`,
   `kineticEnergyDensity_eq`
7. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `heatFlux`, `energyFlux`
8. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `energyFlux_eq`
9. PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean — `heatFlux_eq_zero_of_symmetric`
10. PhyslibAlpha/KineticTheory/VelocityDistribution/Gaussian.lean — `gaussianDistribution`,
    `density_gaussianDistribution`, `meanVelocity_gaussianDistribution`
11. PhyslibAlpha/KineticTheory/VelocityDistribution/Gaussian.lean —
    `pressureTensor_gaussianDistribution`, `heatFlux_gaussianDistribution`
12. PhyslibAlpha/KineticTheory/Maxwellian/Basic.lean — `velocityVariance`, `maxwellian`,
    `maxwellian_eq_gaussianDistribution`
13. PhyslibAlpha/KineticTheory/Maxwellian/Basic.lean — `density_maxwellian`,
    `meanVelocity_maxwellian`, `heatFlux_maxwellian`, `pressure_maxwellian`
14. PhyslibAlpha/KineticTheory/Maxwellian/VelocityEnsemble.lean — `velocityEnsemble`,
    `maxwellian_eq_mul_probability`
15. PhyslibAlpha/KineticTheory/ThermalSpeed.lean — `thermalSpeed`,
    `mass_mul_thermalSpeed_sq_div_two`, `rmsVelocityComponent`, `thermalSpeed_eq_sqrt_two_mul`
16. PhyslibAlpha/KineticTheory/Maxwellian/SpeedMoments.lean — `integral_norm_pow_mul_maxwellian`,
    `integral_norm_mul_maxwellian`
17. PhyslibAlpha/KineticTheory/Maxwellian/BiMaxwellian.lean — `biMaxwellian`,
    `pressureTensor_biMaxwellian`, `pressure_biMaxwellian`
18. PhyslibAlpha/KineticTheory/VelocityDistribution/Entropy.lean — `entropyDensity`,
    `entropyDensity_eq_add_density`
19. PhyslibAlpha/KineticTheory/VelocityDistribution/RelativeEntropy.lean — `relativeEntropy`,
    `relativeEntropy_nonneg`, `relativeEntropy_eq_zero_iff`, `toReal_klDiv_eq_relativeEntropy`
20. PhyslibAlpha/KineticTheory/Maxwellian/Entropy.lean —
    `entropyDensity_maxwellian_eq_differentialEntropy`
21. PhyslibAlpha/KineticTheory/Maxwellian/Entropy.lean —
    `entropyDensity_le_entropyDensity_maxwellian`,
    `entropyDensity_eq_entropyDensity_maxwellian_iff`,
    `entropyDensity_maxwellian_sub_entropyDensity`

## References

1. S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*, 3rd ed.,
   Cambridge University Press, 1970.
2. Temperature API map — Physlib/Thermodynamics/Temperature/API-map.md
3. Canonical ensemble API map — Physlib/StatisticalMechanics/CanonicalEnsemble/API-map.md
4. D. A. Gurnett and A. Bhattacharjee, *Introduction to Plasma Physics: With Space, Laboratory and
   Astrophysical Applications*, 2nd ed., Cambridge University Press, 2017, Section 5.3.
5. Fluid API map — Physlib/FluidDynamics/API-map.md
