# Harmonic oscillator solutions

## Abstract (Alpha)

The undamped one-dimensional harmonic oscillator is determined by its mass, spring constant, and initial position and velocity. Its solution is a smooth sinusoidal trajectory with conserved mechanical energy, and it is the unique smooth solution of the equation of motion with those initial data. Equivalent amplitude–phase data expose the same oscillation as a single cosine, while the period and return-time results describe when the position and velocity repeat.

## Content (Alpha)

### The initial-value solution

The harmonic oscillator is the standard small-oscillation approximation in classical mechanics. {1} The oscillator itself carries a mass `m` and spring constant `k`, with angular frequency `ω = √(k / m)`. [1] Initial conditions consist of a position `x₀` and velocity `v₀` at time zero. [2] The corresponding trajectory is

$$x(t)=\cos(\omega t)x_0+\frac{\sin(\omega t)}{\omega}v_0.$$

It is smooth, and its velocity and acceleration have the expected differentiated forms. At time zero the trajectory and velocity recover `x₀` and `v₀`, and the trajectory satisfies the oscillator equation of motion. [3]

### Energy and uniqueness

The total energy is conserved along the solution and equals its initial kinetic plus potential energy,

$$E=\frac12\left(m\lVert v_0\rVert^2+k\lVert x_0\rVert^2\right).$$ [4]

Conversely, any smooth trajectory satisfying the same equation of motion and the same initial position and velocity equals the constructed solution. The proof subtracts the two trajectories and applies energy conservation to their zero-energy difference. [5]

### Amplitude–phase form and periodicity

Amplitude–phase data consist of a scalar amplitude `A` and phase `φ`. Converting them to initial conditions uses `x₀ = A cos φ` and `v₀ = A ω sin φ`; the resulting trajectory and velocity take the cosine and sine normal forms. The inverse construction regards `x₀ + i v₀/ω` as a complex phase vector, and converting initial conditions to amplitude–phase form and back returns the original data. [6]

The period is `T = 2π/ω`, which is positive because `ω > 0`. Every trajectory is periodic with this period. For nontrivial initial data, a return to both the initial position and initial velocity can occur only at an integer multiple of the period. [7]

## Lean References

1. Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean — `HarmonicOscillator`, `ω`,
   `energy`
2. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/InitialData.lean —
   `InitialConditions`, `x₀`, `v₀`
3. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean — `trajectory`,
   `trajectory_eq`, `trajectory_contDiff`, `trajectory_velocity`,
   `trajectory_acceleration`, `trajectory_position_at_zero`,
   `trajectory_velocity_at_zero`, `trajectory_equationOfMotion`
4. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Energy.lean — `trajectory_energy`
5. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Uniqueness.lean —
   `trajectories_unique`
6. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/AmplitudePhase.lean —
   `AmplitudePhase`, `toInitialConditions`, `toInitialConditions_trajectory_eq_cos`,
   `toInitialConditions_velocity_eq_sin`, `fromInitialConditions`,
   `toInitialConditions_fromInitialConditions`
7. Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Periodicity.lean — `period`,
   `notation T`, `period_eq`, `period_pos`, `trajectory_periodic`, `return_time`

## References

1. L. D. Landau and E. M. Lifshitz, *Mechanics*, §21, small oscillations.
