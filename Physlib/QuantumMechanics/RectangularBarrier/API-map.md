# Rectangular potential barrier

## Abstract (Alpha)

A one-dimensional rectangular barrier has a constant potential between two positions and zero
potential outside them. For stationary waves incident from the left, conservation of probability
current relates the incident, reflected and transmitted waves.

## Content (Alpha)

### Barrier and stationary current

A rectangular barrier has positive particle mass, ordered interfaces, and a potential equal to its
height between the interfaces and zero outside. [1] The probability current of a stationary wave
is the reduced Planck constant divided by the particle mass, multiplied by the imaginary part of
the conjugate wavefunction times its spatial derivative. [2] A stationary wave is continuously
differentiable across the interfaces and satisfies the time-independent Schrödinger equation in
each open region. [3] Its current is equal at any two positions, including positions on opposite
sides of the barrier. [4]

### Reflection and transmission

For a stationary wave incident from the left, the net current on the left is the incident current
minus the reflected current; on the right, it is the transmitted current. [5][6] If the exterior
wave number is positive, the wave has the stated plane-wave forms outside the barrier, and the
incident amplitude is nonzero, current conservation gives the incident squared modulus as the
sum of the reflected and transmitted squared moduli: $|A|^2=|B|^2+|C|^2$, where
$|A|^2=A\overline{A}$, and likewise for $B$ and $C$. Dividing by $|A|^2$ gives the reflection
and transmission fractions summing to one. [7]

## Lean References

1. Physlib/QuantumMechanics/RectangularBarrier/Basic.lean - `RectangularBarrier`,
   `RectangularBarrier.potentialFunction`
2. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.probabilityCurrent`
3. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.IsStationaryWave`
4. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.probabilityCurrent_eq`
5. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.planeWave`
6. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.probabilityCurrent_two_plane_waves`
7. PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean -
   `RectangularBarrier.incident_norm_sq_eq`,
   `RectangularBarrier.reflection_add_transmission_eq_one`
