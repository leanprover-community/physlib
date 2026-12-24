# Wavevector space

## Abstract (Alpha)

A wavevector describes the spatial variation of a wave’s phase.
Wavevectors form a real vector space, equipped with a norm and an inner product,
in which functions of wavevector can be differentiated.
Physically, wavevector space is reciprocal to position space:
a wavevector pairs with a spatial displacement to give a phase difference.
This pairing connects wavevectors to plane waves and to the Fourier transform,
which expresses a spatial field in terms of its wavevector components.

## Content (Alpha)

### Wavevectors and their basic structure

A wavevector is identified by its $d$ real coordinates. [1]
Wavevector space has a distinguished zero and is a vector space over the reals:
wavevectors may be added, subtracted and multiplied by real numbers. [2]
It has both a norm and inner product structure with which it is isometric
to standard $d$-dimensional Euclidean space. [3]
It has an orthonormal set of basis vectors, and for each basis vector
there is a corresponding coordinate function given by orthogonal projection. [4]
Wavevectors carry units of inverse-length and are rescaled
under a change of inverse-length unit. [5]

### Derivatives

Functions from wavevector space into a normed space can be differentiated along
the coordinate directions; the partial derivatives satisfy the usual linearity properties,
product rule and power rule. [6]
The gradient, divergence, laplacian and curl are defined for functions of wavevector. [TODO]

### Duality with Space

There is a natural pairing of wavevector space with spatial displacements in Space {1}:
for a given wavevector $k$ and point in space $x$ the pairing $k\cdot x = \sum_i k_ix^i$
gives the phase difference relative to some fixed reference point. [7]
Fixing a wavevector $k$ gives its dual functional $x \mapsto k\cdot x$ on space and similarly
fixing a displacement $x$ gives its dual functional $k \mapsto k\cdot x$ on wavevector space. [8]
Changing the reference point changes the phase at all points in space by the same amount. [TODO]

### Fourier transforms

The Fourier transform (FT) takes a suitably nice function of space to a function of wavevector,
resolving its spatial dependence into plane-wave components; the inverse Fourier transform (IFT)
reconstructs the spatial function from those components. [9]
Under suitable regularity and integrability assumptions,
the FT maps derivatives with respect to space to multiplication by wavevector and *vice versa* [10],
the FT and IFT are in fact left and right inverses with a consistent choice of normalization [11],
and the FT and IFT are continuously differentiable [12].
The FT and IFT between Schwartz spaces are continuous linear maps, and together comprise
a continuous linear equivalence when the target space is complete. [13]
The FT and IFT between $L^2$ spaces are bundled as a continuous linear equivalence
which preserves inner products up to a multiplicative constant. [14]
For a certain choice of parameter the Fourier transform between $L^2$ spaces
is upgraded to a linear isometry equivalence. [15]

## Lean References

1. Physlib/SpaceAndTime/WaveVectorSpace/Basic.lean — `WaveVectorSpace`
2. Physlib/SpaceAndTime/WaveVectorSpace/Basic.lean — `instZero`, `instModuleReal`
3. Physlib/SpaceAndTime/WaveVectorSpace/Basic.lean — `instNormedAddCommGroup`,
   `instInnerProductSpaceReal`, `equivEuclideanSpace`
4. Physlib/SpaceAndTime/WaveVectorSpace/Basic.lean — `basis`, `coord`, `coordCLM`
5. Physlib/SpaceAndTime/WaveVectorSpace/Basic.lean — `instCarriesDimension`
6. Physlib/SpaceAndTime/WaveVectorSpace/Derivatives/Basic.lean — `deriv`, `deriv_add`,
   `deriv_const_smul`, `deriv_smul`, `deriv_pow`
7. Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean — `pairingCLM`
8. Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean — `WaveVectorSpace.dual`, `Space.dual`
9. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/Basic.lean —
   `fourierIntegral`, `fourierIntegralInv`
10. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/Basic.lean — `fderiv_fourierIntegral`,
   `fderiv_fourierIntegralInv`, `deriv_fourierIntegral`, `deriv_fourierIntegralInv`,
   `fourierIntegral_fderiv`, `fourierIntegralInv_fderiv`, `fourierIntegral_deriv`,
   `fourierIntegralInv_deriv`
11. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/Basic.lean —
   `fourierIntegralInv_fourierIntegral_eq`, `fourierIntegral_fourierIntegralInv_eq`
12. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/Basic.lean — `differentiable_fourierIntegral`,
   `differentiable_fourierIntegralInv`, `contDiff_fourierIntegral`, `contDiff_fourierIntegralInv`
13. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/SchwartzMap.lean — `fourierSchwartz`,
   `fourierSchwartzInv`, `fourierSchwartzEquiv`
14. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/L2Space.lean — `fourierL2`,
   `inner_fourierL2_fourierL2`, `inner_fourierL2_symm_fourierL2_symm`
15. Physlib/SpaceAndTime/WaveVectorSpace/Fourier/L2Space.lean — `fourierL2ₗᵢ`,
   `toContinuousLinearEquiv_fourierL2ₗᵢ`

## References

1. Space API map — Physlib/SpaceAndTime/Space/API-map.md
