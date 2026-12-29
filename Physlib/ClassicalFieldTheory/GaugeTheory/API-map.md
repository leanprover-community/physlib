# Gauge theory

## Abstract

A gauge theory is a type of field theory in which the Lagrangian is invariant under certain local
transformations. These local transformations are dependent on the spacetime point, and are formally
defined in terms of a principal bundle with the gauge group as its fiber. The matter fields carry
representations of the gauge group, and formally live in associated vector bundles. The gauge
field is a connection on the principal bundle. Common examples include electromagnetism, where the
gauge group is `U(1)`, and the Standard Model of particle physics, where the gauge group
is `SU(3) × SU(2) × U(1)`.

## Content (Alpha)

### Geometric formulation

Geometrically, a gauge theory is described in terms of a principal bundle with the gauge group G
as its fiber, whose gauge transformations are the continuous, fiber-preserving maps of the bundle
that commute with the right action of G. [19] Gauge transformations form a group. [20] For a
smooth principal bundle whose structure group is a Lie group, the total space is a smooth manifold
carrying fundamental vertical vector fields [31], and the gauge field is a principal connection —
a smooth Lie-algebra-valued one-form on the total space whose kernel defines a right-invariant
horizontal distribution. [32] The smooth gauge transformations form a subgroup acting on principal
connections by inverse pullback, transforming local gauge potentials along any smooth section by
A ↦ Ad_U A − U^* θ_R. [33] The curvature of the gauge field is a Lie-algebra-valued two-form Ω
that transforms covariantly under gauge transformations, vanishes for the trivial connection, and
satisfies Cartan's structure equation Ω(v, w) = dω(v, w) + ⁅ω(v), ω(w)⁆. [41]

On any trivial principal bundle over a base manifold, gauge transformations are identified with
continuous maps from the base to the structure group [23], and smooth gauge transformations with
smooth maps. [39] A smooth principal connection on the trivial bundle is determined by its
restriction to the identity section, a smooth Lie-algebra-valued one-form — the gauge potential
A. [22] Transporting the connection by a smooth gauge transformation U and restricting again
defines an action on potentials given by A ↦ Ad_U A − U^* θ_R. [40] Pulling the curvature back
along the identity section defines the Yang–Mills field strength
F_A(v, w) = dA(v, w) + ⁅A(v), A(w)⁆. It transforms covariantly as F_{U • A} = Ad_U ∘ F_A
and vanishes for zero and pure-gauge potentials. [42]

Over Minkowski spacetime we take a global gauge group as structure group, so gauge transformations
and potentials on the trivial bundle are smooth matrix-valued fields on spacetime. [21] Under its
real analytic matrix Lie group structure, the geometric action reduces to the matrix gauge
transformation law A ↦ U A U⁻¹ − (∂U) U⁻¹ [24], and the field strength reduces to
F_A(v, w) = ∂_v A(w) − ∂_w A(v) + [A(v), A(w)] transforming as F_{U • A} = U F_A U⁻¹. [43] For a
unitary gauge group A is anti-Hermitian, so a = −i A is Hermitian [25], transforms as
a ↦ U a U⁻¹ + i (∂U) U⁻¹ [26], and has Hermitian physics field strength
(-i) F_A(v, w) = ∂_v a(w) − ∂_w a(v) + i [a(v), a(w)]. [43]

### Local formulation

Despite the geometric formulation being global, in practice gauge theories are often described
locally. This local formulation is what is commonly used in physics, particularly in the context of
electromagnetism and the Standard Model. Here one is much less reliant on certain choices one
has to make regarding for example the regularity of the fields associated with the principal bundle.

#### The abelian theory

In electromagnetism the gauge field is the electromagnetic potential {1}, a Lorentz-vector-valued
field on spacetime, and its field strength is built from that potential. [2][3] A gauge
transformation shifts the potential by the gradient of a scalar {2}, and the pure-gauge potential is
the shift of zero. [4] Gauge transformations leave the field strength invariant. [5] In particular a
pure-gauge potential has vanishing field strength, and this relies on raising the index of the
gradient with the Minkowski metric: the bare gradient of a scalar can have nonzero field
strength. [6] Gauge transformations compose: the trivial shift is the identity and successive shifts
add. [7] They commute with the action of the Lorentz group. [8]

#### Global gauge groups

We define a global gauge group of a gauge theory as a closed group of invertible complex matrices,
a matrix Lie group, whose elements are the global gauge transformations. [15] By the Matrix Closed
Subgroup Theorem, every such group carries a real analytic Lie group structure modelled on its Lie
algebra, for which smoothness of a map into the group is equivalent to entrywise smoothness. [38]
A group cut out of the matrices by closed conditions, such as unitarity or a fixed determinant, is
built from the closed submonoid those conditions define. For unitary conditions an invertible matrix
lies in the group exactly when it satisfies them. [16] SU(n) is such a group, the special unitary
n × n matrices acting on the n components of a field in the fundamental representation. [17] U(1)
is the group of unitary 1 × 1 matrices, the phases acting on a charged field. [27] The product of
two global gauge groups is the group of block-diagonal matrices diag(g₁, g₂), with g₁ and g₂ in
the two groups. [18]

The infinitesimal generators of a global gauge group G are the matrices X for which exp(t X) lies
in G for every real t. [34] They are closed under sums, real multiples and the commutator
[X, Y] = X Y − Y X, so they form a real Lie algebra with this bracket, the Lie algebra 𝔤 of
G. [35][36] For a unitary group, the generators X are anti-Hermitian. In physics, one often
works with the Hermitian generators −i X instead. [37]

#### Gauge jets

A local Lagrangian sees a gauge transformation only through its action on the fields and finitely
many of their derivatives at a point x, and so only through its Taylor series at x, its jet. For a
global gauge group G with Lie algebra 𝔤, a Lie algebra jet is a matrix of formal Taylor series whose
derivatives at x all lie in 𝔤, and these jets form a Lie algebra 𝔤_J over ℝ. [9] A gauge jet is an
invertible matrix of formal Taylor series U whose value at x lies in G and for which (∂_μ U) U⁻¹ is
a Lie algebra jet, and the gauge jets form a group G_J. [10] Evaluation at x is a homomorphism from
G_J to G, and a global gauge transformation g ∈ G gives a constant jet whose value at x is g. [11]
In the same way a Lie algebra jet has a value in 𝔤, and c ∈ 𝔤 gives a constant jet with value
c. [12]

When a gauge field transforms, the right Maurer–Cartan form ω_μ = (∂_μ U) U⁻¹ supplies the
inhomogeneous term. Its cocycle law describes how that term combines under successive gauge
transformations. [13] Its structure equation ∂_μ ω_ν − ∂_ν ω_μ = [ω_μ, ω_ν] says that a
pure-gauge field has vanishing field strength. [14]

On four-dimensional spacetime, taking the Taylor series at x defines a group homomorphism J
from the smooth gauge transformations, as smooth maps from spacetime to G, to G_J. The jet J(U) has
value U(x) at x and Maurer–Cartan form ω_μ(J(U)) = J((∂_μ U) U⁻¹). [29]

Each component A_μ of a smooth gauge potential gives a Lie algebra jet J(A_μ). Transforming
the potential by U and then taking its jet gives the same result as transforming the jet by
J(U): J(A_μ) ↦ J(U) J(A_μ) J(U)⁻¹ − ω_μ(J(U)). [30] Likewise, taking the Taylor series of the
geometric field strength gives a Lie algebra jet J(F_{μν}) = ∂_μ J(A_ν) − ∂_ν J(A_μ) +
[J(A_μ), J(A_ν)] that intertwines gauge covariance with the adjoint jet representation. [44]

Every formal complex Taylor series is the Taylor series at x of a smooth complex-valued function
on spacetime, by Borel's theorem. [TODO] For U(1) and SU(n), taking Taylor series identifies the
smooth local gauge transformations, modulo agreement of all derivatives at x, with the gauge
jets. [TODO] Progress on this identification is tracked in a GitHub issue {6}.

#### The Standard Model gauge group

The Standard Model gauge group {3} is SU(3) × SU(2) × U(1), with its projections onto the three
factors and a central discrete subgroup of sixth roots of unity. [1] Its elements act on
ℂ³ ⊕ ℂ² ⊕ ℂ by the block-diagonal matrices diag(g₃, g₂, u), which form a global gauge group. [28]

#### The non-abelian theory

A general gauge theory {4} admits an arbitrary Lie group as its structure group. [32][33] Its
gauge field takes values in the Lie algebra of that group. [22][32] Matter fields carry a
gauge-covariant derivative with a definite transformation law. [TODO] The gauge field has a
Yang–Mills curvature. [41][42][43] That curvature transforms covariantly under gauge
transformations. [41][42][43][44] The Yang–Mills action yields the Yang–Mills field equations.
[TODO] A gauge field determines parallel transport along paths and holonomy around loops. [TODO]
Progress on this API is tracked in a GitHub issue {5}.

## Lean References

1. Physlib/Particles/StandardModel/GaugeGroup/Basic.lean — `GaugeGroupI`, `GaugeGroupI.toSU3`,
   `GaugeGroupI.toSU2`, `GaugeGroupI.toU1`, `gaugeGroupℤ₆SubGroup`
2. Physlib/Electromagnetism/Kinematics/EMPotential.lean — `ElectromagneticPotential`
3. Physlib/Electromagnetism/Kinematics/FieldStrength.lean — `toFieldStrength`
4. Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean — `ofGradient`,
   `gaugeTransform`, `gaugeTransform_apply`
5. Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean — `toFieldStrength_gaugeTransform`,
   `toFieldStrength_eval_gaugeTransform`
6. Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean — `toFieldStrength_ofGradient`,
   `toFieldStrength_eval_bareGradient_inl_inr`, `toFieldStrength_bareGradient_ne_zero`
7. Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean — `gaugeTransform_zero`,
   `gaugeTransform_gaugeTransform`, `ofGradient_add`, `ofGradient_zero`
8. Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean — `ofGradient_equivariant`,
   `gaugeTransform_equivariant`
9. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/LieAlgebra/Jet.lean —
   `GlobalGaugeGroup.jetLieAlgebra`, `GlobalGaugeGroup.jetLieSubalgebra`
10. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/GaugeJetGroup.lean —
   `GlobalGaugeGroup.gaugeJetGroup`
11. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/GaugeJetGroup.lean —
   `GlobalGaugeGroup.evalGaugeJet`, `GlobalGaugeGroup.gaugeJetOfConstant`,
   `GlobalGaugeGroup.evalGaugeJet_gaugeJetOfConstant`
12. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetOperations.lean —
   `GlobalGaugeGroup.evalLie`, `GlobalGaugeGroup.ofConstantLie`,
   `GlobalGaugeGroup.evalLie_ofConstantLie`
13. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetOperations.lean —
   `GlobalGaugeGroup.maurerCartan_cocycle`
14. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetOperations.lean —
   `GlobalGaugeGroup.maurerCartan_structure`
15. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Basic.lean — `GlobalGaugeGroup`
16. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Basic.lean —
   `GlobalGaugeGroup.ofSubmonoid`, `GlobalGaugeGroup.mem_ofSubmonoid_iff`,
   `GlobalGaugeGroup.mem_ofSubmonoid_iff_of_star_mem`
17. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/SU.lean — `GlobalGaugeGroup.SU`,
   `GlobalGaugeGroup.mem_SU_iff`, `GlobalGaugeGroup.SU.star_mul_self_val`,
   `GlobalGaugeGroup.SU.groupEquiv`
18. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Prod.lean — `GlobalGaugeGroup.prod`,
   `GlobalGaugeGroup.mem_prod_iff`, `GlobalGaugeGroup.prodGroupEquiv`
19. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/GaugeTransform.lean —
   `GaugeTheory.GaugeTransform`
20. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/GaugeTransform.lean —
   `GaugeTheory.GaugeTransform.instGroup`
21. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Connection.lean —
   `GlobalGaugeGroup.contDiff_val`, `GlobalGaugeGroup.contDiff_gaugePotential_val`
22. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Trivial.lean —
   `GaugeTheory.GaugePotential`, `GaugeTheory.PrincipalConnection.trivialPotential`,
   `GaugeTheory.GaugePotential.toPrincipalConnection`,
   `GaugeTheory.PrincipalConnection.trivialPotentialEquiv`
23. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/GaugeTransform.lean —
   `GaugeTheory.GaugeTransform.ofContinuousMap`, `GaugeTheory.GaugeTransform.trivialEquiv`
24. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Connection.lean —
   `GlobalGaugeGroup.rightMaurerCartan_val`, `GlobalGaugeGroup.gaugePotential_smul_form_val`
25. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Connection.lean —
   `GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_val`
26. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Connection.lean —
   `GlobalGaugeGroup.neg_I_smul_gaugePotential_smul_form_val`
27. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/U1.lean — `GlobalGaugeGroup.U1`,
   `GlobalGaugeGroup.mem_U1_iff_mem_unitaryGroup`, `GlobalGaugeGroup.U1.groupEquiv`
28. Physlib/Particles/StandardModel/GaugeGroup/GlobalGaugeGroup.lean —
   `StandardModel.globalGaugeGroup`, `StandardModel.gaugeGroupEquiv`,
   `StandardModel.gaugeGroupEquiv_val`
29. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetMap.lean —
   `GlobalGaugeGroup.gaugeJetAt`, `GlobalGaugeGroup.evalGaugeJet_gaugeJetAt`,
   `GlobalGaugeGroup.maurerCartan_gaugeJetAt`
30. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetMap.lean —
   `GlobalGaugeGroup.potentialJetAt`, `GlobalGaugeGroup.potentialJetAt_smul`
31. PhyslibAlpha/Mathematics/TauCeti/Geometry/Manifold/FiberBundle/Principal.lean —
   `TauCeti.PrincipalBundle.contMDiffFiberBundle_iff`,
   `TauCeti.PrincipalBundle.contMDiff_op_smul`,
   `TauCeti.PrincipalBundle.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one`
32. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Connection.lean —
   `GaugeTheory.PrincipalConnection.fundamentalVectorField`, `GaugeTheory.PrincipalConnection`,
   `GaugeTheory.PrincipalConnection.horizontalSubspace`,
   `GaugeTheory.PrincipalConnection.pullbackPotential`,
   `GaugeTheory.PrincipalConnection.pullbackPotential_smul`,
   `GaugeTheory.PrincipalConnection.trivial`
33. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/GaugeAction.lean —
   `GaugeTheory.smoothGaugeTransforms`,
   `GaugeTheory.PrincipalConnection.instMulActionSmoothGaugeTransforms`,
   `GaugeTheory.PrincipalConnection.pullbackPotential_smul_gauge`
34. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/LieAlgebra/Basic.lean —
   `GlobalGaugeGroup.mem_lieAlgebra_iff`
35. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/LieAlgebra/Basic.lean —
   `GlobalGaugeGroup.lieAlgebra`, `GlobalGaugeGroup.commutator_mem_lieAlgebra`
36. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/LieAlgebra/Basic.lean —
   `GlobalGaugeGroup.lieAlgebra`, `GlobalGaugeGroup.lieAlgebra_coe_bracket`
37. Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/LieAlgebra/Basic.lean —
   `GlobalGaugeGroup.star_eq_neg_of_mem_lieAlgebra`
38. PhyslibAlpha/Mathematics/Geometry/Manifold/LieGroup/MatrixClosedSubgroup.lean —
   `Matrix.ClosedSubgroupLieAlgebra`, `Matrix.ClosedSubgroup.instLieGroup`,
   `Matrix.ClosedSubgroup.contMDiff_iff_entries`, `Matrix.ClosedSubgroup.lieMatrix`,
   `Matrix.ClosedSubgroup.lieMatrix_mem`, `Matrix.ClosedSubgroup.mfderiv_coe_one`
39. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Trivial.lean —
   `GaugeTheory.smoothGaugeTransforms.trivialEquiv`
40. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Trivial.lean —
   `GaugeTheory.GaugePotential.instMulActionSmoothMap`, `GaugeTheory.GaugePotential.smul_form`,
   `GaugeTheory.PrincipalConnection.trivialPotential_smul`,
   `GaugeTheory.GaugePotential.toPrincipalConnection_smul`
41. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Curvature.lean —
   `GaugeTheory.PrincipalCurvature`, `GaugeTheory.FieldStrength`,
   `GaugeTheory.PrincipalConnection.curvature`, `GaugeTheory.PrincipalConnection.curvature_smul`,
   `GaugeTheory.PrincipalConnection.pullbackCurvature`,
   `GaugeTheory.PrincipalConnection.pullbackCurvature_smul_gauge`,
   `GaugeTheory.PrincipalConnection.curvature_trivial`,
   `GaugeTheory.PrincipalConnection.curvature_eq_mextDeriv_add_bracket`,
   `GaugeTheory.PrincipalConnection.pullbackCurvature_eq_mextDeriv_add_bracket`
42. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/PrincipalBundle/Trivial.lean —
   `GaugeTheory.GaugePotential.fieldStrength`, `GaugeTheory.GaugePotential.fieldStrength_smul`,
   `GaugeTheory.GaugePotential.fieldStrength_pureGauge`,
   `GaugeTheory.GaugePotential.fieldStrength_eq_mextDeriv_add_bracket`
43. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/FieldStrength.lean —
   `GlobalGaugeGroup.gaugePotential_fieldStrength_val`,
   `GlobalGaugeGroup.contDiff_gaugePotential_fieldStrength_val`,
   `GlobalGaugeGroup.gaugePotential_fieldStrength_smul_val`,
   `GlobalGaugeGroup.neg_I_smul_gaugePotential_fieldStrength_val`,
   `GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_fieldStrength_val`
44. PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/JetMap.lean —
   `GlobalGaugeGroup.fieldStrengthJetAt`, `GlobalGaugeGroup.evalLie_fieldStrengthJetAt`,
   `GlobalGaugeGroup.fieldStrengthJetAt_eq`, `GlobalGaugeGroup.fieldStrengthJetAt_smul`

## References

1. Electromagnetic Potential API map — Physlib/Electromagnetism/Kinematics/API-map.md
2. Wikipedia, Mathematical descriptions of the electromagnetic field, [Gauge freedom](https://en.wikipedia.org/wiki/Mathematical_descriptions_of_the_electromagnetic_field#Gauge_freedom)
3. Standard Model gauge group API map — Physlib/Particles/StandardModel/GaugeGroup/API-map.md
4. Wikipedia, Gauge theory, <https://en.wikipedia.org/wiki/Gauge_theory>
5. Physlib GitHub issue #859, <https://github.com/leanprover-community/physlib/issues/859>
6. Physlib GitHub issue #1978, <https://github.com/leanprover-community/physlib/issues/1978>
