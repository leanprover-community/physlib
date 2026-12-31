# General Relativity

## Abstract (Alpha)

General Relativity describes gravitation as the curvature of a four-dimensional Lorentzian
spacetime whose metric is the fundamental dynamical field. This API formalises the coordinate form
of that geometry for an explicit metric together with its inverse on a chart: the Levi-Civita
Christoffel symbols, the Riemann curvature tensor with its algebraic symmetries, the Ricci tensor
and scalar obtained by contracting it, the Einstein tensor and its trace, the field equations in
vacuum and with matter, and the Kretschmann curvature invariant. These constructions use
coordinate differentiation and combinatorial identities.

## Content (Alpha)

### Coordinate differentiation and discrete foundations

Curvature identities are proved by differentiating metric components along the coordinate
directions of a spacetime chart, and the map records the calculus this needs. One route is a
coordinate derivative of a function defined as the Fréchet derivative along the corresponding
Lorentz basis vector: it agrees with the ordinary one-variable derivative of the slice through the
point, is additive, commutes with constant scalars, obeys the product, quotient and sum rules,
vanishes on functions constant in a neighbourhood of the point, respects pointwise and local
equality of functions, commutes with the derivative in another coordinate direction, and inherits
continuity and differentiability from the regularity of the slices [1]. The same rules are stated
pointwise for the spacetime partial derivative as it is used on a chart: it respects local equality
of scalar fields, vanishes on a constant field, is additive and obeys the Leibniz rule, is linear
over finite sums, differentiates the first partial derivatives of a twice continuously
differentiable field, and its mixed second partial derivatives commute for such a field [2]. A second difference along a coordinate direction is also
recorded, together with the statement that its limit is the second derivative at the point whenever
the first difference has a limit [3]. Because the inverse metric is a pointwise matrix inverse, the
differentiation rules for determinants, adjugates and inverses of matrices are part of the layer
[4], as are the inverses of the two-index swap and the three-index cyclic reindexings of tensors,
which undo index relabellings [5]. Two combinatorial devices complete the foundations: the
generalized Kronecker delta as a signed sum over permutations of five indices [6], and the discrete
divergence of a function on a graph paired with its finite difference through a summation-by-parts
identity [7].

### Metric geometry

A spacetime metric on a chart carries a covariant metric field, its contravariant inverse, and the
domain on which the two contract to the Kronecker delta, with symmetry of the metric stored as a
field of the structure [8]{4}. In the standard basis the component matrices are inverses on
this domain, so the inverse metric is symmetric there. At an interior point of the domain,
if all metric components are differentiable, so are the inverse metric components [8].
At any point of the domain, lowering a vector's components with the metric and raising them
again with the inverse metric returns the vector. In $d$ spatial dimensions the trace of the
metric is $1+d$, so the trace of $a T + b g$ is $a$ times the trace of $T$ plus $b(1+d)$ [8].
A constant metric and the four-dimensional Minkowski metric of signature (−, +, +, +) are
built from mutually inverse component tensors and serve as flat reference backgrounds [8].

### Christoffel symbols

The Levi-Civita connection of a coordinate metric is described by Christoffel symbols of the second
kind, the symmetric combination of first derivatives of the metric contracted against the inverse
metric [9]. The defining formula is recorded, the symbols are symmetric in their lower indices,
reduce to a single term when a row of the inverse metric is diagonal at the point, depend only on
the metric in a neighbourhood of the point, are differentiable at interior points of the regular
domain, and vanish identically for a locally constant metric. Contracting the symbols against the
metric reproduces half of the combination of metric derivatives that defines them, and metric
compatibility — the covariant derivative of the metric vanishing in components — is proved from
that identity, which singles out the Levi-Civita connection among the metric connections [9]{3}.

### Riemann curvature

The curvature of the coordinate metric is first defined in mixed components by the standard
combination of derivatives of the Christoffel symbols and products of two of them, and then packaged
as a tensor [10]. It agrees with the curvature of the same connection read as a general torsion-free
connection, is antisymmetric in its last pair of indices, satisfies the first Bianchi identity, and
vanishes for a locally constant metric. Lowering the upper index with the metric gives the
all-covariant curvature, and contracting that with the inverse metric recovers the mixed
curvature; the covariant form is antisymmetric in its last pair, antisymmetric in its first pair,
symmetric under exchange of the two pairs, obeys the first Bianchi identity, and again vanishes for
a locally constant metric [11]. A regular twice-differentiable metric is then packaged as an
algebraic Riemann tensor, with a version valid for a merely continuous metric that returns the flat
tensor for a constant metric, and the Minkowski metric is checked to be flat [12]. The algebraic
tensor itself carries antisymmetry in its last pair, symmetry under exchange of the index pairs, and
the first Bianchi identity as fields; antisymmetry in the first pair, vanishing on a repeated
index, the mixed-index swap, and the interdependence of these symmetry conditions are derived from
them, and a tensor with antisymmetric components is built back from those components [13]{1}. The
same construction is carried out for an arbitrary torsion-free connection, with its component
formula, its antisymmetry and Bianchi identity, its insensitivity to the connection away from the
point, and the vanishing of the curvature of the zero connection [14].

### Ricci curvature and Ricci scalar

The Ricci tensor is the trace of the curvature over one index of each pair, packaged as a symmetric
covariant two-tensor with its component API, its symmetry as a field, and its flat instance [15].
Contracting a Riemann tensor against an inverse metric gives the Ricci components, which are
symmetric when the inverse metric is and which collapse to the diagonal for a diagonal inverse
metric; the contraction is packaged both directly from a Riemann tensor and from a metric together
with its inverse, and it vanishes on the flat Riemann tensor [16]. The Ricci scalar is the trace of
the Ricci tensor against the inverse metric. It is defined from a Riemann tensor with an inverse
metric, with its component formula, its invariance under swapping the contracted pair, its diagonal
form and its vanishing on flat curvature [17]. At the level of a coordinate metric the same objects
come from the Christoffel symbols: the Ricci components are the contraction of the mixed curvature,
are symmetric on the regular domain, agree with the contraction of the covariant curvature, have an
explicit formula in the metric, and vanish for a locally constant metric; they are packaged as a
symmetric Ricci tensor together with both directions of the bridge between the two presentations
[18]. The coordinate Ricci scalar is the double contraction of the inverse metric with the Ricci
components, agrees with the scalar built from a Riemann tensor and an inverse metric, equals the
double contraction against the symmetric Ricci tensor, reduces to a single sum for a diagonal
inverse metric, and vanishes for a locally constant metric [19].

### Einstein tensor and the vacuum equations

The Einstein tensor is the trace reversal of the Ricci tensor, packaged as a symmetric covariant
two-tensor with its component API, its symmetry as a field, and its flat instance [20]. From a
Riemann tensor together with a metric and its inverse it is built as the Ricci tensor minus one
half the Ricci scalar times the metric, with the expected symmetry, a basis representation, a
bridge to the packaged tensor, and vanishing on flat curvature [21]. At the level of a coordinate
metric the Einstein components come from the Ricci components and the Ricci scalar, with the same
symmetry, a component bridge to the Riemann construction, and vanishing for a locally constant
metric; contracting two copies of a vector that is null for the metric against the Einstein tensor
reproduces the same contraction against the Ricci tensor, which is the form in which the weak
energy condition implies the null convergence condition [24]. Contracting the Einstein components
against the inverse metric gives one minus half of one plus the number of spatial dimensions, times
the Ricci scalar, and the same contraction for the Einstein tensor shifted by a cosmological
constant term adds the constant times one plus the number of spatial dimensions [22]. In three
spatial dimensions the contraction of the Einstein tensor is minus the Ricci scalar, so the vacuum
Einstein equation is equivalent to Ricci flatness, and the equation with a cosmological constant is
equivalent to the Einstein-space condition that the Ricci tensor be the constant times the metric,
with scalar curvature four times the constant [23]{2}.

### Einstein field equation with matter

The four-dimensional Einstein field equation holds at a point of the metric domain when
$G_{\mu\nu} + \Lambda g_{\mu\nu} = \kappa T_{\mu\nu}$, with $\kappa = 8\pi G/c^4$.
The cosmological constant $\Lambda$ has dimension $L^{-2}$, Newton's constant $G$ has dimension
$L^3 M^{-1} T^{-2}$ and $c$ is the speed of light. The covariant stress-energy components use
the same chart as the metric [27]{3}.

The coupling $\kappa$ has dimension $L^{-1} M^{-1} T^2$. Converting $G$ and $c$ to new units
before computing $\kappa$ gives the same result as converting $\kappa$ directly [28].
When $G \ne 0$, the coupling is nonzero [28]. The field equation then forces the source
components to be symmetric at interior points where the metric is twice continuously
differentiable [27].

In any spacetime dimension the inverse metric gives the stress-energy trace
$T = g^{\mu\nu}T_{\mu\nu}$ [29]. In four dimensions, contracting the field equation gives
$R = 4\Lambda - \kappa T$. A trace-free source therefore gives $R = 4\Lambda$ [30].

Substituting the trace back into the field equation gives the equivalent trace-reversed form
$R_{\mu\nu} = \kappa (T_{\mu\nu} - \frac{1}{2} T g_{\mu\nu}) + \Lambda g_{\mu\nu}$.
Contracting this equation recovers the same scalar curvature [31]. When every source component
vanishes at the point, the field equation reduces to the vacuum condition
$R_{\mu\nu} = \Lambda g_{\mu\nu}$ [31][23].

For a fixed pair of indices, let $D$ be the dimension of the metric component. The corresponding
Einstein tensor component has dimension $D L^{-2}$ and the stress-energy component has dimension
$D M L^{-1} T^{-2}$. The component equation is invariant under changes of units for any $D$ [32].
The trace of the metric is the dimensionless number $4$, so the same argument with $D = 1$
gives unit invariance of the scalar trace equation [33].
Both results apply to a solution at a point in the original chart [34].

### Kretschmann scalar

The Kretschmann scalar is the full contraction of the curvature with itself, a quadratic invariant
of the curvature that is unchanged by a change of coordinates. It is defined from a Riemann tensor
with an inverse metric, has the expected component formula, and vanishes on flat curvature [25]. For
a coordinate metric it is defined from the mixed curvature components and the inverse metric,
agrees with the value computed from the Riemann tensor packaged from the metric, and vanishes for a
locally constant metric [26].

### Roadmap

A general static spherically symmetric metric with an arbitrary radial metric function, together
with its coordinate Christoffel symbols and its closed-form Riemann, Ricci and Einstein curvature,
is a planned extension of this API. [TODO]

The maximal development of initial data — the globally hyperbolic development of a solution of the
Einstein constraint equations — is a planned extension of this API. [TODO]

## Lean References

1. PhyslibAlpha/Mathematics/Calculus/CoordDeriv.lean — `coordDeriv`, `coordDeriv_eq_deriv_update`,
   `coordDeriv_of_hasDerivAt`, `coordDeriv_const`, `coordDeriv_congr`, `coordDeriv_congr_nhds`,
   `coordDeriv_eq_fderiv`, `coordDeriv_comm`, `coordDeriv_add`, `coordDeriv_sub`,
   `coordDeriv_const_mul`, `coordDeriv_sum`, `coordDeriv_mul`, `coordDeriv_div`,
   `contDiffAt_coordDeriv`, `coordDeriv_differentiableAt`
2. PhyslibAlpha/SpaceAndTime/SpaceTime/Derivatives.lean — `SpaceTime.deriv_congr_nhds`,
   `SpaceTime.deriv_const_at`, `SpaceTime.deriv_add_at`, `SpaceTime.deriv_mul_at`,
   `SpaceTime.deriv_sum_at`, `SpaceTime.deriv_differentiableAt`, `SpaceTime.deriv_comm_at`
3. PhyslibAlpha/Mathematics/Analysis/SecondDifference.lean — `GeneralRelativity.secondDifference`,
   `GeneralRelativity.secondDifference_tendsto`,
   `GeneralRelativity.secondDifference_tendsto_of_tendsto_site`
4. PhyslibAlpha/Mathematics/Calculus/MatrixDeriv.lean — `DifferentiableAt.matrix_det`,
   `DifferentiableAt.matrix_adjugate`, `DifferentiableAt.matrix_inv`
5. Physlib/Relativity/Tensors/Reindexing.lean — `IsReindexing.inv_eq_of_rightInverse`,
   `IsReindexing.inv_eq_self_of_involutive`, `IsReindexing.inv_swap_two_eq`,
   `IsReindexing.inv_cycle_last_three_eq`
6. PhyslibAlpha/Mathematics/GeneralizedKronecker.lean —
   `GeneralizedKronecker.generalizedKroneckerDelta_eq_zero_of_lt`,
   `GeneralizedKronecker.generalizedKroneckerDelta_five_eq_sum_perm`
7. PhyslibAlpha/Mathematics/GraphDivergence.lean — `GraphDivergence.discreteDivergence`,
   `GraphDivergence.sum_link_mul_difference`
8. PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean — `CoordinateMetric`,
   `CoordinateMetric.gComp`, `CoordinateMetric.ginvComp`, `CoordinateMetric.gMatrix`,
   `CoordinateMetric.ginvMatrix`, `CoordinateMetric.gComp_symm`, `CoordinateMetric.ofInvLeft`,
   `CoordinateMetric.const`, `CoordinateMetric.minkowski`, `CoordinateMetric.sum_g_mul_ginv`,
   `CoordinateMetric.sum_ginv_mul_g`, `CoordinateMetric.sum_ginvComp_mul_gComp`,
   `CoordinateMetric.sum_ginvComp_mul_add_gComp`,
   `CoordinateMetric.ginvMatrix_eq_inv`, `CoordinateMetric.ginv_symm`,
   `CoordinateMetric.ginvComp_differentiableAt`, `CoordinateMetric.contract_ginvComp_gComp`
9. PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean —
   `CoordinateMetric.christoffel`, `CoordinateMetric.christoffel_formula`,
   `CoordinateMetric.christoffel_symm`, `CoordinateMetric.christoffel_diag`,
   `CoordinateMetric.christoffel_differentiableAt`, `CoordinateMetric.christoffel_congr_nhds`,
   `CoordinateMetric.christoffel_const`, `CoordinateMetric.sum_christoffel_mul_g`,
   `CoordinateMetric.metric_compatibility`, `CoordinateMetric.metric_compatibility_nhds`
10. PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean — `CoordinateMetric.riemannComp`,
    `CoordinateMetric.riemannComp_formula`, `CoordinateMetric.riemann`,
    `CoordinateMetric.riemann_eq_riemannOfConnection`, `CoordinateMetric.riemannComp_skew_last`,
    `CoordinateMetric.riemann_first_bianchi`, `CoordinateMetric.riemann_const`
11. PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean —
    `CoordinateMetric.covariantRiemann`, `CoordinateMetric.covariantRiemannComp`,
    `CoordinateMetric.riemannComp_eq_sum_ginvComp_covariantRiemannComp`,
    `CoordinateMetric.covariantRiemannComp_skew_last`,
    `CoordinateMetric.covariantRiemannComp_skew_first`,
    `CoordinateMetric.covariantRiemannComp_pair_symm`,
    `CoordinateMetric.covariantRiemann_first_bianchi`, `CoordinateMetric.covariantRiemannComp_const`
12. PhyslibAlpha/Relativity/General/CoordinateMetric/ToRiemannTensor.lean —
    `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensorOfC2`,
    `CoordinateMetric.toRiemannTensorOfC2_eq_flat_of_const`,
    `CoordinateMetric.toRiemannTensorOfLocallyConst`,
    `CoordinateMetric.minkowski_toRiemannTensorOfC2_eq_flat`
13. Physlib/Relativity/General/Riemann/Basic.lean — `RiemannTensor`, `RiemannTensor.component`,
    `RiemannTensor.component_skew_last`, `RiemannTensor.component_skew_first`,
    `RiemannTensor.component_pair_symm`, `RiemannTensor.component_first_bianchi`,
    `RiemannTensor.component_eq_zero_of_repeated_first`,
    `RiemannTensor.component_eq_zero_of_repeated_last`,
    `RiemannTensor.swap_both_pairs`, `RiemannTensor.pair_symm_of_skew`, `RiemannTensor.ofSkew`,
    `RiemannTensor.flat`, `RiemannTensor.ext`
14. PhyslibAlpha/Relativity/General/Riemann/OfConnection.lean —
    `GeneralRelativity.riemannOfConnection`, `GeneralRelativity.riemannOfConnectionComp`,
    `GeneralRelativity.riemannOfConnectionComp_formula`,
    `GeneralRelativity.riemannOfConnectionComp_skew_last`,
    `GeneralRelativity.riemannOfConnectionComp_first_bianchi`,
    `GeneralRelativity.riemannOfConnectionComp_congr`,
    `GeneralRelativity.riemannOfConnectionComp_zero`
15. PhyslibAlpha/Relativity/General/Ricci/Basic.lean — `RicciTensor`, `RicciTensor.comp`,
    `RicciTensor.comp_symm`, `RicciTensor.flat`, `RicciTensor.ext`
16. PhyslibAlpha/Relativity/General/Ricci/OfRiemann.lean —
    `GeneralRelativity.ricciOfRiemannComp`, `GeneralRelativity.ricciOfRiemannComp_def`,
    `GeneralRelativity.ricciOfRiemannComp_symm`,
    `GeneralRelativity.ricciTensorOfRiemannTensor`,
    `GeneralRelativity.ricciTensorOfRiemannTensor_swap`,
    `GeneralRelativity.ricciTensorOfRiemann`, `GeneralRelativity.ricciTensorOfRiemann_tensor`,
    `GeneralRelativity.ricciOfRiemannComp_eq_diag`, `GeneralRelativity.ricciOfRiemannComp_flat`
17. PhyslibAlpha/Relativity/General/Ricci/Scalar.lean —
    `GeneralRelativity.ricciScalarOfRiemann`, `GeneralRelativity.ricciScalarOfRiemann_def`,
    `GeneralRelativity.ricciScalarOfRiemann_eq_sum_ginvComp_comp`,
    `GeneralRelativity.ricciScalarOfRiemann_comp_swap`,
    `GeneralRelativity.ricciScalarOfRiemann_eq_diag`, `GeneralRelativity.ricciScalarOfRiemann_flat`
18. PhyslibAlpha/Relativity/General/CoordinateMetric/Ricci.lean — `CoordinateMetric.ricciComp`,
    `CoordinateMetric.ricciComp_def`, `CoordinateMetric.ricciComp_eq_ricciOfRiemannComp`,
    `CoordinateMetric.ricciComp_symm`, `CoordinateMetric.ricciTensor`,
    `CoordinateMetric.ricciTensor_comp`, `CoordinateMetric.ricciComp_formula`,
    `CoordinateMetric.ricciComp_const`
19. PhyslibAlpha/Relativity/General/CoordinateMetric/RicciScalar.lean —
    `CoordinateMetric.ricciScalar`, `CoordinateMetric.ricciScalar_def`,
    `CoordinateMetric.ricciScalar_eq_ricciScalarOfRiemann`,
    `CoordinateMetric.ricciScalar_eq_sum_ginvComp_ricciTensor`, `CoordinateMetric.ricciScalar_eq_diag`,
    `CoordinateMetric.ricciScalar_const`
20. PhyslibAlpha/Relativity/General/Einstein/Basic.lean — `EinsteinTensor`, `EinsteinTensor.comp`,
    `EinsteinTensor.comp_symm`, `EinsteinTensor.flat`, `EinsteinTensor.ext`
21. PhyslibAlpha/Relativity/General/Einstein/OfRiemann.lean —
    `GeneralRelativity.einsteinOfRiemannComp`, `GeneralRelativity.einsteinOfRiemannComp_def`,
    `GeneralRelativity.einsteinOfRiemannComp_symm`,
    `GeneralRelativity.einsteinTensorOfRiemannTensor`,
    `GeneralRelativity.einsteinTensorOfRiemann`,
    `GeneralRelativity.einsteinTensorOfRiemann_tensor`,
    `GeneralRelativity.einsteinOfRiemannComp_flat`
22. PhyslibAlpha/Relativity/General/Einstein/Trace.lean —
    `CoordinateMetric.sum_ginvComp_mul_einsteinComp`,
    `CoordinateMetric.sum_ginvComp_mul_einsteinComp_add`,
    `CoordinateMetric.sum_ginvComp_mul_einsteinComp_three`
23. PhyslibAlpha/Relativity/General/Einstein/Vacuum.lean —
    `CoordinateMetric.ricciScalar_eq_zero_of_einsteinComp_eq_zero`,
    `CoordinateMetric.einsteinComp_eq_zero_iff_ricciComp_eq_zero`,
    `CoordinateMetric.einsteinComp_add_lambda_gComp_eq_zero_iff`
24. PhyslibAlpha/Relativity/General/CoordinateMetric/Einstein.lean —
    `CoordinateMetric.einsteinComp`, `CoordinateMetric.einsteinComp_def`,
    `CoordinateMetric.einsteinComp_eq_einsteinOfRiemannComp`, `CoordinateMetric.einsteinComp_symm`,
    `CoordinateMetric.einsteinTensor`, `CoordinateMetric.einsteinTensor_comp`,
    `CoordinateMetric.einsteinComp_const`, `CoordinateMetric.einsteinComp_null_contraction`
25. PhyslibAlpha/Relativity/General/Riemann/Kretschmann.lean —
    `GeneralRelativity.kretschmannOfRiemann`,
    `GeneralRelativity.kretschmannOfRiemann_def`,
    `GeneralRelativity.kretschmannOfRiemann_flat`
26. PhyslibAlpha/Relativity/General/CoordinateMetric/Kretschmann.lean —
    `CoordinateMetric.kretschmann`, `CoordinateMetric.kretschmann_def`,
    `CoordinateMetric.kretschmann_eq_kretschmannOfRiemann`, `CoordinateMetric.kretschmann_const`
27. PhyslibAlpha/Relativity/General/Einstein/FieldEquation.lean —
    `CoordinateMetric.EinsteinFieldEquationAt`,
    `CoordinateMetric.EinsteinFieldEquationAt.apply_eq_swap`
28. PhyslibAlpha/Relativity/General/Einstein/Coupling.lean —
    `GeneralRelativity.einsteinCoupling`, `GeneralRelativity.einsteinCoupling_val`,
    `GeneralRelativity.einsteinCoupling_val_ne_zero`,
    `GeneralRelativity.einsteinCoupling_scaleUnit`,
    `GeneralRelativity.einsteinCoupling_isDimensionallyCorrect`
29. PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean —
    `CoordinateMetric.stressEnergyTrace`, `CoordinateMetric.stressEnergyTrace_def`
30. PhyslibAlpha/Relativity/General/Einstein/FieldEquation.lean —
    `CoordinateMetric.EinsteinFieldEquationAt.ricciScalar_eq`,
    `CoordinateMetric.EinsteinFieldEquationAt.ricciScalar_eq_of_stressEnergyTrace_eq_zero`
31. PhyslibAlpha/Relativity/General/Einstein/FieldEquation.lean —
    `CoordinateMetric.ricciScalar_eq_of_ricciComp_eq`,
    `CoordinateMetric.einsteinFieldEquationAt_iff_ricciComp_eq`,
    `CoordinateMetric.einsteinFieldEquationAt_iff_ricciComp_eq_of_vacuum`
32. PhyslibAlpha/Relativity/General/Einstein/ComponentEquation.lean —
    `GeneralRelativity.EinsteinComponentEquation`,
    `GeneralRelativity.einsteinComponentEquation_isDimensionallyCorrect`
33. PhyslibAlpha/Relativity/General/Einstein/TraceEquation.lean —
    `GeneralRelativity.EinsteinTraceEquation`,
    `GeneralRelativity.einsteinTraceEquation_isDimensionallyCorrect`
34. PhyslibAlpha/Relativity/General/Einstein/FieldEquation.lean —
    `CoordinateMetric.EinsteinFieldEquationAt.einsteinComponentEquation_scaleUnit`,
    `CoordinateMetric.EinsteinFieldEquationAt.einsteinTraceEquation_scaleUnit`

## References

1. R. M. Wald, *General Relativity*, University of Chicago Press, 1984.
2. C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973.
3. S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019, 1997,
   https://arxiv.org/abs/gr-qc/9712019
4. B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983.
