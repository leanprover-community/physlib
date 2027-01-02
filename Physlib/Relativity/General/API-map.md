# General Relativity

## Abstract (Alpha)

General Relativity describes gravitation as the curvature of a four-dimensional Lorentzian
spacetime whose metric is the fundamental dynamical field. This API formalises the coordinate form
of that geometry for an explicit metric together with its inverse on a chart: the Levi-Civita
Christoffel symbols, the Riemann curvature tensor with its algebraic symmetries, the Ricci tensor
and scalar obtained by contracting it, the Einstein tensor and its trace, the field equations in
vacuum and with matter, and the Kretschmann curvature invariant. These constructions use
coordinate differentiation and combinatorial identities. Beyond this core, it develops the
covariant Hessian and d'Alembertian, conformal rescalings, linearized perturbations and
weak-field solutions. It also gives a shared layer for static diagonal charts and the static
spherical, spheroidal, paraboloidal, toroidal and hyperboloidal families, their curvature, the
Schwarzschild and Reissner–Nordström profiles, and Schwarzschild's incompressible fluid sphere
junction.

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

### Covariant Hessian and wave operator

The second covariant derivative of a scalar field subtracts the connection correction from the
second partial derivatives, and it is symmetric because the connection is torsion free. Contracting
it with the inverse metric gives the d'Alembertian, the curved-space wave operator [35]. For a
metric that is constant near the point the connection vanishes, so the covariant Hessian reduces
to the second partial derivatives. In flat spacetime the wave operator is the contraction of the
constant inverse Minkowski metric with those derivatives. It agrees with the covariant
d'Alembertian of the constant Minkowski metric, so formulas stated with the invariant contraction
specialize to the flat operator [36].

### The shared static diagonal chart layer

The static diagonal charts in this map share the time-time and radial profiles `-f` and `f⁻¹` and
the common angular scale profiles. Their common derivative lemmas and the `StaticDiagonal`
structure collect those computations once. The structure carries the four diagonal entries and
their reciprocals on the regular chart, gives the component functions and their contraction to the
Kronecker delta, and packages the chart as a `CoordinateMetric` [37]. The squares of covariant
Riemann components in orientations related to a stated one by curvature symmetries, and the
vanishing of a component with a repeated index in either pair, are also proved once for all these
charts [38]. The charged Reissner–Nordström profile `f(r) = 1 - 2M/r + Q²/r²`, with its first two
derivatives and regularity away from the origin, is shared by every chart of the charged family
[39].

### Conformal rescalings

Multiplying a coordinate metric by a nowhere-vanishing scalar factor gives a new `CoordinateMetric`
`φ g`, with inverse `φ⁻¹ g⁻¹` on the chart where `φ` does not vanish. This is the
Jordan-to-Einstein frame change and the setting for conformally flat spacetimes [40]. The
Levi-Civita connection of `f g` is the old connection plus a correction linear in `∂f/f`; for
`f = φ²` the correction gives the classical conformal connection formula, with the base connection
dropping out for a base metric constant near the point [41]. The null-cone condition
`g(v,v) = 0` is unchanged by a nonzero conformal factor, so the null cone is conformally invariant
[42]. For a conformal factor `φ²` over a general metric, the Ricci tensor, Ricci scalar and Einstein
tensor are computed in closed form. The scalar curvature is
`φ⁻² (R - 2 d □φ/φ + d(3 - d)|∂φ|²/φ²)`, and in four dimensions the gradient term vanishes,
giving the Einstein–Fokker identity `R = -6 □φ/φ³` [43][44]. The Einstein tensor of `φ² g` is the
trace reversal of that Ricci tensor, with the same four-dimensional simplification [45].

### Linearized gravity

A weak metric perturbation around Minkowski spacetime is a symmetric `(0,2)` field `h`, packaged as
a `MetricPerturbation` with component, `C²`, addition and scaling API [46]. Its first-order
Christoffel symbols use the flat inverse metric and first derivatives of `h` [47]; the first-order
Riemann tensor keeps only the derivatives of the connection and is antisymmetric in its last pair
[48]. Contracting gives the linearized Ricci tensor and scalar [49], and trace reversal gives the
linearized Einstein tensor [50]. The Minkowski trace of `h` and the trace-reversed perturbation
`h̄ = h - 2 η tr(h)/(d + 1)` are recorded together with the involution and symmetry properties of
trace reversal [51]. Away from matter the linearized Einstein tensor vanishes, and weak-field
vacuum solutions add and scale [52]. Infinitesimal coordinate changes shift `h` by a pure-gauge
perturbation `∂μ ξν + ∂ν ξμ`, and the linearized gauge transformation adds it [53]. The
first-order Christoffel symbols, Riemann and Ricci tensors, Ricci scalar and Einstein tensor are
all additive and homogeneous in the perturbation, so weak-field solutions superpose [54]. The
divergence of a trace-reversed perturbation and the Lorenz gauge condition `∂ⁱ h̄ᵢⱼ = 0` are
defined; in that gauge the field equations reduce to a wave equation with the flat d'Alembertian
[55]. Two explicit examples are included: the isotropic Newtonian perturbation `h = -2 Φ δ` with
diagonal components `-2 Φ` and vanishing off-diagonal components [56], and a transverse-traceless
plane gravitational wave travelling along `z`, with `+` and `×` polarizations, no component along
the propagation direction and zero trace [57].

### The static spherical chart

A static spherically symmetric metric is `diag(-f(r), f(r)⁻¹, r², r² sin²θ)`, parametrised by a
radial profile `f` on the chart `r ≠ 0`, `f(r) ≠ 0`, `sin θ ≠ 0`; it is packaged as a
`CoordinateMetric 3` there [58]. The chart records the coordinate derivatives of the metric
components [59], the nine nonvanishing Christoffel symbols in closed form [60], their coordinate
derivatives [61], and the complete Christoffel table as one closed-form function with agreement
against the computed symbols [62].

The Riemann curvature is computed in closed form from the Christoffel table [63]; its covariant
components satisfy the symmetries and vanishing patterns of the chart [64]. The Ricci components
and Ricci scalar follow from the trace [65], and the Einstein tensor gives the two independent
vacuum equations `r f' + f = 1` and `r f'' + 2 f' = 0` [66]. The Kretschmann scalar is prepared as
a sum over the surviving covariant components [67] and evaluated to
`K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴` [68].

The Schwarzschild profile `f = 1 - 2M/r`, with its derivatives and vanishing off-diagonal curvature,
is checked against the chart [69]; the Reissner–Nordström profile is checked in the same chart
[70]. A profile carrying mass, charge and a cosmological constant,
`f = 1 - 2M/r + Q²/r² - Λr²/3`, is recorded with its Schwarzschild–de Sitter,
Reissner–Nordström and Schwarzschild slices and with its Einstein tensor components, which reduce
to `G + Λg = 0` when `Q = 0` [71].

### The static spheroidal chart

The prolate spheroidal chart uses coordinates `(t, ξ, η, φ)` with line element
`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² + a² sinh²ξ sin²η dφ²`. Its metric,
inverse, regular chart and packaging as a `CoordinateMetric 3` are defined together with the two
scales [72]. The derivatives of the coordinates, profile and scales are collected first [73], then
the metric-component derivatives [74], the nine nonvanishing Christoffel symbols [75], their
derivatives [76] and the complete Christoffel table [77].

The Riemann components are computed in closed form [78], and the covariant components that enter the
Kretschmann scalar are lowered from them [79]. The Ricci tensor and scalar are evaluated [80], as
are the Einstein components and their off-diagonal vanishing outside the `(ξ, η)` pair [81]. The
Kretschmann scalar is reduced to seven weighted squares [82] and evaluated in terms of `f`, `f'`
and `f''` [83]. The Reissner–Nordström profile is checked in this chart, including its Kretschmann
scalar and Einstein components [84].

### The static paraboloidal chart

The paraboloidal chart `(t, σ, τ, φ)` has line element
`ds² = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`. The metric, inverse, regular chart and
packaging are defined [85]. The chart records the coordinate derivatives [86], the ten nonvanishing
Christoffel symbols [87], their derivatives [88] and the complete Christoffel table [89].

The Riemann components are computed [90], and the covariant components and their vanishing patterns
are collected for the Kretschmann sum [91]. The Ricci tensor and scalar are evaluated [92], the
Einstein components are formed by trace reversal [93], and the Kretschmann scalar is reduced to
seven weighted squares [94] and evaluated [95]. The Reissner–Nordström profile is checked in this
chart, with its Kretschmann scalar and Einstein components [96].

### The static toroidal chart

The toroidal chart `(t, ξ, η, φ)` has line element
`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(cosh ξ - cos η)⁻² dη² + a² sinh²ξ (cosh ξ - cos η)⁻² dφ²`.
The metric, inverse, regular chart, conformal factor and packaging are defined [97]. The
derivatives of the conformal factor and scales [98] and of the metric components [99] are recorded,
followed by the nonvanishing Christoffel symbols [100], their derivatives [101] and the complete
Christoffel table [102].

The Riemann components are computed in closed form [103], and the covariant components include a
nonvanishing component whose index pairs differ [104]. The Ricci tensor has a nonzero `(ξ, η)`
component [105], and the Einstein tensor has the same off-diagonal structure [106]. The Kretschmann
scalar is reduced to seven weighted squares [107] and evaluated [108]. The Reissner–Nordström
profile is checked in this chart with its Kretschmann scalar and Einstein components [109].

### The static hyperboloidal chart

The oblate hyperboloidal chart `(t, μ, ν, φ)` has line element
`ds² = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² + a² cosh²μ sin²ν dφ²`. The metric,
inverse, regular chart and packaging are defined [110]. The chart records the coordinate
derivatives [111], the nonvanishing Christoffel symbols [112], their derivatives [113], and the
complete Christoffel table [114].

The Riemann components are computed in closed form [115], and the covariant components and their
vanishing patterns are collected [116]. The Ricci tensor and scalar are evaluated [117], and the
Einstein components are formed by trace reversal [118]. The Kretschmann scalar is reduced to seven
weighted squares [119] and evaluated [120]. The Reissner–Nordström profile is checked in this chart
with its Kretschmann and Einstein components [121].

### Schwarzschild's incompressible fluid sphere

A static sphere of incompressible fluid has an interior three-sphere of curvature radius `Rc`, a
surface areal radius `Ra < Rc` at angle `χ_a` with `sin χ_a = Ra / Rc`, and exterior Schwarzschild
mass parameter `α = Ra³ / Rc²`. The structure records the metric coefficients inside and outside
the sphere, the pressure and the central-pressure bound. The pressure vanishes at the surface, and
it is positive at the centre exactly when `cos χ_a > 1/3`, equivalently `9 α / 8 < Ra` [122]. The
interior and exterior `g_tt` and `g_rr` agree at the surface. The glued `g_tt` is differentiable
there, while the glued `g_rr` is continuous but not differentiable in the areal radius because its
one-sided derivatives differ [122].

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
13. PhyslibAlpha/Relativity/General/Riemann/Basic.lean — `RiemannTensor`, `RiemannTensor.comp`,
    `RiemannTensor.comp_skew_last`, `RiemannTensor.comp_skew_first`,
    `RiemannTensor.comp_pair_symm`, `RiemannTensor.comp_first_bianchi`,
    `RiemannTensor.zero_of_repeated_first`, `RiemannTensor.zero_of_repeated_last`,
    `RiemannTensor.swap_mixed`, `RiemannTensor.pair_symm_of_skew`, `RiemannTensor.ofSkew`,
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
35. PhyslibAlpha/Relativity/General/CoordinateMetric/Hessian.lean —
    `CoordinateMetric.covariantHessian`, `CoordinateMetric.covariantHessian_def`,
    `CoordinateMetric.deriv_deriv_eq_covariantHessian_add`,
    `CoordinateMetric.covariantHessian_symm`, `CoordinateMetric.covariantDalembertian`,
    `CoordinateMetric.covariantHessian_const`, `CoordinateMetric.covariantDalembertian_const`
36. PhyslibAlpha/Relativity/General/CoordinateMetric/MinkowskiDalembertian.lean —
    `minkowskiDalembertian`, `minkowskiDalembertian_def`,
    `minkowskiDalembertian_eq_covariantDalembertian`
37. PhyslibAlpha/Relativity/General/Metrics/Basic.lean — `Metrics.StaticDiagonal`,
    `Metrics.StaticDiagonal.toCoordinateMetric`, `Metrics.StaticDiagonal.sum_gComp_mul_ginvComp`,
    `Metrics.deriv_derivFn_div_two_mul`, `Metrics.deriv_metricFn_mul_derivFn_div_two`,
    `Metrics.deriv_neg_derivFn_div_two_mul`, `Metrics.deriv_neg_mul_metricFn`,
    `Metrics.deriv_neg_sin_mul_cos`, `Metrics.deriv_sq_coord`, `Metrics.deriv_cosh_sq_coord`,
    `Metrics.deriv_sinh_sq_coord`, `Metrics.deriv_sin_sq_coord`,
    `Metrics.contDiffAt_two_comp_coord`
38. PhyslibAlpha/Relativity/General/Metrics/CovariantRiemann.lean — `Metrics.self_first`,
    `Metrics.self_last`, `Metrics.sq_trrt`, `Metrics.sq_ptph`
39. PhyslibAlpha/Relativity/General/Metrics/ReissnerNordstrom.lean —
    `Metrics.reissnerNordstromFn`, `Metrics.reissnerNordstromFn_deriv`,
    `Metrics.reissnerNordstromFn_deriv_deriv`,
    `Metrics.reissnerNordstromFn_deriv_differentiableAt`, `Metrics.reissnerNordstromFn_contDiffAt`
40. PhyslibAlpha/Relativity/General/Metrics/Conformal/Basic.lean — `conformal`,
    `conformal_domain`, `conformal_gComp`, `conformal_ginvComp`
41. PhyslibAlpha/Relativity/General/Metrics/Conformal/Christoffel.lean —
    `conformalChristoffelCorrection`, `christoffel_conformal`, `christoffel_conformal_sq`,
    `christoffel_conformal_sq_of_const`
42. PhyslibAlpha/Relativity/General/Metrics/Conformal/NullVector.lean — `IsNullVector`,
    `isNullVector_conformal_iff`
43. PhyslibAlpha/Relativity/General/Metrics/Conformal/Ricci.lean —
    `ricciComp_conformal_sq_hessian_of_const`, `ricciScalar_conformal_sq_of_const`,
    `einsteinComp_conformal_sq_of_const`, `ricciComp_conformal_sq_closed`,
    `ricciComp_minkowski_conformal_sq`, `ricciComp_minkowski_conformal_sq_hessian`,
    `ricciScalar_minkowski_conformal_sq`, `einsteinComp_minkowski_conformal_sq`, `sum_shift_sq`,
    `sum_shift_cross`, `deriv_part_conformalShift`, `ricciComp_conformal_sq_general`
44. PhyslibAlpha/Relativity/General/Metrics/Conformal/RicciScalar.lean —
    `ricciScalar_conformal_sq`, `ricciScalar_conformal_sq_three`
45. PhyslibAlpha/Relativity/General/Metrics/Conformal/Einstein.lean —
    `einsteinComp_conformal_sq`, `einsteinComp_conformal_sq_closed`,
    `einsteinComp_conformal_sq_three`
46. PhyslibAlpha/Relativity/General/Metrics/Linearized/Basic.lean — `MetricPerturbation`,
    `MetricPerturbation.hComp`, `MetricPerturbation.hComp_symm`, `MetricPerturbation.IsC2At`,
    `MetricPerturbation.add`, `MetricPerturbation.scale`, `MetricPerturbation.ext`
47. PhyslibAlpha/Relativity/General/Metrics/Linearized/Christoffel.lean —
    `linearizedChristoffel`, `linearizedChristoffel_symm`,
    `differentiableAt_linearizedChristoffel`
48. PhyslibAlpha/Relativity/General/Metrics/Linearized/RiemannCurv.lean — `linearizedRiemann`,
    `linearizedRiemann_antisymm`
49. PhyslibAlpha/Relativity/General/Metrics/Linearized/RicciCurv.lean — `linearizedRicci`,
    `linearizedRicciScalar`, `linearizedRicciScalar_def`
50. PhyslibAlpha/Relativity/General/Metrics/Linearized/EinsteinCurv.lean — `linearizedEinstein`,
    `linearizedEinstein_def`, `sum_ginvComp_mul_linearizedEinstein`
51. PhyslibAlpha/Relativity/General/Metrics/Linearized/TraceReversed.lean — `perturbationTrace`,
    `perturbationTrace_def`, `MetricPerturbation.traceReversed`,
    `MetricPerturbation.traceReversed_trace`, `MetricPerturbation.traceReversed_involutive`,
    `MetricPerturbation.traceReversed_symm`, `MetricPerturbation.IsC2At.traceReversed`
52. PhyslibAlpha/Relativity/General/Metrics/Linearized/EinsteinVacuum.lean —
    `linearizedEinsteinVacuum`, `linearizedEinsteinVacuum.add`, `linearizedEinsteinVacuum.scale`
53. PhyslibAlpha/Relativity/General/Metrics/Linearized/GaugeTransform.lean —
    `MetricPerturbation.pureGauge`, `MetricPerturbation.pureGauge_hComp`,
    `MetricPerturbation.gaugeTransform`, `MetricPerturbation.gaugeTransform_hComp`
54. PhyslibAlpha/Relativity/General/Metrics/Linearized/Linearity.lean —
    `linearizedChristoffel_add`, `linearizedRiemann_add`, `linearizedRicci_add`,
    `linearizedRicciScalar_add`, `linearizedEinstein_add`, `linearizedChristoffel_scale`,
    `linearizedRiemann_scale`, `linearizedRicci_scale`, `linearizedRicciScalar_scale`,
    `linearizedEinstein_scale`
55. PhyslibAlpha/Relativity/General/Metrics/Linearized/LorenzGauge.lean — `lorenzDivergence`,
    `lorenzDivergence_def`, `IsLorenzGauge`
56. PhyslibAlpha/Relativity/General/Metrics/Linearized/NewtonianPerturbation.lean —
    `newtonianPerturbation`, `newtonianPerturbation_hComp_self`,
    `newtonianPerturbation_hComp_of_ne`
57. PhyslibAlpha/Relativity/General/Metrics/Linearized/PlaneWave.lean — `PlaneWave`,
    `PlaneWave.perturbation`, `PlaneWave.phase`, `PlaneWave.perturbation_hComp_xx`,
    `PlaneWave.perturbation_hComp_yy`, `PlaneWave.perturbation_hComp_xy`,
    `PlaneWave.perturbation_hComp_yx`, `PlaneWave.perturbation_hComp_of_propagation`,
    `PlaneWave.perturbation_hComp_add_trace`
58. PhyslibAlpha/Relativity/General/Metrics/Spherical/Basic.lean — `StaticSphericalMetric`,
    `Metrics.Spherical.gComp`, `Metrics.Spherical.ginvComp`, `Metrics.Spherical.regular`,
    `Metrics.Spherical.eventually_regular`, `Metrics.Spherical.toCoordinateMetric`
59. PhyslibAlpha/Relativity/General/Metrics/Spherical/Derivatives.lean —
    `Metrics.Spherical.radius_deriv`, `Metrics.Spherical.polar_deriv`,
    `Metrics.Spherical.deriv_radius_sq`, `Metrics.Spherical.deriv_sin_sq`,
    `Metrics.Spherical.deriv_radius_sq_sin_sq`, `Metrics.Spherical.deriv_comp_radius`,
    `Metrics.Spherical.deriv_gComp_tt`, `Metrics.Spherical.deriv_gComp_rr`,
    `Metrics.Spherical.deriv_gComp_thetatheta`, `Metrics.Spherical.deriv_gComp_phiphi`,
    `Metrics.Spherical.contDiffAt_two_gComp`
60. PhyslibAlpha/Relativity/General/Metrics/Spherical/Christoffel.lean —
    `Metrics.Spherical.deriv_inv_metricFn`, `Metrics.Spherical.christoffel_ttr`,
    `Metrics.Spherical.christoffel_rtt`, `Metrics.Spherical.christoffel_rrr`,
    `Metrics.Spherical.christoffel_rthetatheta`, `Metrics.Spherical.christoffel_rphiphi`,
    `Metrics.Spherical.christoffel_thetathetar`, `Metrics.Spherical.christoffel_thetaphiphi`,
    `Metrics.Spherical.christoffel_phiphir`, `Metrics.Spherical.christoffel_phiphitheta`
61. PhyslibAlpha/Relativity/General/Metrics/Spherical/ChristoffelDeriv.lean —
    `Metrics.Spherical.eventual_christoffel_ttr`, `Metrics.Spherical.deriv_comp_polar`,
    `Metrics.Spherical.deriv_christoffel_ttr`, `Metrics.Spherical.deriv_christoffel_rtt`,
    `Metrics.Spherical.deriv_christoffel_rrr`,
    `Metrics.Spherical.deriv_christoffel_rthetatheta`,
    `Metrics.Spherical.deriv_christoffel_thetathetar`,
    `Metrics.Spherical.deriv_christoffel_phiphir`,
    `Metrics.Spherical.deriv_christoffel_thetaphiphi`,
    `Metrics.Spherical.deriv_christoffel_phiphitheta`,
    `Metrics.Spherical.deriv_christoffel_rphiphi`
62. PhyslibAlpha/Relativity/General/Metrics/Spherical/Tables.lean — `Metrics.Spherical.christoffel`,
    `Metrics.Spherical.christoffel_eq`, `Metrics.Spherical.eventual_christoffel_eq`
63. PhyslibAlpha/Relativity/General/Metrics/Spherical/RiemannCurv.lean —
    `Metrics.Spherical.riemann_tr_tr`, `Metrics.Spherical.riemann_rt_tr`,
    `Metrics.Spherical.riemann_rtheta_thetar`, `Metrics.Spherical.riemann_rphi_phir`,
    `Metrics.Spherical.riemann_thetat_ttheta`, `Metrics.Spherical.riemann_phit_tphi`,
    `Metrics.Spherical.riemann_thetaphi_thetaphi`, `Metrics.Spherical.riemann_ttheta_ttheta`,
    `Metrics.Spherical.riemann_tphi_tphi`, `Metrics.Spherical.riemann_thetar_thetar`,
    `Metrics.Spherical.riemann_phir_phir`, `Metrics.Spherical.riemann_phitheta_phitheta`,
    `Metrics.Spherical.riemann_thetaphi_phitheta`
64. PhyslibAlpha/Relativity/General/Metrics/Spherical/CovariantRiemann.lean —
    `Metrics.Spherical.covariantRiemann_zero_trtth`, `Metrics.Spherical.covariantRiemann_trtr`
65. PhyslibAlpha/Relativity/General/Metrics/Spherical/RicciCurv.lean —
    `Metrics.Spherical.ricci_tt`, `Metrics.Spherical.ricci_rr`,
    `Metrics.Spherical.ricci_thetatheta`, `Metrics.Spherical.ricci_phiphi`,
    `Metrics.Spherical.ricciComp_eq_zero_of_ne`, `Metrics.Spherical.ricciScalar_eq`
66. PhyslibAlpha/Relativity/General/Metrics/Spherical/EinsteinCurv.lean —
    `Metrics.Spherical.einstein_tt`, `Metrics.Spherical.einstein_rr`,
    `Metrics.Spherical.einstein_thetatheta`, `Metrics.Spherical.einstein_phiphi`,
    `Metrics.Spherical.einstein_tt_eq_zero_iff`,
    `Metrics.Spherical.einstein_thetatheta_eq_zero_iff`,
    `Metrics.Spherical.einsteinComp_eq_zero_of_ne`,
    `Metrics.Spherical.einstein_eq_zero_of_vacuum`,
    `Metrics.Spherical.ricciScalar_eq_zero_of_vacuum`
67. PhyslibAlpha/Relativity/General/Metrics/Spherical/Kretschmann.lean —
    `Metrics.Spherical.kretschmann`, `Metrics.Spherical.covariantRiemann_apply`,
    `Metrics.Spherical.sum_ginvComp_mul_covariantRiemann`, `Metrics.Spherical.kretschmann_eq`
68. PhyslibAlpha/Relativity/General/Metrics/Spherical/KretschmannValue.lean —
    `Metrics.Spherical.kretschmannPairContribution`,
    `Metrics.Spherical.kretschmannPairContribution_tr`,
    `Metrics.Spherical.kretschmann_eq_pair_sum`, `Metrics.Spherical.kretschmann_value`
69. PhyslibAlpha/Relativity/General/Metrics/Spherical/Schwarzschild.lean —
    `Metrics.Spherical.schwarzschild`, `Metrics.Spherical.schwarzschild_deriv`,
    `Metrics.Spherical.schwarzschild_deriv_differentiableAt`,
    `Metrics.Spherical.schwarzschild_ricciComp_eq_zero`,
    `Metrics.Spherical.schwarzschild_einsteinComp_eq_zero`,
    `Metrics.Spherical.schwarzschild_pointAt_mem_regular`
70. PhyslibAlpha/Relativity/General/Metrics/Spherical/ReissnerNordstrom.lean —
    `Metrics.Spherical.reissnerNordstrom`, `reissnerNordstromFn_deriv`,
    `reissnerNordstromFn_deriv_differentiableAt`,
    `Metrics.Spherical.reissnerNordstrom_ricciComp_eq_zero`,
    `Metrics.Spherical.reissnerNordstrom_einsteinComp_eq_zero`,
    `Metrics.Spherical.reissnerNordstrom_pointAt_mem_regular`
71. PhyslibAlpha/Relativity/General/Metrics/Spherical/ReissnerNordstromDeSitter.lean —
    `Metrics.Spherical.reissnerNordstromDeSitter`, `Metrics.Spherical.schwarzschildDeSitter`,
    `Metrics.Spherical.reissnerNordstromDeSitter_deriv`,
    `Metrics.Spherical.reissnerNordstromDeSitter_deriv_deriv`,
    `Metrics.Spherical.reissnerNordstromDeSitter_einstein_tt`,
    `Metrics.Spherical.reissnerNordstromDeSitter_einstein_mixed_tt`,
    `Metrics.Spherical.reissnerNordstromDeSitter_einstein_mixed_thetatheta`,
    `Metrics.Spherical.reissnerNordstromDeSitter_charge_zero`,
    `Metrics.Spherical.reissnerNordstromDeSitter_lambda_zero`,
    `Metrics.Spherical.reissnerNordstromDeSitter_flat_uncharged`
72. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/Basic.lean — `SpheroidalMetric`,
    `SpheroidalMetric.gComp`, `SpheroidalMetric.ginvComp`, `SpheroidalMetric.regular`,
    `SpheroidalMetric.toCoordinateMetric`, `SpheroidalMetric.scale_eq`,
    `SpheroidalMetric.axialScale_eq`
73. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/Coordinates.lean —
    `Metrics.deriv_sinh_sq_coord`, `Metrics.deriv_sin_sq_coord`,
    `SpheroidalMetric.deriv_scale_radial`, `SpheroidalMetric.deriv_scale_polar`,
    `SpheroidalMetric.deriv_axialScale_radial`, `SpheroidalMetric.deriv_axialScale_polar`,
    `SpheroidalMetric.deriv_scale_any`, `SpheroidalMetric.deriv_axialScale_any`,
    `SpheroidalMetric.contDiffAt_two_scale`, `SpheroidalMetric.contDiffAt_two_axialScale`
74. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/Derivatives.lean —
    `SpheroidalMetric.deriv_gComp_tt`, `SpheroidalMetric.deriv_gComp_xixi`,
    `SpheroidalMetric.deriv_gComp_etaeta`, `SpheroidalMetric.deriv_gComp_phiphi`,
    `SpheroidalMetric.contDiffAt_two_gComp`
75. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/Christoffel.lean —
    `SpheroidalMetric.christoffel_eq_diag`, `SpheroidalMetric.christoffel_ttxi`,
    `SpheroidalMetric.christoffel_xitt`, `SpheroidalMetric.christoffel_xixixi`,
    `SpheroidalMetric.christoffel_etaxieta`, `SpheroidalMetric.christoffel_etaetaeta`,
    `SpheroidalMetric.christoffel_etaphiphi`, `SpheroidalMetric.christoffel_xietaeta`,
    `SpheroidalMetric.christoffel_xiphiphi`, `SpheroidalMetric.christoffel_phixiphi`,
    `SpheroidalMetric.christoffel_phietaphi`
76. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/ChristoffelDeriv.lean —
    `SpheroidalMetric.deriv_christoffel_ttxi`, `SpheroidalMetric.deriv_christoffel_xitt`,
    `SpheroidalMetric.deriv_christoffel_xixixi`, `SpheroidalMetric.deriv_christoffel_time`,
    `SpheroidalMetric.deriv_christoffel_etaxieta`,
    `SpheroidalMetric.deriv_christoffel_etaetaeta`,
    `SpheroidalMetric.deriv_christoffel_etaphiphi`,
    `SpheroidalMetric.deriv_christoffel_xietaeta`,
    `SpheroidalMetric.deriv_christoffel_xiphiphi`,
    `SpheroidalMetric.deriv_christoffel_phixiphi`,
    `SpheroidalMetric.deriv_christoffel_phietaphi`
77. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/ChristoffelTable.lean —
    `SpheroidalMetric.christoffel`, `SpheroidalMetric.christoffel_eq`,
    `SpheroidalMetric.eventual_christoffel_eq`
78. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/RiemannCurv.lean —
    `SpheroidalMetric.riemann_txitxi`, `SpheroidalMetric.riemann_xitxit`,
    `SpheroidalMetric.riemann_etatetat`, `SpheroidalMetric.riemann_tetateta`,
    `SpheroidalMetric.riemann_phitphit`, `SpheroidalMetric.riemann_tphitphi`,
    `SpheroidalMetric.riemann_etaxietaxi`, `SpheroidalMetric.riemann_phixiphixi`,
    `SpheroidalMetric.riemann_xiphixiphi`, `SpheroidalMetric.riemann_xietaxieta`,
    `SpheroidalMetric.riemann_phietaphieta`, `SpheroidalMetric.riemann_etaphietaphi`,
    `SpheroidalMetric.riemann_xiphietaphi`
79. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/CovariantRiemann.lean —
    `SpheroidalMetric.covariantRiemann_txitxi`,
    `SpheroidalMetric.covariantRiemann_xietaxieta`,
    `SpheroidalMetric.covariantRiemann_etaphietaphi`
80. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/RicciCurv.lean —
    `SpheroidalMetric.ricci_tt`, `SpheroidalMetric.ricci_xixi`,
    `SpheroidalMetric.ricci_etaeta`, `SpheroidalMetric.ricci_phiphi`,
    `SpheroidalMetric.ricci_xieta`, `SpheroidalMetric.ricci_etaxi`,
    `SpheroidalMetric.ricciComp_eq_zero_of_ne`, `SpheroidalMetric.ricciScalar_eq`
81. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/EinsteinCurv.lean —
    `SpheroidalMetric.einstein_tt`, `SpheroidalMetric.einstein_xixi`,
    `SpheroidalMetric.einstein_etaeta`, `SpheroidalMetric.einstein_phiphi`,
    `SpheroidalMetric.einstein_xieta`, `SpheroidalMetric.einstein_etaxi`,
    `SpheroidalMetric.einsteinComp_eq_zero_of_ne`
82. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/Kretschmann.lean —
    `SpheroidalMetric.kretschmann`, `SpheroidalMetric.covariantRiemann_apply`,
    `SpheroidalMetric.sum_ginvComp_mul_covariantRiemann`, `SpheroidalMetric.kretschmann_eq`
83. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/KretschmannValue.lean —
    `SpheroidalMetric.regular_mem_nhds`, `SpheroidalMetric.kretschmann_eq_seven`,
    `SpheroidalMetric.kretschmann_value`
84. PhyslibAlpha/Relativity/General/Metrics/Spheroidal/ReissnerNordstrom.lean —
    `SpheroidalMetric.reissnerNordstrom`,
    `SpheroidalMetric.reissnerNordstrom_ricciComp_eq_zero`,
    `SpheroidalMetric.reissnerNordstrom_einsteinComp_eq_zero`,
    `SpheroidalMetric.reissnerNordstrom_kretschmann`,
    `SpheroidalMetric.reissnerNordstrom_einstein_tt`
85. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/Basic.lean — `ParaboloidalMetric`,
    `ParaboloidalMetric.gComp`, `ParaboloidalMetric.ginvComp`, `ParaboloidalMetric.regular`,
    `ParaboloidalMetric.toCoordinateMetric`
86. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/Derivatives.lean —
    `Metrics.differentiableAt_coord`, `ParaboloidalMetric.deriv_gComp_tt_radial`,
    `ParaboloidalMetric.deriv_gComp_sigmasigma_radial`,
    `ParaboloidalMetric.deriv_gComp_tautau_radial`,
    `ParaboloidalMetric.deriv_gComp_tautau_polar`,
    `ParaboloidalMetric.deriv_gComp_phiphi_radial`,
    `ParaboloidalMetric.deriv_gComp_phiphi_polar`
87. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/Christoffel.lean —
    `ParaboloidalMetric.christoffel_eq_diag`, `ParaboloidalMetric.christoffel_ttsigma`,
    `ParaboloidalMetric.christoffel_sigmatt`, `ParaboloidalMetric.christoffel_sigmasigmasigma`,
    `ParaboloidalMetric.christoffel_tausigmatau`,
    `ParaboloidalMetric.christoffel_tautautau`,
    `ParaboloidalMetric.christoffel_phisigmaphi`,
    `ParaboloidalMetric.christoffel_phitauphi`,
    `ParaboloidalMetric.christoffel_tauphiphi`,
    `ParaboloidalMetric.christoffel_sigmatautau`,
    `ParaboloidalMetric.christoffel_sigmaphiphi`
88. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/ChristoffelDeriv.lean —
    `ParaboloidalMetric.deriv_christoffel_ttsigma`,
    `ParaboloidalMetric.deriv_christoffel_sigmatt`,
    `ParaboloidalMetric.deriv_christoffel_sigmasigmasigma`,
    `ParaboloidalMetric.deriv_christoffel_phisigmaphi`,
    `ParaboloidalMetric.deriv_christoffel_phitauphi`,
    `ParaboloidalMetric.deriv_christoffel_sigmatautau`,
    `ParaboloidalMetric.deriv_christoffel_sigmaphiphi`
89. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/Tables.lean —
    `ParaboloidalMetric.christoffel`, `ParaboloidalMetric.christoffel_eq`,
    `ParaboloidalMetric.eventual_christoffel_eq`
90. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/RiemannCurv.lean —
    `ParaboloidalMetric.riemann_tsigmatsigma`,
    `ParaboloidalMetric.riemann_sigmatsigmat`,
    `ParaboloidalMetric.riemann_tauttaut`, `ParaboloidalMetric.riemann_ttauttau`,
    `ParaboloidalMetric.riemann_phitphit`, `ParaboloidalMetric.riemann_tphitphi`,
    `ParaboloidalMetric.riemann_sigmatausigmatau`,
    `ParaboloidalMetric.riemann_tausigmatausigma`,
    `ParaboloidalMetric.riemann_sigmaphisigmaphi`,
    `ParaboloidalMetric.riemann_phisigmaphisigma`,
    `ParaboloidalMetric.riemann_tauphitauphi`,
    `ParaboloidalMetric.riemann_phitauphitau`,
    `ParaboloidalMetric.riemann_sigmaphitauphi`,
    `ParaboloidalMetric.riemann_tauphisigmaphi`
91. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/KretschmannReduction.lean —
    `ParaboloidalMetric.covariantRiemann_tsigmatsigma`,
    `ParaboloidalMetric.covariantRiemann_ttauttau`,
    `ParaboloidalMetric.covariantRiemann_tphitphi`,
    `ParaboloidalMetric.covariantRiemann_sigmatausigmatau`,
    `ParaboloidalMetric.covariantRiemann_sigmaphisigmaphi`,
    `ParaboloidalMetric.covariantRiemann_tauphitauphi`,
    `ParaboloidalMetric.covariantRiemann_sigmaphitauphi`,
    `ParaboloidalMetric.covariantRiemann_tauphisigmaphi`,
    `ParaboloidalMetric.covariantRiemann_zero_tsigmattau`
92. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/RicciCurv.lean —
    `ParaboloidalMetric.ricci_tt`, `ParaboloidalMetric.ricci_sigmasigma`,
    `ParaboloidalMetric.ricci_tautau`, `ParaboloidalMetric.ricci_phiphi`,
    `ParaboloidalMetric.ricci_sigmatau`, `ParaboloidalMetric.ricci_tausigma`,
    `ParaboloidalMetric.ricciComp_eq_zero_of_ne`, `ParaboloidalMetric.ricciScalar_eq`
93. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/EinsteinCurv.lean —
    `ParaboloidalMetric.einstein_tt`, `ParaboloidalMetric.einstein_sigmasigma`,
    `ParaboloidalMetric.einstein_tautau`, `ParaboloidalMetric.einstein_phiphi`,
    `ParaboloidalMetric.einstein_sigmatau`, `ParaboloidalMetric.einstein_tausigma`,
    `ParaboloidalMetric.einsteinComp_eq_zero_of_ne`
94. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/Kretschmann.lean —
    `ParaboloidalMetric.kretschmann`, `ParaboloidalMetric.covariantRiemann_apply`,
    `ParaboloidalMetric.sum_ginvComp_mul_covariantRiemann`,
    `ParaboloidalMetric.kretschmann_eq`
95. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/KretschmannValue.lean —
    `ParaboloidalMetric.contDiffAt_two_gComp`,
    `ParaboloidalMetric.kretschmann_eq_eight`,
    `ParaboloidalMetric.kretschmann_value`
96. PhyslibAlpha/Relativity/General/Metrics/Paraboloidal/ReissnerNordstrom.lean —
    `ParaboloidalMetric.reissnerNordstrom`,
    `ParaboloidalMetric.reissnerNordstrom_ricciComp_eq_zero`,
    `ParaboloidalMetric.reissnerNordstrom_einsteinComp_eq_zero`,
    `ParaboloidalMetric.reissnerNordstrom_kretschmann`,
    `ParaboloidalMetric.reissnerNordstrom_einstein_tt`
97. PhyslibAlpha/Relativity/General/Metrics/Toroidal/Basic.lean — `ToroidalMetric`,
    `ToroidalMetric.gComp`, `ToroidalMetric.ginvComp`, `ToroidalMetric.components`,
    `ToroidalMetric.regular`, `ToroidalMetric.toCoordinateMetric`, `ToroidalMetric.scale_eq`,
    `ToroidalMetric.axialScale_eq`
98. PhyslibAlpha/Relativity/General/Metrics/Toroidal/Coordinates.lean —
    `ToroidalMetric.differentiableAt_conformal`, `ToroidalMetric.deriv_conformal_xi`,
    `ToroidalMetric.deriv_conformal_eta`, `ToroidalMetric.deriv_scale_xi`,
    `ToroidalMetric.deriv_scale_eta`, `ToroidalMetric.deriv_axialScale_xi`,
    `ToroidalMetric.deriv_axialScale_eta`
99. PhyslibAlpha/Relativity/General/Metrics/Toroidal/Derivatives.lean —
    `ToroidalMetric.deriv_gComp_tt_xi`, `ToroidalMetric.deriv_gComp_xixi_xi`,
    `ToroidalMetric.deriv_gComp_etaeta_xi`, `ToroidalMetric.deriv_gComp_etaeta_eta`,
    `ToroidalMetric.deriv_gComp_phiphi_xi`, `ToroidalMetric.deriv_gComp_phiphi_eta`,
    `ToroidalMetric.deriv_gComp_zero`, `ToroidalMetric.contDiffAt_two_gComp`
100. PhyslibAlpha/Relativity/General/Metrics/Toroidal/Christoffel.lean —
    `ToroidalMetric.christoffel_eq_diag`, `ToroidalMetric.christoffel_ttxi`,
    `ToroidalMetric.christoffel_xitt`, `ToroidalMetric.christoffel_xixixi`,
    `ToroidalMetric.christoffel_etaxieta`, `ToroidalMetric.christoffel_etaetaeta`,
    `ToroidalMetric.christoffel_phixiphi`, `ToroidalMetric.christoffel_phietaphi`,
    `ToroidalMetric.christoffel_etaphiphi`, `ToroidalMetric.christoffel_xietaeta`,
    `ToroidalMetric.christoffel_xiphiphi`
101. PhyslibAlpha/Relativity/General/Metrics/Toroidal/ChristoffelDeriv.lean —
    `ToroidalMetric.deriv_christoffel_of_zero`,
    `ToroidalMetric.deriv_christoffel_comp_xi`,
    `ToroidalMetric.deriv_christoffel_ttxi`, `ToroidalMetric.deriv_christoffel_xitt`,
    `ToroidalMetric.deriv_christoffel_etaxieta`,
    `ToroidalMetric.deriv_christoffel_etaetaeta`,
    `ToroidalMetric.deriv_christoffel_etaphiphi`,
    `ToroidalMetric.deriv_christoffel_phixiphi`,
    `ToroidalMetric.deriv_christoffel_phietaphi`,
    `ToroidalMetric.deriv_christoffel_xietaeta`,
    `ToroidalMetric.deriv_christoffel_xiphiphi`
102. PhyslibAlpha/Relativity/General/Metrics/Toroidal/ChristoffelTable.lean —
    `ToroidalMetric.christoffel`, `ToroidalMetric.christoffel_symm_lower`,
    `ToroidalMetric.christoffel_eq`, `ToroidalMetric.eventual_christoffel_eq`
103. PhyslibAlpha/Relativity/General/Metrics/Toroidal/RiemannCurv.lean —
    `ToroidalMetric.riemann_txitxi`, `ToroidalMetric.riemann_xitxit`,
    `ToroidalMetric.riemann_tetateta`, `ToroidalMetric.riemann_etatetat`,
    `ToroidalMetric.riemann_tphitphi`, `ToroidalMetric.riemann_phitphit`,
    `ToroidalMetric.riemann_xietaxieta`, `ToroidalMetric.riemann_xiphixiphi`,
    `ToroidalMetric.riemann_etaphietaphi`, `ToroidalMetric.riemann_xiphietaphi`
104. PhyslibAlpha/Relativity/General/Metrics/Toroidal/CovariantRiemann.lean —
    `ToroidalMetric.covariantRiemann_txitxi`,
    `ToroidalMetric.covariantRiemann_tetateta`,
    `ToroidalMetric.covariantRiemann_tphitphi`,
    `ToroidalMetric.covariantRiemann_xietaxieta`,
    `ToroidalMetric.covariantRiemann_xiphixiphi`,
    `ToroidalMetric.covariantRiemann_etaphietaphi`,
    `ToroidalMetric.covariantRiemann_xiphietaphi`,
    `ToroidalMetric.covariantRiemann_zero_txiteta`
105. PhyslibAlpha/Relativity/General/Metrics/Toroidal/RicciCurv.lean —
    `ToroidalMetric.ricci_tt`, `ToroidalMetric.ricci_xixi`,
    `ToroidalMetric.ricci_etaeta`, `ToroidalMetric.ricci_phiphi`,
    `ToroidalMetric.ricci_xieta`, `ToroidalMetric.ricci_etaxi`,
    `ToroidalMetric.ricciComp_eq_zero_of_ne`, `ToroidalMetric.ricciScalar_eq`
106. PhyslibAlpha/Relativity/General/Metrics/Toroidal/EinsteinCurv.lean —
    `ToroidalMetric.einstein_tt`, `ToroidalMetric.einstein_xixi`,
    `ToroidalMetric.einstein_etaeta`, `ToroidalMetric.einstein_phiphi`,
    `ToroidalMetric.einstein_xieta`, `ToroidalMetric.einsteinComp_eq_zero_of_ne`
107. PhyslibAlpha/Relativity/General/Metrics/Toroidal/Kretschmann.lean —
    `ToroidalMetric.kretschmann`, `ToroidalMetric.covariantRiemann_apply`,
    `ToroidalMetric.sum_ginvComp_mul_covariantRiemann`, `ToroidalMetric.kretschmann_eq`
108. PhyslibAlpha/Relativity/General/Metrics/Toroidal/KretschmannValue.lean —
    `ToroidalMetric.regular_mem_nhds`, `ToroidalMetric.kretschmann_eq_seven`,
    `ToroidalMetric.kretschmann_value`
109. PhyslibAlpha/Relativity/General/Metrics/Toroidal/ReissnerNordstrom.lean —
    `ToroidalMetric.reissnerNordstrom`,
    `ToroidalMetric.reissnerNordstrom_ricciComp_eq_zero`,
    `ToroidalMetric.reissnerNordstrom_einsteinComp_eq_zero`,
    `ToroidalMetric.reissnerNordstrom_kretschmann`,
    `ToroidalMetric.reissnerNordstrom_einstein_tt`
110. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/Basic.lean — `HyperboloidalMetric`,
    `HyperboloidalMetric.gComp`, `HyperboloidalMetric.ginvComp`, `HyperboloidalMetric.regular`,
    `HyperboloidalMetric.toCoordinateMetric`, `HyperboloidalMetric.scale_eq`,
    `HyperboloidalMetric.axialScale_eq`
111. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/Derivatives.lean —
    `HyperboloidalMetric.deriv_gComp_tt_radial`,
    `HyperboloidalMetric.deriv_gComp_mumu_radial`,
    `HyperboloidalMetric.deriv_gComp_nunu_radial`,
    `HyperboloidalMetric.deriv_gComp_nunu_polar`,
    `HyperboloidalMetric.deriv_gComp_phiphi_radial`,
    `HyperboloidalMetric.deriv_gComp_phiphi_polar`,
    `HyperboloidalMetric.deriv_neg_metricFn_any`,
    `HyperboloidalMetric.deriv_inv_metricFn_any`,
    `HyperboloidalMetric.deriv_scale_any`,
    `HyperboloidalMetric.deriv_axialScale_any`
112. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/Christoffel.lean —
    `HyperboloidalMetric.christoffel_eq_diag`, `HyperboloidalMetric.christoffel_ttmu`,
    `HyperboloidalMetric.christoffel_mutt`, `HyperboloidalMetric.christoffel_mumumu`,
    `HyperboloidalMetric.christoffel_numunu`, `HyperboloidalMetric.christoffel_nununu`,
    `HyperboloidalMetric.christoffel_nuphiphi`, `HyperboloidalMetric.christoffel_mununu`,
    `HyperboloidalMetric.christoffel_muphiphi`, `HyperboloidalMetric.christoffel_phimuphi`,
    `HyperboloidalMetric.christoffel_phinuphi`
113. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/ChristoffelDeriv.lean —
    `HyperboloidalMetric.deriv_christoffel_ttmu`,
    `HyperboloidalMetric.deriv_christoffel_mutt`,
    `HyperboloidalMetric.deriv_christoffel_mumumu`,
    `HyperboloidalMetric.deriv_christoffel_time`,
    `HyperboloidalMetric.deriv_christoffel_numunu`,
    `HyperboloidalMetric.deriv_christoffel_nununu`,
    `HyperboloidalMetric.deriv_christoffel_nuphiphi`,
    `HyperboloidalMetric.deriv_christoffel_mununu`,
    `HyperboloidalMetric.deriv_christoffel_muphiphi`,
    `HyperboloidalMetric.deriv_christoffel_phimuphi`,
    `HyperboloidalMetric.deriv_christoffel_phinuphi`
114. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/Tables.lean —
    `HyperboloidalMetric.christoffel`, `HyperboloidalMetric.christoffel_eq`,
    `HyperboloidalMetric.eventual_christoffel_eq`
115. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/RiemannCurv.lean —
    `HyperboloidalMetric.riemann_tmutmu`, `HyperboloidalMetric.riemann_mutmut`,
    `HyperboloidalMetric.riemann_nutnut`, `HyperboloidalMetric.riemann_tnutnu`,
    `HyperboloidalMetric.riemann_phitphit`, `HyperboloidalMetric.riemann_tphitphi`,
    `HyperboloidalMetric.riemann_numunumu`, `HyperboloidalMetric.riemann_phimuphimu`,
    `HyperboloidalMetric.riemann_muphimuphi`, `HyperboloidalMetric.riemann_munumunu`,
    `HyperboloidalMetric.riemann_phinuphinu`,
    `HyperboloidalMetric.riemann_nuphinuphi`,
    `HyperboloidalMetric.riemann_muphinuphi`
116. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/KretschmannReduction.lean —
    `HyperboloidalMetric.covariantRiemann_tmutmu`,
    `HyperboloidalMetric.covariantRiemann_tnutnu`,
    `HyperboloidalMetric.covariantRiemann_tphitphi`,
    `HyperboloidalMetric.covariantRiemann_munumunu`,
    `HyperboloidalMetric.covariantRiemann_muphimuphi`,
    `HyperboloidalMetric.covariantRiemann_nuphinuphi`,
    `HyperboloidalMetric.covariantRiemann_muphinuphi`,
    `HyperboloidalMetric.covariantRiemann_zero_tmutnu`
117. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/RicciCurv.lean —
    `HyperboloidalMetric.ricci_tt`, `HyperboloidalMetric.ricci_mumu`,
    `HyperboloidalMetric.ricci_nunu`, `HyperboloidalMetric.ricci_phiphi`,
    `HyperboloidalMetric.ricci_munu`, `HyperboloidalMetric.ricci_numu`,
    `HyperboloidalMetric.ricciComp_eq_zero_of_ne`,
    `HyperboloidalMetric.ricciScalar_eq`
118. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/EinsteinCurv.lean —
    `HyperboloidalMetric.einstein_tt`, `HyperboloidalMetric.einstein_mumu`,
    `HyperboloidalMetric.einstein_nunu`, `HyperboloidalMetric.einstein_phiphi`,
    `HyperboloidalMetric.einstein_munu`, `HyperboloidalMetric.einstein_numu`,
    `HyperboloidalMetric.einsteinComp_eq_zero_of_ne`
119. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/Kretschmann.lean —
    `HyperboloidalMetric.kretschmann`,
    `HyperboloidalMetric.covariantRiemann_apply`,
    `HyperboloidalMetric.sum_ginvComp_mul_covariantRiemann`,
    `HyperboloidalMetric.kretschmann_eq`
120. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/KretschmannValue.lean —
    `HyperboloidalMetric.contDiffAt_two_gComp`,
    `HyperboloidalMetric.kretschmann_eq_seven`,
    `HyperboloidalMetric.kretschmann_value`
121. PhyslibAlpha/Relativity/General/Metrics/Hyperboloidal/ReissnerNordstrom.lean —
    `HyperboloidalMetric.reissnerNordstrom`,
    `HyperboloidalMetric.reissnerNordstrom_ricciComp_eq_zero`,
    `HyperboloidalMetric.reissnerNordstrom_einsteinComp_eq_zero`,
    `HyperboloidalMetric.reissnerNordstrom_kretschmann`,
    `HyperboloidalMetric.reissnerNordstrom_einstein_tt`
122. PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean —
    `IncompressibleSphere`, `IncompressibleSphere.rs_div_Ra`, `IncompressibleSphere.pressure_chia`,
    `IncompressibleSphere.pressure_zero_pos_iff`,
    `IncompressibleSphere.one_third_lt_cosChia_iff_rs`,
    `IncompressibleSphere.gttIn_Ra`, `IncompressibleSphere.grrIn_Ra`,
    `IncompressibleSphere.gttGlue_hasDerivAt`,
    `IncompressibleSphere.grrGlue_continuousAt`,
    `IncompressibleSphere.grrGlue_not_differentiableAt`

## References

1. R. M. Wald, *General Relativity*, University of Chicago Press, 1984.
2. C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973.
3. S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019, 1997,
   https://arxiv.org/abs/gr-qc/9712019
4. B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983.
