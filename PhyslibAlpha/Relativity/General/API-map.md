# General Relativity and Modified Gravity

## Abstract (Alpha)

General Relativity models gravitation as the pseudo-Riemannian geometry of a four-dimensional
spacetime manifold carrying a Lorentzian metric of signature (-, +, +, +) governed by the Einstein
field equations. This API formalizes coordinate differential geometry from a spacetime metric and
its analytical inverse through the Levi-Civita Christoffel symbols, Riemann curvature, Ricci
tensor, Ricci scalar, and Einstein tensor, together with covariant conservation, geodesic
dynamics, the ADM 3+1 initial-value formulation, linearized gravitational waves, Newton's
gravitational constant in arbitrary and natural unit systems, exact black-hole and cosmological
solutions (Minkowski, Schwarzschild, interior Schwarzschild, Schwarzschild-de Sitter,
Reissner-Nordström, Kerr, and Friedmann-Lemaître-Robertson-Walker), and sixteen modified or
alternative theories and frameworks of gravitation.

## Content (Alpha)

Namespaces follow the directory path inside `PhyslibAlpha/Relativity`, e.g.
`GeneralRelativity.Tensors.Riemann`, `GeneralRelativity.Metrics.Conformal`,
`GeneralRelativity.Schwarzschild`, `GeneralRelativity.Modified.Lovelock`. There is no `General`
namespace level, and `Cosmology/` keeps its own `Cosmology` root. Files directly in
`General/` remain in `GeneralRelativity`. Modules predating this convention (`Bispinors/`,
`Fermions/`, `LorentzGroup/`, `Poincare/`, `SL2C/`, `PauliMatrices/`, `Causality/`,
`Tensors/ComplexTensor/`) keep their original namespaces.

### Metric geometry, curvature, coordinate differentiation, and Einstein field equations

A rank-2 covariant tensor is represented as an n × n matrix of components [1], paired with a
nondegenerate metric carrying its explicit two-sided inverse [2], with the four-dimensional
Minkowski metric η = diag(-1, 1, 1, 1) as the flat reference background [3]. Conformal
rescalings g ↦ Ω g preserve metric invertibility [4] and leave null tangent cones invariant [5].
Algebraic (0, 4) Riemann curvature tensors satisfy pair antisymmetry, pair-exchange symmetry, and
the first Bianchi identity [6], and contract with the inverse metric to the symmetric Ricci tensor
[7] and scalar curvature defined as its metric trace [8][9]. Using coordinate-axis partial
derivatives [10], coordinate curvature operators compute the
Levi-Civita Christoffel symbols from a coordinate metric field [11], construct the Riemann
curvature tensor [12][13], Ricci tensor, Ricci scalar, and Einstein tensor, and that any
locally constant metric has identically vanishing connection and curvature [13]. From any metric
and curvature tensor, the Einstein tensor G_{ij} = R_{ij} - ½ R g_{ij} is symmetric, has metric
trace (1 - n / 2) R in n dimensions, and in n = 4 spacetime dimensions makes the vacuum Einstein
equation equivalent to Ricci flatness and G + Λ g = 0 equivalent to Ric = Λ g [14], while
contracted second-Bianchi curvature derivatives establish covariant divergence-freeness of the
Einstein tensor and stress-energy conservation [15]. In four dimensions, the trace-free Maxwell
stress-energy tensor [16] bridges index-level electrovacuum sources to Physlib's coordinate-free
electromagnetic field strength [17]{2}{3}.
A chart-level interface packages the domain, metric field, connection, causal classification and
chart isometries, together with partial-chart smoothness and overlap certificates [86]. In
arbitrary dimension and arbitrary coordinates the layered identities are proved as well: metric
compatibility, the Riemann symmetries, the general second Bianchi identity, and the contracted
Bianchi identity with the conservation of the Einstein tensor [92][110][111].
Coordinate-free covariant differentiation on general smooth manifolds is a planned extension. [TODO]

### Geodesics, ADM 3+1 decomposition, linearized gravity, and physical constants

Test-particle trajectories satisfy the second-order geodesic differential equation driven by a
`GeodesicSystem`, whose first-order phase-space vector field is smooth and admits unique local
solutions by the Picard-Lindelöf theorem, reducing to straight lines when the connection vanishes
[18]. In the Arnowitt-Deser-Misner 3+1 initial-value formulation, spatial slices carry a
Riemannian 3-metric and symmetric extrinsic curvature tensor K_{ij} subject to the Hamiltonian and
momentum constraint equations (using the 3D Levi-Civita covariant derivative `∇K`), which simplify
on time-symmetric (K_{ij} = 0) and maximal (tr K = 0) slices [19][80], distinguish flat Minkowski
vacuum data [20] from non-vacuum initial data with anisotropic extrinsic curvature [21]. The
analytic infrastructure behind the constraints is in place as well: the 3D divergence theorem
[94], the one-dimensional wave Cauchy problem with its d'Alembert representation [95], the
reduced wave equation in three space dimensions [96], the one- and three-dimensional wave
energy [97] and the three-dimensional energy with its conservation [98], and the uniqueness
of one- and three-dimensional wave solutions [99][100]. The initial-data interface assembles
these into Sobolev data and well-posedness statements [101][102], and the Schwarzschild manifold
chart carries the corresponding initial data [103]. The wave-gauge reduction [104], conformal
decomposition [105], reduced Cauchy problem [106], maximal development [107], gauge recovery [108]
and explicit developments [109] complete the initial-value layer. Around the
Minkowski background g = η + h, first-order perturbation theory packages symmetric metric
perturbations `MetricPerturbation` [22], defines the Minkowski trace `perturbationTrace` and
trace-reversed perturbation h̄_{ij} = h_{ij} - ½ η_{ij} h [23], and defines the Minkowski
d'Alembertian wave operator □_η [24]. Linearized curvature constructs the linearized Christoffel
symbols [25], Riemann tensor [26], Ricci tensor and scalar curvature [27], and Einstein tensor [28],
establishing diffeomorphism gauge invariance [29], proving that in Lorenz gauge the linearized
Einstein tensor reduces to -½ □_η h̄_{ij} [30], verifying that transverse-traceless gravitational
waves solve the linearized vacuum equations [31], bridging the spatial Laplacian `laplacian3` on
constant-time slices to `Space.laplacian` [32], and deriving Poisson's equation in the weak-field
Newtonian limit [33]{4}. Newton's universal gravitational constant G carries dimension L³ M⁻¹ T⁻² and
CODATA 2022 SI value 6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻², and admits natural and geometric unit systems
in which c, G, and k_B are simultaneously equal to 1 (see the Units API map) [34]{1}.

### Exact black-hole and cosmological spacetimes

Flat Minkowski spacetime has vanishing Ricci tensor, scalar curvature, and Einstein tensor both
algebraically and from the coordinate metric [35]. A general static spherically symmetric metric
with radial metric function f(r) (line element diag(-f(r), f(r)⁻¹, r², r² sin²θ)) carries a
certified `MetricTensor` and `CoordinateMetric` [36], explicit coordinate Christoffel symbols and
derivatives [37], and closed-form Riemann, Ricci, and Einstein curvature evaluation [37].
The orthonormal Schwarzschild Weyl electric tidal tensor yields the Kretschmann scalar 48 M² / r⁶
and proves purely electric Weyl curvature [38], while `SchwarzschildSpacetime` with metric
function f(r) = 1 - 2 M / r gives direct metric-derivative Christoffel and Riemann components and
matches the exterior of `IncompressibleSphere` [39], the ingoing Eddington-Finkelstein chart
regularises the horizon with a cross term [87] while the Kruskal-Szekeres chart carries the radial
function implicitly across it [88], with vacuum flatness proved by specializing
the Schwarzschild-de Sitter coordinate metric at Λ = 0 [40]. Inside the fluid sphere,
`IncompressibleSphere` formalizes Schwarzschild's 1916 constant-density interior pressure profile,
surface continuity/differentiability junction properties, and compactness bound `α < (8 / 9) Ra`
[41]. Including a cosmological constant Λ in the
Schwarzschild-de Sitter (Kottler) metric f(r) = 1 - 2 M / r - Λ r² / 3 yields constant-curvature
de Sitter frame components, Kretschmann invariant 48 M² / r⁶ + 8 Λ² / 3, and frame Bianchi
conservation [42], Λ-independent Weyl electric components [43], and full coordinate-metric
verification of R_{ij} = Λ g_{ij}, R = 4 Λ, and G_{ij} = -Λ g_{ij} [44]; every Schwarzschild
spacetime embeds in this family at Λ = 0 with the same mass, its metric function, metric and
inverse reducing to the Schwarzschild ones [85]. Adding electric charge
yields the Reissner-Nordström electrovacuum metric f(r) = 1 - 2 M / r + Q² / r², the radial
Coulomb-Maxwell field strength tensor F_{ab}, and the trace-free electromagnetic stress-energy
tensor satisfying the Einstein-Maxwell equations [45]. Rotating black holes are represented by
`KerrSpacetime` in Boyer-Lindquist coordinates (t, r, θ, φ) with spin a, polynomial functions
Σ = r² + a² cos²θ and Δ = r² - r_s r + a², and exact block inverse metric [46], metric coordinate
partial derivatives [47], all 64 Levi-Civita Christoffel symbols and contracted trace [48], and
full verification that the Ricci tensor, Ricci scalar, and Einstein tensor vanish identically in
vacuum [49]. Homogeneous and isotropic cosmology is formalized on `FLRWSpacetime` with scale
factor a(t) and spatial curvature k [50], evaluating all FLRW Christoffel symbols, Ricci
components, scalar curvature, and Einstein tensor from the coordinate metric [51][52], proving
equivalence with the Friedmann equations for a comoving perfect fluid with arbitrary speed of
light c and gravitational constant G [53][79], and bridging directly to Physlib's `Cosmology.FLRW`
[53]. On that background the scalar sector of a linear perturbation is fixed by two Bardeen
potentials, which are proved gauge invariant, and the anisotropic, energy, momentum and pressure
sectors of the perturbed field equations are stated and shown gauge invariant [93].

### Scalar-tensor, higher-curvature, and screening gravity theories

Historically, Nordström's relativistic scalar gravity restricts the spacetime metric of a
`NordstromSpacetime` to the conformally flat form φ(x)² η_{μν}, preserving null cones (producing
zero gravitational light deflection) while evaluating its Christoffel symbols and proving the
four-dimensional Einstein-Fokker curvature identity R = -6 □_η φ / φ³ and its equivalence to the
nonlinear scalar wave equation □_η φ = -4 π φ³ T [54]. Brans-Dicke scalar-tensor gravity couples a
scalar mode to curvature with dimensionless parameter ω on `BransDickeTheory`, yielding the
post-Newtonian parameter γ(ω) = (1 + ω) / (2 + ω) approaching the General Relativity value 1 under
the Cassini bound ω > 40000{7}, the weak-field effective gravitational coupling
`effectiveCouplingRatio(ω) = (4 + 2ω) / (3 + 2ω) = 1 + 1 / (3 + 2ω)` bounded in `[1, 4/3]` for
ω ≥ 0, and the
ω = 0 metric f(R) value γ = 1 / 2 [55]. Non-linear f(R) gravity (`FRTheory`) replaces the
Einstein-Hilbert density R with f(R), modifying the algebraic field equations, recovering General
Relativity with Λ via `FRTheory.generalRelativity Λ`, deriving the `n`-dimensional and 4D `3 □f'`
trace identities, and supplying Starobinsky's `R + α R²` Legendre potential `(φ - 1)² / (8 α)` and
normalized Einstein-frame slow-roll plateau `V(φ) / φ² → 1 / (8 α)` [56]. By Ostrogradsky's
theorem (`HigherDerivativeOscillator`), a second-order higher-derivative benchmark Lagrangian
`L = ½ q̈² - ½ m² q²` has a degenerate kinetic Hessian matrix `Matrix.det oscillatorKineticHessian = 0` in
`(q̇, q̈)` and a canonical Hamiltonian linear in the position-conjugate momentum `p₁`, making it
unbounded below for any `v ≠ 0` in contrast to positive-definite first-order kinetic energy [57].
Cubic Galileon scalar-tensor theories (`CubicGalileon`) achieve second-order equations of motion
because their one-dimensional cubic density reduces to a total time derivative even under constant
velocity shifts `φ' ↦ φ' + c`, whereas exact shift symmetry forbids a non-trivial potential term
[58]. Chameleon scalar-tensor theories (`ChameleonModel`) feature an environment-dependent mass
that grows monotonically with ambient matter density, shrinking the Compton range and suppressing
fifth forces for screened bodies via the thin-shell parameter Δ = |δφ| / (2 β M_pl |Φ_N|) [59].

### Torsion, teleparallel, higher-dimensional, Lorentz-violating, massive, and PPN formalisms

Einstein-Cartan-Sciama-Kibble theory (`EinsteinCartanData`) relaxes the torsion-free constraint on
the affine connection, proving that any metric-compatible connection decomposes uniquely into the
Levi-Civita connection plus the contorsion tensor built from torsion, and inverting the algebraic
4D Palatini spin-torsion equation [60][81][82]. In the Teleparallel Equivalent of General Relativity
(TEGR), gravity is carried by the curvature-free Weitzenböck connection of an orthonormal `Tetrad`
and its torsion `superpotential` [61]; on flat FLRW cosmologies the general `torsionScalar` matches
`flrwTorsionScalar = 6 H²` and the Levi-Civita scalar curvature satisfies R_LC = -T + B up to the
total-divergence boundary term B [62], while non-linear f(T) = T + F(T) models (`FTTheory`) modify
the Friedmann expansion equation [63]. Lovelock higher-curvature gravity constructs the generalized
Kronecker delta `generalizedKroneckerDelta` and proves dimensional pigeonhole vanishing alongside antisymmetric
permutation-sum coset splits [64], defines `AlgebraicCurvature`, the quadratic Gauss-Bonnet scalar
𝒢 = R² - 4 R^a_b R^b_a + R^{cd}_{ab} R^{ab}_{cd}, and Lanczos variation tensor H^i_j [65], proves via
`lovelockContract5 = -8 H^i_j` that H^i_j vanishes identically in dimension n ≤ 4 (the 4D
Bach-Lanczos theorem) [83], and contrasts the 4D topological invariant with non-zero 5D dynamics on
`constantCurvature` spaces [84]. Five-dimensional Kaluza-Klein theory (`KaluzaKleinData`) unifies
4D General Relativity and Maxwell electromagnetism inside a 5D metric G_{AB} built from g_{μν},
four-potential A_μ, and dilaton φ, establishing the exact 5D inverse metric and `MetricTensor 5`
[66], unit-determinant upper-unitriangular vielbein factorization [67], diffeomorphism-to-U(1)
gauge equivalence under compact-circle shifts [68], and 4D Maxwell stress-energy tracelessness
together with the Kaluza miracle R^{(5)} = R^{(4)} - ¼ F_{ab} F^{ab} [69]. Einstein-Aether theory
(`AetherCouplings`) breaks local Lorentz boost invariance with a unit-timelike vector field u^a
(g_{ab} u^a u^b = -1) governed by four Jacobson-Mattingly couplings (c₁, c₂, c₃, c₄), yielding
explicit squared propagation speeds for the spin-2, spin-1, and spin-0 modes, the GW170817 luminal
graviton constraint s₂² = 1 ↔ c₁ + c₃ = 0, and the renormalized Newtonian constant
G_N = G_bare / (1 - (c₁ + c₄) / 2) [70]. Fierz-Pauli and de Rham-Gabadadze-Tolley (dRGT) massive
gravity formalize the Lorentz-invariant mass term -(m² / 4)(h_{ab} h^{ab} + α h²) on
`FierzPauliTheory`, proving that the ghost-free tuning α = -1 uniquely eliminates the sixth
longitudinal derivative mode and enforces vacuum tracelessness h = 0 [71], derive the van
Dam-Veltman-Zakharov (vDVZ) 4 / 3 static coupling ratio and 3 / 4 light-deflection discontinuity
between `massivePropagatorCoupling` and `grPropagatorCoupling`, both built on the shared
`MassiveGravityTheory` core [72][78], and construct the ghost-free
dRGT potential on `DRGTTheory` from elementary symmetric polynomials of trace powers [73]. Galactic
rotation-curve alternatives without non-baryonic dark matter are represented by Milgrom's Modified
Newtonian Dynamics (`MONDTheory`), which interpolates between the Newtonian regime a ≫ a₀ and the
deep-MOND regime a = √(a_N a₀) to produce asymptotically flat circular velocities v⁴ = G M a₀ and
bridges directly to Physlib's `pairGravityAcceleration` [74]{8}, by Bekenstein's relativistic
Tensor-Vector-Scalar (`TeVeSMetric`) disformal physical metric and its exact analytical
inverse [75], and by Moffat's Scalar-Tensor-Vector Gravity (`MOGTheory`) Yukawa-enhancement factor
`1 + α (1 - e^{-μ r})` and Yukawa-enhanced gravitational potential
`Φ(r) = -(G M / r) (1 + α (1 - e^{-μ r}))` [76]. The MOND interpolating function and the
pointwise AQUAL field equation are stated separately [90], the Euler-Lagrange residual of the
AQUAL action is derived with discrete and continuum first-variation steps [91], and Dirac's
degree-of-freedom formula is applied to the STVG and TeVeS field content [89]. Finally, the
Will-Nordtvedt Parameterized
Post-Newtonian (PPN) formalism unifies solar-system tests across metric theories via ten
dimensionless parameters (γ, β, ξ, α₁, α₂, α₃, ζ₁, ζ₂, ζ₃, ζ₄), classifying fully conservative and
semiconservative theories, embedding General Relativity, `BransDickeTheory`, metric f(R), and
Nordström gravity, and evaluating light deflection, Shapiro time delay, perihelion precession, and
the Nordtvedt Strong Equivalence Principle violation parameter η_N [77]{5}{6}.

## Lean References

1. PhyslibAlpha/Relativity/Tensors/Tensor2.lean — `Tensor2`, `IsSymm`
2. PhyslibAlpha/Relativity/Metrics/Basic.lean — `MetricTensor`, `MetricTensor.ginv_symm`,
   `MetricTensor.sum_ginv_mul_g_left`, `MetricTensor.sum_ginv_mul_g_right`,
   `MetricTensor.sum_ginv_mul_g_apply`, `MetricTensor.sum_mul_ginv_g_apply`
3. PhyslibAlpha/Relativity/Metrics/Minkowski.lean — `minkowskiMetric4`, `minkowskiMetric4_symm`,
   `minkowskiMetric4_mul_self`, `minkowskiMetric4_eq_neg_coMetric_repr`, `minkowski`,
   `minkowski_ginv_offdiag`, `metricTrace_minkowski`, `minkowskiMetricField`
4. PhyslibAlpha/Relativity/Metrics/Conformal/ConformalMetric.lean — `conformalRescaleMetric`,
   `conformalRescaleMetricInv`, `conformalMetric`
5. PhyslibAlpha/Relativity/Metrics/Conformal/NullVector.lean — `NullVector`, `nullVector_conformal_iff`
6. PhyslibAlpha/Relativity/Tensors/Riemann/RiemannTensor.lean — `RiemannTensor`, `RiemannTensor.ext`,
   `skew_first`, `zero_of_repeated_first`, `zero_of_repeated_last`, `swap_mixed`, `flat`,
   `frameSumOfSquares`
7. PhyslibAlpha/Relativity/Tensors/Ricci/RicciTensor.lean — `ricci`, `ricci_symm`, `ricci_of_diag`,
   `ricci_flat`
8. PhyslibAlpha/Relativity/Metrics/MetricTrace.lean — `metricTrace`, `metricTrace_diag`,
   `sum_ginv_mul_g`, `metricTrace_mul_g`
9. PhyslibAlpha/Relativity/Tensors/Ricci/RicciScalar.lean — `ricciScalar`,
   `ricciScalarOfRiemannTensor`, `ricciScalarOfRiemannTensor_eq_metricTrace`, `ricciScalarOfRiemannTensor_flat`,
   `ricciScalar_const`
10. PhyslibAlpha/Mathematics/Calculus/CoordDeriv.lean — `coordDeriv`, `coordDeriv_of_hasDerivAt`,
    `coordDeriv_const_slice`, `coordDeriv_const`, `coordDeriv_congr`, `coordDeriv_congr_nhds`,
    `coordDeriv_eq_fderiv`, `coordDeriv_comm`
11. PhyslibAlpha/Relativity/Metrics/CoordinateMetric.lean — `CoordinateMetric`,
    `CoordinateMetric.metricTensor`, `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`,
    `CoordinateMetric.IsGeodesic`, `CoordinateMetric.isGeodesic_iff`. The chart curvature operators
    moved out of this file: `Tensors.Riemann.riemann`, `Tensors.Ricci.ricciTensor`,
    `Tensors.Ricci.ricciScalar`, `Tensors.Einstein.einsteinTensor`.
12. PhyslibAlpha/Relativity/Tensors/Riemann/RiemannCurvature.lean — `riemannFromData`,
    `riemannFromData_congr`
13. PhyslibAlpha/Relativity/Metrics/Christoffel.lean — namespace `GeneralRelativity.Metrics`:
    `christoffel`, `christoffel_diag`, `christoffel_const`. The companion Riemann, Ricci, and
    Einstein modules supply the remaining component-level curvature operators and the
    constant-metric vanishing lemmas; the chart-level `CoordinateMetric` operators are in
    `CoordinateMetric.lean`.
14. PhyslibAlpha/Relativity/Tensors/Einstein/EinsteinTensor.lean — `einstein`, `einstein_symm`,
    `einstein_flat`, `metricTrace_einstein`, `ricciScalarOfRiemannTensor_eq_zero_of_einstein_eq_zero`,
    `vacuum_iff_ricci_flat`, `einsteinSpace_iff`
15. PhyslibAlpha/Relativity/Tensors/Einstein/EinsteinTensorConservation.lean — `CurvatureDerivatives`,
    `CurvatureDerivatives.einsteinDeriv`, `inertialDivergence`, `inertialDivergence_combination`,
    `inertialDivergence_einstein_eq_zero`, `combination_conserved_iff`
16. PhyslibAlpha/Relativity/Tensors/Maxwell/MaxwellStressEnergy.lean — `maxwellFieldInvariant`,
    `metricTrace_maxwellQuad`, `maxwellStressEnergy`, `maxwellStressEnergy_trace_zero`,
    `maxwellStressEnergyGaussian`, `maxwellStressEnergyGaussian_eq_smul`
17. PhyslibAlpha/Relativity/Tensors/Maxwell/MaxwellFieldStrength.lean — `emFieldStrengthComponents`,
    `emFieldStrengthComponents_antisymm`
18. PhyslibAlpha/Relativity/General/GeodesicSystem.lean — `Christoffel`, `GeodesicSystem`,
    `GeodesicSystem.accel`, `GeodesicSystem.field`, `IsGeodesic`, `contDiffAt_geodesicField`,
    `geodesic_ivp_exists`, `geodesic_ivp_exists_curve`, `geodesic_ivp_unique`,
    `GeodesicSystem.flat`, `geodesicField_zero`, `flat_geodesic`
19. PhyslibAlpha/Relativity/General/InitialData/Basic.lean — `InitialData`,
    `InitialData.momentumConstraint`,
    `InitialData.hamiltonianConstraint`, `InitialData.IsVacuumData`,
    `InitialData.hamiltonianConstraint_eq_ricciScalar_of_K_zero`,
    `InitialData.hamiltonianConstraint_eq_of_trace_zero`
20. PhyslibAlpha/Relativity/General/InitialData/FlatSlice.lean — `euclideanMetric3`, `flatInitialData`,
    `flatInitialData_hamiltonianConstraint_zero`, `flatInitialData_momentumConstraint_zero`, `flatInitialData_isVacuum`
21. PhyslibAlpha/Relativity/General/InitialData/AnisotropicSlice.lean —
    `anisotropicExtrinsicCurvature`, `anisotropicSliceData`,
    `anisotropicSliceData_hamiltonianConstraint`,
    `anisotropicSliceData_hamiltonianConstraint_ne_zero`
22. PhyslibAlpha/Relativity/General/Linearized/Basic.lean — `MetricPerturbation`,
    `MetricPerturbation.symm_apply`, `MetricPerturbation.IsC2At`, `MetricPerturbation.add`
23. PhyslibAlpha/Relativity/General/Linearized/TraceReversed.lean — `perturbationTrace`,
    `perturbationTrace_eq_metricTrace`, `traceReversed`, `traceReversed_trace`,
    `traceReversed_involutive`, `MetricPerturbation.traceReversed`
24. PhyslibAlpha/Relativity/General/Linearized/MinkowskiDalembertian.lean — `minkowskiDalembertian`,
    `minkowskiDalembertian_zero`, `minkowskiDalembertian_const_mul`,
    `minkowskiDalembertian_neg`, `minkowskiDalembertian_add`,
    `minkowskiDalembertian_eq_laplacian3_of_static`
25. PhyslibAlpha/Relativity/General/Linearized/LinearizedChristoffel.lean —
    `linearizedChristoffel`, `linearizedChristoffel_symm`,
    `differentiableAt_linearizedChristoffel`, `linearizedChristoffel_add_eventuallyEq`
26. PhyslibAlpha/Relativity/General/Linearized/LinearizedRiemann.lean — `linearizedRiemann`,
    `linearizedRiemann_antisymm`, `linearizedRiemann_add`
27. PhyslibAlpha/Relativity/General/Linearized/LinearizedRicci.lean — `linearizedRicci`,
    `linearizedRicciScalar`
28. PhyslibAlpha/Relativity/General/Linearized/LinearizedEinstein.lean — `linearizedEinstein`
29. PhyslibAlpha/Relativity/General/Linearized/GaugeTransform.lean — `pureGauge`, `gaugeTransform`,
    `linearizedRiemann_pureGauge`, `linearizedRiemann_gauge_invariant`,
    `linearizedRicci_gauge_invariant`, `linearizedEinstein_gauge_invariant`
30. PhyslibAlpha/Relativity/General/Linearized/LorenzGauge.lean — `lorenzDivergence`,
    `IsLorenzGauge`, `linearizedRicci_in_traceReversed`, `linearizedEinstein_in_traceReversed`,
    `linearizedEinstein_lorenz_gauge`
31. PhyslibAlpha/Relativity/General/Linearized/TTWave.lean — `ttWave`, `ttWave_trace_zero`,
    `traceReversed_ttWave`, `ttWave_lorenz_gauge`, `ttWave_linearizedEinstein_zero`
32. PhyslibAlpha/Relativity/General/Linearized/Laplacian3.lean — `laplacian3`,
    `spatialSliceEmbedding`, `spaceDeriv_comp_spatialSliceEmbedding`,
    `laplacian3_eq_space_laplacian`
33. PhyslibAlpha/Relativity/General/Linearized/NewtonianPerturbation.lean —
    `newtonianPerturbation`, `traceReversed_newtonianPerturbation`,
    `newtonianPerturbation_lorenz_gauge`, `newtonianPerturbation_linearizedEinstein_00`,
    `newtonianPerturbation_poisson_iff`
34. PhyslibAlpha/Relativity/General/GravitationalConstant.lean — `GravitationalConstant`,
    `gravitationalConstantDimension`, `gravitationalConstant`, `gravitationalConstant_in_SI`,
    `toWithDim`, `toWithDim_scaleUnit`, `exists_units_c_G_kB_eq_one`
35. PhyslibAlpha/Relativity/General/MinkowskiCoordinateMetric.lean — `minkowskiCoordinateMetric`,
    `minkowskiCoordinateMetric_christoffel`, `minkowskiCoordinateMetric_riemann`,
    `minkowskiCoordinateMetric_einsteinTensor`, `minkowskiCoordinateMetric_riemannFromData`,
    `minkowski_ricci_eq_zero`, `minkowski_ricciScalar_eq_zero`,
    `minkowski_einstein_eq_zero`, `minkowski_vacuum_iff_ricci_flat`
36. PhyslibAlpha/Relativity/Metrics/StaticSphericalMetric/Basic.lean — `StaticSphericalMetric`,
    `StaticSphericalMetric.metric`, `StaticSphericalMetric.metricInv`,
    `StaticSphericalMetric.metric_symm`, `StaticSphericalMetric.metric_mul_inv`,
    `StaticSphericalMetric.metricTensor`, `StaticSphericalMetric.toCoordinateMetric`
37. PhyslibAlpha/Relativity/Metrics/StaticSphericalMetric/Christoffel.lean —
    `StaticSphericalMetric.christoffel`, `StaticSphericalMetric.christoffel_eq`,
    `StaticSphericalMetric.eventually_christoffel_eq`, `StaticSphericalMetric.christoffelDeriv`,
    `StaticSphericalMetric.pd_christoffel_eq_deriv`, `StaticSphericalMetric.riemann_eq_data`,
    `StaticSphericalMetric.ricciTensor`, `StaticSphericalMetric.ricciScalar`,
    `StaticSphericalMetric.einsteinTensor`
38. PhyslibAlpha/Relativity/General/Schwarzschild/ElectricWeyl.lean — `electricPart`,
    `electricPart_symm`, `electricPart_trace`, `electricWeylRiemann`, `ricci_eq_zero`,
    `electricWeyl_frameSumOfSquares_eq`, `kretschmann_scalar`, `kretschmann_scalar_total`,
    `weyl_purely_electric`,
    `electricPart_from_metric`
39. PhyslibAlpha/Relativity/General/Schwarzschild/Basic.lean — `SchwarzschildSpacetime`,
    `SchwarzschildSpacetime.metricFn`, `SchwarzschildSpacetime.metric`,
    `SchwarzschildSpacetime.toStaticSpherical`, `SchwarzschildSpacetime.toCoordinateMetric`,
    `SchwarzschildSpacetime.metricFn_ofIncompressibleSphere`,
    `SchwarzschildSpacetime.christoffelTtr_from_metric`,
    `SchwarzschildSpacetime.christoffelRrr_from_metric`
40. PhyslibAlpha/Relativity/General/Schwarzschild/SchwarzschildCurvature.lean —
    `SchwarzschildSpacetime.riemann_components_from_coordinateMetric`,
    `SchwarzschildSpacetime.ricciTensor_eq_zero`,
    `SchwarzschildSpacetime.ricciScalar_eq_zero`, `SchwarzschildSpacetime.einsteinTensor_eq_zero`
41. PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean —
    `IncompressibleSphere`, `rs`, `chia`, `cosChia`, `cosChia_sq`, `cosChia_pos`,
    `cosChia_lt_one`, `rs_div_Ra`, `one_third_lt_cosChia_iff_rs`
42. PhyslibAlpha/Relativity/General/SchwarzschildDeSitter/DeSitterFrame.lean — `deSitterPart`,
    `SchwarzschildDeSitterSpacetime.frameSumOfSquares`, `SchwarzschildDeSitterSpacetime.frameSumOfSquares_eq`,
    `SchwarzschildDeSitterSpacetime.kretschmann`,
    `SchwarzschildDeSitterSpacetime.kretschmann_total`,
    `SchwarzschildDeSitterSpacetime.frameRicciTensor_eq`,
    `SchwarzschildDeSitterSpacetime.frameScalar_eq`,
    `SchwarzschildDeSitterSpacetime.frameEinstein_eq`,
    `SchwarzschildDeSitterSpacetime.frame_bianchi`,
    `SchwarzschildDeSitterSpacetime.frame_einstein_conserved`
43. PhyslibAlpha/Relativity/General/SchwarzschildDeSitter/Basic.lean —
    `SchwarzschildDeSitterSpacetime`, `SchwarzschildDeSitterSpacetime.metricFn`,
    `SchwarzschildDeSitterSpacetime.metricFnHalfDeriv`,
    `SchwarzschildDeSitterSpacetime.metric`, `SchwarzschildDeSitterSpacetime.metricInv`,
    `SchwarzschildDeSitterSpacetime.toStaticSpherical`,
    `SchwarzschildDeSitterSpacetime.toCoordinateMetric`,
    `SchwarzschildDeSitterSpacetime.christoffelTtr`,
    `SchwarzschildDeSitterSpacetime.christoffelRrr`, `SchwarzschildDeSitterSpacetime.weyl_rr`,
    `SchwarzschildDeSitterSpacetime.weyl_thetatheta`, `SchwarzschildDeSitterSpacetime.weyl_phiphi`
44. PhyslibAlpha/Relativity/General/SchwarzschildDeSitter/SchwarzschildDeSitterCurvature.lean —
    `SchwarzschildDeSitterSpacetime.christoffel`, `SchwarzschildDeSitterSpacetime.christoffelDeriv`,
    `SchwarzschildDeSitterSpacetime.christoffel_eq`,
    `SchwarzschildDeSitterSpacetime.riemann_components_from_metric`,
    `SchwarzschildDeSitterSpacetime.ricciTensor_eq`,
    `SchwarzschildDeSitterSpacetime.ricciScalar_eq`,
    `SchwarzschildDeSitterSpacetime.einsteinTensor_eq`
45. PhyslibAlpha/Relativity/General/ReissnerNordstrom/Basic.lean —
    `ReissnerNordstromSpacetime`, `ReissnerNordstromSpacetime.metricFn`,
    `ReissnerNordstromSpacetime.metric`, `ReissnerNordstromSpacetime.metricInv`,
    `ReissnerNordstromSpacetime.toStaticSpherical`,
    `ReissnerNordstromSpacetime.toCoordinateMetric`,
    `ReissnerNordstromSpacetime.coulombFieldStrength`,
    `ReissnerNordstromSpacetime.coulombFieldStrength_antisymm`,
    `ReissnerNordstromSpacetime.maxwellStressEnergy`,
    `ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell`
46. PhyslibAlpha/Relativity/General/Kerr/Basic.lean — `KerrSpacetime`, `KerrSpacetime.sigma`,
    `KerrSpacetime.delta`, `KerrSpacetime.axialFactor`, `KerrSpacetime.axialFactor_eq_sigma`,
    `KerrSpacetime.tphi_det_id`, `KerrSpacetime.metric`, `KerrSpacetime.metricInv`,
    `KerrSpacetime.metric_symm`, `KerrSpacetime.metricInv_mul_metric`,
    `KerrSpacetime.metric_mul_metricInv`, `KerrSpacetime.metricTensor`,
    `KerrSpacetime.metric_zero_spin`
47. PhyslibAlpha/Relativity/General/Kerr/KerrMetric.lean — `KerrSpacetime.metricCoordDeriv`,
    `KerrSpacetime.hasDerivAt_sigma_r`, `KerrSpacetime.hasDerivAt_sigma_theta`,
    `KerrSpacetime.hasDerivAt_delta_r`, `KerrSpacetime.pd_metric_eq`
48. PhyslibAlpha/Relativity/General/Kerr/ChristoffelForKerr.lean — `KerrSpacetime.christoffel`,
    `KerrSpacetime.christoffel_symm`, `KerrSpacetime.christoffel_eq`,
    `KerrSpacetime.eventually_christoffel_eq`, `KerrSpacetime.christoffelTrace`,
    `KerrSpacetime.sum_christoffel_trace`
49. PhyslibAlpha/Relativity/General/Kerr/KerrCurvature.lean — `KerrSpacetime.ricci`,
    `KerrSpacetime.einstein`, `KerrSpacetime.christoffelTraceDeriv_rr`,
    `KerrSpacetime.christoffelTraceDeriv_thetar`, `KerrSpacetime.christoffelTraceDeriv_rtheta`,
    `KerrSpacetime.christoffelTraceDeriv_thetatheta`, `KerrSpacetime.ricciTensor_eq_zero`,
    `KerrSpacetime.ricciScalar_eq_zero`, `KerrSpacetime.einsteinTensor_eq_zero`
50. PhyslibAlpha/Cosmology/FLRW/Basic.lean — `FLRWSpacetime`, `FLRWSpacetime.metric`,
    `FLRWSpacetime.metricInv`, `FLRWSpacetime.metric_symm`, `FLRWSpacetime.metric_mul_inv`,
    `FLRWSpacetime.metricTensor`, `FLRWSpacetime.toCoordinateMetric`
51. PhyslibAlpha/Cosmology/FLRW/ChristoffelForFriedmann.lean — `FLRWSpacetime.christoffel`,
    `FLRWSpacetime.christoffelDeriv`, `FLRWSpacetime.christoffel_eq`,
    `FLRWSpacetime.eventually_christoffel_eq`, `FLRWSpacetime.pd_christoffel_eq_deriv`,
    `FLRWSpacetime.riemann_eq_data_raw`
52. PhyslibAlpha/Cosmology/FLRW/FriedmannCurvature.lean — `FLRWSpacetime.riemann_eq_data`,
    `FLRWSpacetime.ricciTensor`, `FLRWSpacetime.ricciScalar`,
    `FLRWSpacetime.einsteinTensor`
53. PhyslibAlpha/Cosmology/FLRW/FriedmannEquations.lean — `flrwScaleFactorOfReal`,
    `FLRWSpacetime.ofCosmology`, `einsteinTensor_ofCosmology_iff_friedmann`,
    `friedmannSolution_of_einsteinTensor`, `FLRWSpacetime.einsteinTensor_00_iff_friedmann`,
    `FLRWSpacetime.einsteinTensor_spatial_iff_friedmann`,
    `FLRWSpacetime.einsteinTensor_iff_friedmann`
54. PhyslibAlpha/Relativity/Modified/Nordstrom.lean — `NordstromSpacetime`,
    `NordstromSpacetime.metric`, `NordstromSpacetime.metricInv`, `NordstromSpacetime.metricTensor`,
    `NordstromSpacetime.toCoordinateMetric`, `NordstromSpacetime.light_deflection_zero`,
    `NordstromSpacetime.christoffel`, `NordstromSpacetime.christoffel_eq`,
    `NordstromSpacetime.ricciScalar`, `NordstromSpacetime.einsteinFokker_iff`
55. PhyslibAlpha/Relativity/Modified/BransDicke.lean — `BransDickeTheory`,
    `BransDickeTheory.gamma`, `BransDickeTheory.gamma_eq_one_sub`,
    `BransDickeTheory.gamma_bounds`, `BransDickeTheory.cassini_deviation`,
    `BransDickeTheory.effectiveCouplingRatio`,
    `BransDickeTheory.effectiveCouplingRatio_eq_one_add`,
    `BransDickeTheory.effectiveCouplingRatio_bounds`, `BransDickeTheory.fR`,
    `BransDickeTheory.fR_gamma`,
    `gamma_tendsto_atTop`
56. PhyslibAlpha/Relativity/Modified/FRGravity.lean — `FRTheory`,
    `FRTheory.generalRelativity`, `FRTheory.starobinsky`, `FRTheory.algebraicFieldEqn`,
    `linear_is_einstein`, `trace_algebraicFieldEqn`, `trace_algebraicFieldEqn_four`,
    `starobinskyPotential`, `starobinsky_scalar_inversion`, `starobinskyPotential_eq`,
    `starobinsky_nonconstant_deriv`, `einsteinFramePotential`, `starobinsky_einsteinFrame`,
    `starobinsky_plateau`
57. PhyslibAlpha/Relativity/Modified/Ostrogradsky.lean — `HigherDerivativeOscillator`,
    `oscillatorKineticHessian`, `oscillatorKineticHessian_degenerate`,
    `HigherDerivativeOscillator.hamiltonian`,
    `HigherDerivativeOscillator.hamiltonian_add`,
    `HigherDerivativeOscillator.ostrogradsky_unbounded_below`
58. PhyslibAlpha/Relativity/Modified/Galileon.lean — `CubicGalileon`,
    `CubicGalileon.density`, `cubic_total_derivative`, `CubicGalileon.density_hasDerivAt`,
    `shift_total_derivative`
59. PhyslibAlpha/Relativity/Modified/ChameleonScreening.lean — `ChameleonModel`,
    `ChameleonModel.massSq`, `ChameleonModel.mass`, `ChameleonModel.mass_mono`,
    `ChameleonModel.range`, `ChameleonModel.range_shrinks`, `ChameleonModel.suppression`,
    `comptonRange`, `comptonRange_antitone`, `yukawaSuppression`, `yukawaSuppression_lt_half`,
    `thinShellParameter`, `screeningFactor`, `thin_shell_suppressed`
60. PhyslibAlpha/Relativity/Modified/EinsteinCartan/Basic.lean — `AffineConnection`,
    `EinsteinCartanData`, `EinsteinCartanData.torsion`, `EinsteinCartanData.torsion_antisymm`,
    `EinsteinCartanData.torsion_diag`, `torsion`, `torsion_antisymm`
61. PhyslibAlpha/Relativity/Modified/Teleparallel/Basic.lean — `Tetrad`,
    `Tetrad.weitzenbockConnection`, `Tetrad.mul_weitzenbockConnection`,
    `Tetrad.weitzenbockTorsion`, `Tetrad.weitzenbockTorsion_eq`,
    `Tetrad.weitzenbockTorsion_antisymm`, `superpotential`, `superpotential_antisymm`,
    `torsionScalar`
62. PhyslibAlpha/Relativity/Modified/Teleparallel/FLRWTorsion.lean — `flrwTetrad`,
    `flrwTetradInv`, `flrwTetrad_mul_inv`, `flrwTetradFrame`, `flrwWeitzenbock_hubble`,
    `flrwTorsionScalar`, `torsionScalar_flrw_eq_flrwTorsionScalar`,
    `flrwTorsionScalar_ofCosmology`, `flrwBoundaryTerm`,
    `ricciScalar_flrw_flat_eq_neg_torsion_add_boundary`
63. PhyslibAlpha/Relativity/Modified/Teleparallel/FTGravity.lean — `FTTheory`,
    `FTTheory.tegr`, `FTTheory.quadratic`, `FTTheory.friedmannLHS`, `FTTheory.friedmannLHS_tegr`,
    `FTTheory.friedmannLHS_quadratic`
64. PhyslibAlpha/Mathematics/GeneralizedKronecker.lean — `generalizedKroneckerDelta`,
    `generalizedKroneckerDelta_eq_zero_of_lt`, `generalizedKroneckerDelta_five_eq_sum_perm`, `perm_fin5_fiber_split`
65. PhyslibAlpha/Relativity/Modified/Lovelock/Basic.lean — `AlgebraicCurvature`,
    `AlgebraicCurvature.ricciMixed`, `AlgebraicCurvature.ricciScalar`, `AlgebraicCurvature.ricciSq`,
    `AlgebraicCurvature.riemannSq`, `AlgebraicCurvature.gaussBonnetScalar`,
    `AlgebraicCurvature.lanczosTensor`
66. PhyslibAlpha/Relativity/Modified/KaluzaKlein/Basic.lean — `KaluzaKleinData`,
    `KaluzaKleinData.metric`, `KaluzaKleinData.metric_symm`, `KaluzaKleinData.metricInv`,
    `KaluzaKleinData.metricInv_symm`, `KaluzaKleinData.gaugeShift`,
    `KaluzaKleinData.toMetricTensor`, `extendedPotential`, `metric4Ext`, `kkMetric`,
    `kkMetric_symm`, `contravariantPotential`, `kkMetricInv`, `kkMetricInv_mul_kkMetric`,
    `kkMetricInv_symm`, `kkMetric_mul_kkMetricInv`, `kkMetricTensor`
67. PhyslibAlpha/Relativity/Modified/KaluzaKlein/TriangularFactorization.lean —
    `kkTriangular`, `kkBlockDiag`, `det_kkTriangular`, `kkMetric_eq_triangular_conj`,
    `KaluzaKleinData.metric_eq_triangular_conj`
68. PhyslibAlpha/Relativity/Modified/KaluzaKlein/GaugeTransform.lean —
    `kkGaugeJacobian`, `det_kkGaugeJacobian`, `kkGaugeJacobian_pullback`,
    `KaluzaKleinData.gaugeJacobian_pullback`
69. PhyslibAlpha/Relativity/Modified/KaluzaKlein/KaluzaMiracle.lean — `maxwellFieldInvariant`,
    `maxwellStressEnergy`, `maxwellStressEnergy_trace_zero`, `KaluzaKleinData.ricci44`,
    `KaluzaKleinData.ricci5DHorizontal`, `KaluzaKleinData.scalar5D`, `KaluzaKleinData.kaluza_miracle`,
    `KaluzaKleinData.einstein4D_eq_zero_iff`
70. PhyslibAlpha/Relativity/Modified/EinsteinAether.lean — `AetherCouplings`,
    `AetherCouplings.c13`, `AetherCouplings.c14`, `AetherCouplings.c123`,
    `AetherCouplings.c1Sub3`, `IsUnitTimelike`, `minkowskiRestAether`,
    `minkowskiRestAether_unitTimelike`, `linUnitTimelike_time_zero`,
    `AetherCouplings.kineticTensor`, `AetherCouplings.kineticInvariant`,
    `AetherCouplings.lagrangian`, `AetherCouplings.lagrangian_on_shell`,
    `AetherCouplings.spin2SpeedSq`, `AetherCouplings.spin1SpeedSq`,
    `AetherCouplings.spin0SpeedSq`, `AetherCouplings.spin2SpeedSq_eq_one_iff`,
    `AetherCouplings.spin1SpeedSq_luminal_graviton`,
    `AetherCouplings.spin0SpeedSq_luminal_graviton`, `AetherCouplings.effectiveNewtonG`,
    `AetherCouplings.effectiveNewtonG_eq_bare_iff`
71. PhyslibAlpha/Relativity/Modified/MassiveGravity/FierzPauli.lean —
    `FierzPauliTheory`, `FierzPauliTheory.ghostFree`, `minkowskiContractionSq`,
    `FierzPauliTheory.lagrangian`, `FierzPauliTheory.massTensor`,
    `FierzPauliTheory.massTensor_trace`, `FierzPauliTheory.massTensor_trace_tuned`,
    `FierzPauliTheory.longitudinal_time_ghost_free_iff`,
    `FierzPauliTheory.traceless_of_zero_trace_source`
72. PhyslibAlpha/Relativity/Modified/MassiveGravity/VDVZ.lean — `grPropagatorCoupling`,
    `massivePropagatorCoupling`, `staticSource`, `vdvz_static_ratio`,
    `vdvz_light_deflection_ratio`
73. PhyslibAlpha/Relativity/Modified/MassiveGravity/DRGT.lean — `DRGTTheory`, `traceK`,
`traceKSq`, `traceKCube`, `elemSymm0`, `elemSymm1`, `elemSymm2`, `elemSymm3`, `elemSymm_isotropic3`,
    `DRGTTheory.potential`, `DRGTTheory.potential_vacuum_zero`
74. PhyslibAlpha/Relativity/Modified/MOND.lean — `MONDTheory`, `newtonianAcceleration`,
    `MONDTheory.deepMONDAcceleration`, `MONDTheory.Relation`, `MONDTheory.newtonian_limit`,
    `MONDTheory.deepMONDAcceleration_sq`, `MONDTheory.flat_rotation`, `newtonian_velocity_ne`,
    `simpleMu`, `standardMu`, `simpleMu_bounds`,
    `norm_pairGravityAcceleration_eq_newtonianAcceleration`
75. PhyslibAlpha/Relativity/Modified/TeVeS.lean — `TeVeSMetric`, `TeVeSMetric.metric`,
    `TeVeSMetric.metricInv`, `TeVeSMetric.symm`, `TeVeSMetric.lorentzian`,
    `TeVeSMetric.spatial`, `TeVeSMetric.mul_inv`, `TeVeSMetric.inv_mul`,
    `TeVeSMetric.metricTensor`, `tevesActionDensity`, `tevesScalarResidual`,
    `tevesEinsteinResidual`, `IsTeVeSSolution`
76. PhyslibAlpha/Relativity/Modified/MOG.lean — `MOGTheory`,
    `MOGTheory.yukawaEnhancementFactor`, `MOGTheory.potential`,
    `MOGTheory.yukawaEnhancementFactor_zero`, `MOGTheory.yukawaEnhancementFactor_alpha_zero`,
    `MOGTheory.yukawaEnhancementFactor_mu_zero`, `MOGTheory.yukawaEnhancementFactor_bounds`,
    `MOGTheory.yukawaEnhancementFactor_tendsto_atTop`, `stvgActionDensity`, `procaResidual`,
    `mogEinsteinResidual`, `IsMogSolution`
77. PhyslibAlpha/Relativity/Modified/PPNParameters.lean — `PPNParameters`,
    `IsFullyConservative`, `IsSemiconservative`, `IsFullyConservative.isSemiconservative`,
    `grPPN`, `bransDickePPN`, `fRMetricPPN`, `nordstromPPN`, `grPPN_isFullyConservative`,
    `bransDickePPN_isFullyConservative`, `bransDickePPN_zero_eq_fRMetricPPN`,
    `lightDeflectionFactor`, `shapiroDelayFactor`, `perihelionPrecessionFactor`,
    `nordtvedtParameter`, `lightDeflectionFactor_gr`, `lightDeflectionFactor_nordstrom`,
    `lightDeflectionFactor_fRMetric`, `perihelionPrecessionFactor_gr`,
    `perihelionPrecessionFactor_nordstrom`, `perihelionPrecessionFactor_bransDicke`,
    `nordtvedtParameter_gr`, `nordtvedtParameter_bransDicke`, `nordtvedtParameter_fRMetric`,
    `cassini_deviation_bransDickePPN`
78. PhyslibAlpha/Relativity/Modified/MassiveGravity/Basic.lean — `MassiveGravityTheory`,
    `MassiveGravityTheory.massSq`, `MassiveGravityTheory.propagatorCoupling`,
    `MassiveGravityTheory.generalRelativity`, `MassiveGravityTheory.fierzPauli`
79. PhyslibAlpha/Relativity/Tensors/PerfectFluidStressEnergy.lean — `perfectFluidStressEnergy`
80. PhyslibAlpha/Relativity/General/InitialData/CovariantDerivTensor2.lean —
    `InitialData.covariantDerivTensor2`
81. PhyslibAlpha/Relativity/Modified/EinsteinCartan/Contorsion.lean —
    `EinsteinCartanData.MetricCompatible`, `EinsteinCartanData.connection_unique`,
    `MetricCompatible`, `leviCivitaOfDeriv`, `leviCivitaOfDeriv_compatible`, `contorsion`,
    `contorsion_antisymm_outer`, `contorsion_torsion`, `connection_unique`
82. PhyslibAlpha/Relativity/Modified/EinsteinCartan/ModifiedTorsion.lean — `modifiedTorsion`,
    `invertModifiedTorsion`
83. PhyslibAlpha/Relativity/Modified/Lovelock/Contract5.lean — `lovelockContract5`,
    `lovelockContract5_eq_kronecker_sum`, `lovelockContract5_eq_zero_of_lt`,
    `lovelockContract5_eq_neg_eight_lanczos`, `bach_lanczos_lt_five`, `bach_lanczos_four`
84. PhyslibAlpha/Relativity/Modified/Lovelock/ConstantCurvature.lean — `constantCurvature`,
    `gaussBonnetScalar_constantCurvature_four`, `lanczosTensor_constantCurvature_five`
85. PhyslibAlpha/Relativity/General/Schwarzschild/Embedding.lean —
    `SchwarzschildSpacetime.toDeSitter`, `SchwarzschildSpacetime.toDeSitter_M`,
    `SchwarzschildSpacetime.toDeSitter_Λ`, `SchwarzschildSpacetime.toDeSitter_metricFn`,
    `SchwarzschildSpacetime.toDeSitter_metric`, `SchwarzschildSpacetime.toDeSitter_metricInv`
86. PhyslibAlpha/Relativity/General/ManifoldInterface.lean — `ChartSpacetime`, `minkowskiChart`,
    `ChartSpacetime.christoffel`, `ChartSpacetime.riemann`, `ChartSpacetime.IsCauchySurface`,
    `ChartSpacetime.IsGloballyHyperbolic`, `minkowskiChart_globallyHyperbolic`,
    `ChartSpacetime.Isometry`, `ChartSpacetime.Embedding`, `ChartSpacetime.IsIsometric`,
    `PartialChartSpacetime`, `PartialChartSpacetime.IsSmooth`, `PartialChartTransition`,
    `PartialChartTransition.refl`
87. PhyslibAlpha/Relativity/General/Schwarzschild/EddingtonFinkelstein.lean —
    `EddingtonFinkelstein.metric`, `EddingtonFinkelstein.metricInv`,
    `EddingtonFinkelstein.metricTensor`, `EddingtonFinkelstein.partialChart`,
    `EddingtonFinkelstein.partialChartDomain`, `EddingtonFinkelstein.partialChart_isSmooth`,
    `EddingtonFinkelstein.horizonTensor`, `EddingtonFinkelstein.horizonTensor_ginv_rr`,
    `EddingtonFinkelstein.horizonTensor_g_vr`, `EddingtonFinkelstein.ricciTensorOf_metric`,
    `EddingtonFinkelstein.ricciTensorOf_metric_horizon`, `EddingtonFinkelstein.tortoiseStar`,
    `EddingtonFinkelstein.deriv_tortoiseStar`
88. PhyslibAlpha/Relativity/General/Schwarzschild/KruskalSzekeres.lean —
    `KruskalSzekeres.metric`, `KruskalSzekeres.metricInv`, `KruskalSzekeres.metricTensor`,
    `KruskalSzekeres.horizonPoint`, `KruskalSzekeres.horizonTensor`,
    `KruskalSzekeres.horizonTensor_g_00`, `KruskalSzekeres.horizonTensor_g_11`,
    `KruskalSzekeres.horizonTensor_regular`, `KruskalSzekeres.partialChart`,
    `KruskalSzekeres.partialChartDomain`, `KruskalSzekeres.partialChart_isSmooth`,
    `KruskalSzekeres.horizonPoint_mem_partialChartDomain`
89. PhyslibAlpha/Relativity/Modified/DiracCounting.lean — `ConstraintCount`, `ConstraintCount.dof`,
    `procaCount_dof`, `unitVectorCount_dof`, `realScalarCount_dof`, `gravitonCount_dof`,
    `stvgCount_dof`, `tevesCount_dof`, `STVGContent`, `STVGContent.count`,
    `TeVeSContent`, `TeVeSContent.count`, `STVGContent.count_dof`, `TeVeSContent.count_dof`,
    `procaDiracMatrix_det`, `proca_constraints_second_class`, `smearedBracket_primary_gauss`,
    `smeared_constraints_second_class`, `unitVectorPrimary_first_class`,
    `smearedUnitVectorPrimary_first_class`
90. PhyslibAlpha/Relativity/Modified/MondFieldTheory.lean — `mondMu`, `tendsto_mondMu_div_self`,
    `mondMu_le_self`, `aqualActionDensity`, `aqualFieldResidual`, `IsAqualSolution`,
    `aqualFieldResidual_eq_zero_iff`, `MondFieldTheory`, `MondFieldTheory.actionDensity`,
    `MondFieldTheory.fieldResidual`
91. PhyslibAlpha/Relativity/Modified/AqualVariation.lean — `AqualFreeFunction`,
    `aqualLagrangianDensity1D`, `aqualMomentumDensity`, `aqualDivergence1D`,
    `aqualEulerLagrangeResidual_eq`, `aqual_euler_lagrange_iff`,
    `GraphDivergence.sum_link_mul_difference`,
    `discrete_stationary_iff`, `quadraticProfile_stationary`,
    `aqual_first_variation_eq_integral_residual`, `aqual_fundamental_lemma`
92. PhyslibAlpha/Relativity/General/Bianchi/Basic.lean — `Bianchi.covDeriv2_eq`,
    `Bianchi.covDeriv2Up_eq`, `Bianchi.covDerivRiemann_eq`, `Bianchi.covDiv2_eq`,
    `Bianchi.riemann_apply`, `Bianchi.metric_compat`, `Bianchi.inv_metric_compat`,
    `Bianchi.riemann_lower_skew_first`,
    `Bianchi.riemann_bianchi`, `Bianchi.riemann_lower_bianchi`,
    `Bianchi.riemann_lower_pair_symm`, `Bianchi.second_bianchi`,
    `Bianchi.coordDeriv_ginv`, `Bianchi.sum_covDerivRiemann_second_bianchi`,
93. PhyslibAlpha/Cosmology/FLRW/Perturbation.lean — `Cosmology.FLRW.ScalarPerturbation`,
    `Cosmology.FLRW.perturbationMetric`, `Cosmology.FLRW.bardeenPhi`,
    `Cosmology.FLRW.bardeenPsi`, `Cosmology.FLRW.bardeenPhi_invariant`,
    `Cosmology.FLRW.bardeenPsi_invariant`, `Cosmology.FLRW.anisotropicSource`,
    `Cosmology.FLRW.energyEquation`, `Cosmology.FLRW.momentumEquation`,
    `Cosmology.FLRW.pressureEquation`, `Cosmology.FLRW.PerturbedFieldEq`,
    `Cosmology.FLRW.perturbedFieldEq_gauge`
94. PhyslibAlpha/Relativity/General/InitialData/SpaceChart.lean — `SpaceChart`,
    `integral_divergence_box_eq_zero`
95. PhyslibAlpha/Relativity/General/InitialData/WaveCauchy.lean — `dAlembert`,
    `dAlembert_wave_equation`, `dAlembert_cauchy_data`, `hasDerivAt_dAlembert_t`
96. PhyslibAlpha/Relativity/General/InitialData/ReducedWave3D.lean — `planeWave3D`,
    `spatialLaplacian3D_planeWave3D`, `planeWave3D_wave_equation`, `planeWave3D_cauchy_data`
97. PhyslibAlpha/Relativity/General/InitialData/WaveEnergy.lean — `waveEnergy`,
    `hasDerivAt_waveEnergy`, `waveEnergy_eq_initial`, `wave_zero_of_zero_data`,
    `WaveSolutionOn`, `WaveSolutionOn.sub`, `wave_unique_of_same_data`
98. PhyslibAlpha/Relativity/General/InitialData/WaveEnergy3D.lean — `waveEnergy3D`,
    `hasDerivAt_waveEnergy3D`, `waveEnergy3D_eq_initial_of_divergence`, `waveFlux3D`,
    `waveEnergy3D_eq_initial_of_wave`, `waveEnergy3DIntegrand_nonneg`,
    `eq_zero_of_waveEnergy3D_eq_zero`, `WaveSolution3D`, `WaveSolution3D.sub`,
    `wave_zero_of_zero_data3D`, `wave_unique3D_of_same_data`
99. PhyslibAlpha/Relativity/General/InitialData/ChartInitialData.lean —
    `ChartSpacetime.spatialMetric`, `ChartSpacetime.spatialMetricField`,
    `spatialRiemannTensorOf`, `extrinsicDerivativeOf`,
    `spatialRiemannTensorOfConstMetric_eq_flat`, `ChartInitialData`
100. PhyslibAlpha/Relativity/General/InitialData/SobolevInitialData.lean — `sobolevH1NormSq1D`,
    `sobolev_embedding_1D`, `trace_estimate_1D`, `sobolevH1NormSq3D`, `l2_le_sobolevH1_3D`
101. PhyslibAlpha/Relativity/General/Schwarzschild/SchwarzschildManifold.lean —
    `schwarzschildSpacetime`, `Schwarzschild.SchwarzschildSpacetime.toStaticSpherical`,
    `Schwarzschild.SchwarzschildSpacetime.metricFn`,
    `Schwarzschild.SchwarzschildSpacetime.metric`,
    `Schwarzschild.exteriorPartialDomain`,
    `Schwarzschild.exteriorPartialDomain_isOpen`,
    `Schwarzschild.exteriorPartialChart`
102. PhyslibAlpha/Relativity/General/InitialData/ManifoldSobolev.lean — `ManifoldSobolev`
103. PhyslibAlpha/Relativity/General/InitialData/CauchyInterfaces.lean —
    `ReducedCauchyProblem`, `ReducedLocalExistenceCertificate`, `GaugeRecoveryProblem`,
    `GaugeRecoveryCertificate`, `DevelopmentInterface`, `MaximalDevelopmentCertificate`,
    `ChartSpacetime.IsChartDevelopment`, `ExplicitDevelopmentObligations`,
    `ExplicitDevelopmentCertificate`
104. PhyslibAlpha/Relativity/General/Linearized/LinearizedWaveGauge.lean —
    `Linearized.WaveGaugePerturbation`, `Linearized.ttWave_waveGauge`,
    `Linearized.linearizedEinstein_eq_zero_of_waveGauge`
105. PhyslibAlpha/Relativity/Metrics/Conformal/ConformalDecomposition.lean — `ConformalData`,
    `ConformalData.physicalMetric`, `ConformalData.extrinsicCurvature`,
    `hamiltonianResidual`, `linearisedHamiltonianResidual`, `momentumResidual`,
    `IsLichnerowiczYorkSolution`, `shiftMomentumResidual`, `IsShiftSolution`
106. PhyslibAlpha/Relativity/General/InitialData/ReducedCauchy.lean —
    `directionalWave3D`, `directionalWave3D_wave_equation`, `spatialLaplacian3D_add`,
    `harmonicGaugeCond`, `linearizedBox_reducedLocalExistence`, `ttWave_reduced_solution`,
    `flrw_reducedLocalExistence`
107. PhyslibAlpha/Relativity/General/InitialData/MaximalDevelopment.lean —
    `OrderedDevelopmentSystem`, `OrderedDevelopmentSystem.exists_maximal`,
    `OrderedDevelopmentSystem.unique_up_to_isometry`, `chartDevelopmentInterface`,
    `intervalDevelopmentSystem`, `intervalMaximalDevelopmentCertificate`
108. PhyslibAlpha/Relativity/General/InitialData/GaugeRecovery.lean —
    `bianchi_constraint_propagation_split`, `linearizedBox_gaugeRecovery`,
    `flrw_constraint_propagates`, `flrw_full_einstein_of_reduced`, `flrw_gaugeRecovery`
109. PhyslibAlpha/Relativity/General/InitialData/ExplicitDevelopments.lean —
    `explicitSolutionObligations`, `explicitSolutions_certificate`

110. PhyslibAlpha/Relativity/General/Bianchi/Contracted.lean — `Bianchi.differentiableAt_riemann`,
    `Bianchi.contracted_bianchi`, `Bianchi.covDiv_einstein_eq_zero`,
    `Bianchi.sum_ginv_covDerivRiemann_ricci`, `Bianchi.sum_ginv_covDerivRiemann_scalar`,
    `Bianchi.sum_ginv_riemann_ricci`, `Bianchi.sum_ginv_covDerivRiemann_ricci_div`
111. PhyslibAlpha/Relativity/General/Bianchi/Chart.lean — `Bianchi.chartSpacetime_second_bianchi`,
    `Bianchi.chartSpacetime_covDiv_einstein_eq_zero`

## References

1. Units API map — Physlib/Units/API-map.md
2. R. M. Wald, *General Relativity*, University of Chicago Press, 1984.
3. C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973.
4. S. M. Carroll, *Lecture Notes on General Relativity*, 1997, https://arxiv.org/abs/gr-qc/9712019.
5. C. M. Will, *Theory and Experiment in Gravitational Physics*, 2nd ed., Cambridge University
   Press, 2018.
6. C. M. Will, *The Confrontation between General Relativity and Experiment*, *Living Reviews in
   Relativity* 17 (2014), 4, doi:10.12942/lrr-2014-4.
7. B. Bertotti, L. Iess, and P. Tortora, *A Test of General Relativity Using Radio Links with the
   Cassini Spacecraft*, *Nature* 425 (2003), 374–376, doi:10.1038/nature01997.
8. B. Famaey and S. S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational Phenomenology and
   Relativistic Extensions*, *Living Reviews in Relativity* 15 (2012), 10, doi:10.12942/lrr-2012-10.
