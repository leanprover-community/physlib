# Riemann Curvature Tensor

## Abstract (Alpha)

The Riemann curvature tensor measures the intrinsic curvature of a pseudo-Riemannian spacetime
manifold through the failure of covariant derivatives to commute and the relative acceleration of
nearby geodesics. This API formalizes symmetric coordinate metrics with their inverse fields on a
regular chart domain, the Levi-Civita Christoffel symbols and metric compatibility, the mixed-index
coordinate Riemann tensor both from metric derivatives and from explicit connection data, the
algebraic covariant Riemann tensor with its pair symmetries and first Bianchi identity, and the
metric-lowering bridge proving those covariant symmetries for regular twice-differentiable metrics
and locally constant metrics.

## Content (Alpha)

### Coordinate metrics and the Levi-Civita connection

A metric on an `n`-dimensional coordinate chart pairs a symmetric covariant metric tensor
`g_{ij}(x)` with its contravariant inverse `g^{ij}(x)` on the regular coordinate domain where
left and right matrix inverses coincide [1]{1}{3}. On that regular domain, symmetry of the
covariant metric implies symmetry of the inverse metric and gives the componentwise Kronecker
delta contractions [1]{1}{3}. Using coordinate-axis partial derivatives along basis directions [2],
the Levi-Civita Christoffel symbols of the second kind are assembled from first partial derivatives
of the metric, inheriting smoothness from twice-differentiable metrics, automatically satisfying
torsion-free symmetry in their lower indices, collapsing on diagonal inverse metrics, vanishing
identically around points where the metric is locally constant, and satisfying metric
compatibility on the regular domain [3]{1}{2}{4}.

### Coordinate Riemann curvature and algebraic symmetries

In the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the mixed-index Riemann curvature
tensor is expressed in terms of partial derivatives and quadratic products of connection
coefficients either for an arbitrary linear connection from explicit connection data [4] or by
differentiating the Christoffel symbols of a coordinate metric [5]{1}{2}{5}. The coordinate
curvature tensor agrees with the connection-data formula whenever the connection coefficients and
required partial derivatives match locally, is antisymmetric in its final two curvature indices,
satisfies the algebraic first Bianchi identity from torsion-free symmetry, and vanishes for
locally constant metrics [4][5]{1}{5}.

Lowering the first index of the mixed coordinate Riemann tensor gives covariant components obeying
last-pair antisymmetry and the algebraic first Bianchi identity [6]{1}{5}. When the metric is
twice continuously differentiable in the interior of the regular domain with differentiable
Christoffel symbols, Schwarz mixed-derivative symmetry relates the symmetric first-pair sum to the
commutator of second coordinate derivatives, implying first-pair antisymmetry and pair-exchange
symmetry [6]{1}{5}. Algebraically, a covariant `(0, 4)` Riemann tensor satisfies antisymmetry in
its last index pair, pair-exchange symmetry `R_{ijkl} = R_{klij}`, and the first Bianchi identity,
which together imply antisymmetry in the first index pair and vanishing of components with repeated
indices; conversely, antisymmetry in both index pairs and the first Bianchi identity imply
pair-exchange symmetry [7]{1}{2}. This packages the covariant coordinate curvature of a regular
twice-differentiable metric into a complete algebraic Riemann tensor, and identifies the algebraic
curvature of any locally constant metric with the flat curvature tensor [7][8]{1}{5}.

Contractions of the Riemann tensor to the Ricci tensor, scalar curvature, and divergence-free
Einstein tensor, as well as the differential second Bianchi identity, are planned extensions.
[TODO] Coordinate-free covariant differentiation and curvature on general smooth manifolds are
likewise planned extensions. [TODO]

## Lean References

1. PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean — `CoordinateMetric`,
   `CoordinateMetric.ofInvLeft`, `CoordinateMetric.ginv_symm`, `CoordinateMetric.sum_g_mul_ginv`,
   `CoordinateMetric.sum_ginv_mul_g`
2. PhyslibAlpha/Mathematics/Calculus/CoordDeriv.lean — `coordDeriv`, `coordDeriv_comm`
3. PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean —
   `CoordinateMetric.christoffel`, `CoordinateMetric.christoffel_formula`,
   `CoordinateMetric.christoffel_symm`, `CoordinateMetric.christoffel_diag`,
   `CoordinateMetric.christoffel_differentiableAt`, `CoordinateMetric.christoffel_congr_nhds`,
   `CoordinateMetric.christoffel_const`, `CoordinateMetric.christoffel_eventuallyEq_zero_of_const`,
   `CoordinateMetric.metric_compatibility`, `CoordinateMetric.metric_compatibility_nhds`
4. PhyslibAlpha/Relativity/General/RiemannOfConnection.lean — `riemannOfConnection`,
   `riemannOfConnection_formula`, `riemannOfConnection_congr`, `riemannOfConnection_skew_last`,
   `riemannOfConnection_zero`
5. PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean — `CoordinateMetric.riemann`,
   `CoordinateMetric.riemann_formula`, `CoordinateMetric.riemann_eq_riemannOfConnection`,
   `CoordinateMetric.riemann_skew_last`, `CoordinateMetric.riemann_first_bianchi`,
   `CoordinateMetric.riemann_of_connection`, `CoordinateMetric.riemann_of_connection_eventuallyEq`,
   `CoordinateMetric.riemann_const`
6. PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean —
   `CoordinateMetric.covariantRiemann`, `CoordinateMetric.covariantRiemann_formula`,
   `CoordinateMetric.covariantRiemann_skew_last`,
   `CoordinateMetric.covariantRiemann_first_bianchi`, `CoordinateMetric.covariantRiemann_const`,
   `CoordinateMetric.covariantRiemann_add_swap_eq_comm`,
   `CoordinateMetric.covariantRiemann_skew_first`, `CoordinateMetric.covariantRiemann_pair_symm`
7. PhyslibAlpha/Relativity/General/Riemann/Basic.lean — `RiemannTensor`, `RiemannTensor.ofSkew`,
   `RiemannTensor.skew_first`, `RiemannTensor.zero_of_repeated_first`,
   `RiemannTensor.zero_of_repeated_last`, `RiemannTensor.swap_mixed`, `RiemannTensor.flat`,
   `RiemannTensor.flat_comp`
8. PhyslibAlpha/Relativity/General/Riemann/ToRiemannTensor.lean —
   `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_comp`,
   `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_comp`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst_comp`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat`

## References

1. R. M. Wald, *General Relativity* (University of Chicago Press, 1984), Ch. 2 (Sec. 2.3) & Ch. 3
   (Sec. 3.1–3.2).
2. C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (W. H. Freeman, 1973), Ch. 8
   (Sec. 8.4–8.5), Ch. 11 (Sec. 11.4), & Ch. 13 (Sec. 13.1, 13.5).
3. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
   (https://arxiv.org/pdf/gr-qc/9712019#page=48).
4. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Christoffel Connection
   (https://arxiv.org/pdf/gr-qc/9712019#page=63).
5. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
   (https://arxiv.org/pdf/gr-qc/9712019#page=72).
