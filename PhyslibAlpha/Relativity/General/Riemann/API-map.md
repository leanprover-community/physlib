# Riemann Curvature Tensor

## Abstract (Alpha)

The Riemann curvature tensor measures the intrinsic curvature of a pseudo-Riemannian spacetime
manifold through the failure of covariant derivatives to commute and the relative acceleration of
nearby geodesics. This API formalizes symmetric coordinate metrics with their inverse fields on a
regular chart domain, the Levi-Civita Christoffel symbols and metric compatibility, the mixed-index
coordinate Riemann tensor both from metric derivatives and from explicit connection data, the
covariant Riemann tensor with its pair symmetries and first Bianchi identity, and the
index-lowering relation proving those covariant symmetries for regular twice-differentiable
metrics and locally constant metrics.

## Content (Alpha)

### Coordinate metrics and the Levi-Civita connection

A metric on an `n`-dimensional coordinate chart pairs a symmetric covariant metric tensor
`g_{ij}(x)` with its contravariant inverse `g^{ij}(x)` on the regular coordinate domain where
left and right matrix inverses coincide [1]{1}{3}. Constant invertible symmetric matrices and the
`(d + 1)`-dimensional Minkowski spacetime metric instantiate this structure globally [1]. On the
regular domain, `ginv` agrees with the matrix inverse, symmetry of the covariant metric implies
symmetry of the inverse metric, and matrix multiplication yields the componentwise Kronecker delta
contractions [1]{1}{3}. Whenever the metric is differentiable in the interior of the regular
domain, the inverse metric is differentiable there as well [1].

The Levi-Civita Christoffel symbols of the second kind are assembled from coordinate-axis partial
derivatives of the metric [2][3]{1}{2}{4}. They are automatically torsion-free in their lower
indices, and for a diagonal inverse metric their contraction sum reduces to a single term
[3]{1}{4}. For a twice-differentiable metric in the interior of the regular domain, the Christoffel
symbols are differentiable [3]. Around points where the metric is locally constant, the Christoffel
symbols vanish identically, and throughout the regular domain they satisfy metric compatibility
`∇_l g_{kj} = 0` alongside the second-derivative expansion of `g_{ασ}` [3]{1}{4}.

### Coordinate Riemann curvature and covariant symmetries

In the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the mixed-index Riemann curvature
tensor combines coordinate partial derivatives of connection coefficients with quadratic connection
products. It can be evaluated either directly from explicit connection coefficients and analytic
derivatives [4] or by differentiating the Christoffel symbols of a coordinate metric [5]{1}{2}{5}.
Both forms are antisymmetric in their final two curvature indices, obey the algebraic first Bianchi
identity when the connection is torsion-free, and vanish for zero connection data or locally
constant metrics [4][5]{1}{5}. Whenever closed-form connection expressions match the metric's
Christoffel symbols locally, the metric Riemann tensor coincides with the connection-data formula
without re-differentiating the metric [4][5].

Lowering the first index of the mixed coordinate Riemann tensor yields covariant components
`R_{ρσμν}` satisfying last-pair antisymmetry and the algebraic first Bianchi identity
[6]{1}{5}. In the interior of the regular domain of a twice continuously differentiable metric,
Schwarz mixed-derivative symmetry applied to the second-derivative metric expansion [3] relates
`R_{ασμν} + R_{σαμν}` to the commutator of partial derivatives, proving first-pair antisymmetry and
pair-exchange symmetry [6]{1}{5}.

At the covariant tensor level, a `(0, 4)` Riemann tensor carries antisymmetry in its last index
pair, pair-exchange symmetry `R_{ijkl} = R_{klij}`, and the first Bianchi identity [7]{1}{2}. These
three axioms imply first-pair antisymmetry and force components with repeated indices in either
pair to vanish [7]{1}{2}. Conversely, antisymmetry in both index pairs together with the first
Bianchi identity implies pair-exchange symmetry [7]. Through this relation, any regular
twice-differentiable coordinate metric yields a complete covariant Riemann tensor, while constant,
Minkowski, and locally constant metrics reduce directly to the flat curvature tensor
[7][8]{1}{5}.

Contractions of the Riemann tensor to the Ricci tensor, scalar curvature, and divergence-free
Einstein tensor, as well as the differential second Bianchi identity, are planned extensions.
[TODO] Coordinate-free covariant differentiation and curvature on general smooth manifolds are
likewise planned extensions. [TODO]

## Lean References

1. PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean — `CoordinateMetric`,
   `CoordinateMetric.ofInvLeft`, `CoordinateMetric.const`, `CoordinateMetric.minkowski`,
   `CoordinateMetric.ginv_eq_inv`, `CoordinateMetric.ginv_symm`,
   `CoordinateMetric.ginv_differentiableAt`, `CoordinateMetric.sum_g_mul_ginv`,
   `CoordinateMetric.sum_ginv_mul_g`
2. PhyslibAlpha/Mathematics/Calculus/CoordDeriv.lean — `coordDeriv`, `coordDeriv_comm`
3. PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean —
   `CoordinateMetric.christoffel`, `CoordinateMetric.christoffel_formula`,
   `CoordinateMetric.christoffel_symm`, `CoordinateMetric.christoffel_diag`,
   `CoordinateMetric.christoffel_differentiableAt`, `CoordinateMetric.christoffel_congr_nhds`,
   `CoordinateMetric.christoffel_const`, `CoordinateMetric.christoffel_eventuallyEq_zero_of_const`,
   `CoordinateMetric.metric_compatibility`, `CoordinateMetric.metric_compatibility_nhds`,
   `CoordinateMetric.coordDeriv_christoffel_mul_g`, `CoordinateMetric.coordDeriv_coordDeriv_g`
4. PhyslibAlpha/Relativity/General/RiemannOfConnection.lean — `riemannOfConnection`,
   `riemannOfConnection_formula`, `riemannOfConnection_congr`, `riemannOfConnection_skew_last`,
   `riemannOfConnection_first_bianchi`, `riemannOfConnection_zero`
5. PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean — `CoordinateMetric.riemann`,
   `CoordinateMetric.riemann_formula`, `CoordinateMetric.riemann_eq_riemannOfConnection`,
   `CoordinateMetric.riemann_skew_last`, `CoordinateMetric.riemann_first_bianchi`,
   `CoordinateMetric.riemann_eq_riemannOfConnection_of_eq`,
   `CoordinateMetric.riemann_eq_riemannOfConnection_of_eventuallyEq`,
   `CoordinateMetric.riemann_const`
6. PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean —
   `CoordinateMetric.covariantRiemann`, `CoordinateMetric.covariantRiemann_formula`,
   `CoordinateMetric.covariantRiemann_skew_last`,
   `CoordinateMetric.covariantRiemann_first_bianchi`, `CoordinateMetric.covariantRiemann_const`,
   `CoordinateMetric.covariantRiemann_add_swap_eq_comm`,
   `CoordinateMetric.covariantRiemann_skew_first`, `CoordinateMetric.covariantRiemann_pair_symm`
7. PhyslibAlpha/Relativity/General/Riemann/Basic.lean — `RiemannTensor`,
   `RiemannTensor.pair_symm_of_skew`, `RiemannTensor.ofSkew`, `RiemannTensor.flat`,
   `RiemannTensor.flat_comp`, `RiemannTensor.skew_first`, `RiemannTensor.zero_of_repeated_first`,
   `RiemannTensor.zero_of_repeated_last`, `RiemannTensor.swap_mixed`
8. PhyslibAlpha/Relativity/General/CoordinateMetric/ToRiemannTensor.lean —
   `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_comp`,
   `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_comp`,
   `CoordinateMetric.toRiemannTensorOfC2_eq_flat_of_const`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst_comp`,
   `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat`,
   `CoordinateMetric.const_toRiemannTensorOfLocallyConst_eq_flat`,
   `CoordinateMetric.minkowski_toRiemannTensorOfC2_eq_flat`

## References

1. R. M. Wald, *General Relativity* (University of Chicago Press, 1984), Ch. 2 (Sec. 2.3) & Ch. 3
   (Sec. 3.1–3.2).
2. C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (W. H. Freeman, 1973), Ch. 8
   (Sec. 8.4–8.5), Ch. 11 (Sec. 11.4), & Ch. 13 (Sec. 13.1, 13.5).
3. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
   (https://arxiv.org/pdf/gr-qc/9712019#page=54).
4. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Christoffel Connection
   (https://arxiv.org/pdf/gr-qc/9712019#page=66).
5. S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
   (https://arxiv.org/pdf/gr-qc/9712019#page=80).
