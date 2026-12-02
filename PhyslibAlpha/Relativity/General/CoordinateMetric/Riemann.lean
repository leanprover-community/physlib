/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.RiemannOfConnection

/-!

# Coordinate Riemann curvature

Mixed-index `(1, 3)` Riemann curvature tensor of a spacetime coordinate metric field in
`realLorentzTensor d`.

## i. Overview

Using the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the coordinate Riemann
curvature tensor of a metric field on `SpaceTime d` is the `(1, 3)` real Lorentz tensor
`C.riemann x : ℝT[d, .up, .down, .down, .down]` with components
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`.
Antisymmetry in the last pair and the algebraic first Bianchi identity hold directly in tensor
index notation. Whenever closed-form connection expressions match the metric's Christoffel symbols
locally, `CoordinateMetric.riemann` reduces to `riemannOfConnection`, and for a locally constant
metric the curvature tensor vanishes identically.

## ii. Key results

- `CoordinateMetric.riemannComp` : mixed-index curvature components `R^ρ_{σμν}` on `SpaceTime d`.
- `CoordinateMetric.riemann` : mixed-index `(1, 3)` Riemann curvature tensor
  `ℝT[d, .up, .down, .down, .down]` of a coordinate metric.
- `CoordinateMetric.riemann_basis_repr_apply` : standard-basis components of `riemann`.
- `CoordinateMetric.riemann_eq_riemannOfConnection` : identification with `riemannOfConnection`.
- `CoordinateMetric.riemann_skew_last` : antisymmetry in the last two curvature indices in tensor
  index notation.
- `CoordinateMetric.riemann_first_bianchi` : first (algebraic) Bianchi identity in tensor index
  notation.
- `CoordinateMetric.riemannComp_eq_riemannOfConnectionComp_of_eq`,
  `CoordinateMetric.riemannComp_eq_riemannOfConnectionComp_of_eventuallyEq` : agreement with
  analytic connection expressions.
- `CoordinateMetric.riemann_const` : vanishing curvature tensor for a locally constant metric.

## iii. Table of contents

- A. Coordinate Riemann curvature of a metric
  - A.1. Agreement with closed-form connection expressions
  - A.2. Locally constant metrics

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=83). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Coordinate Riemann curvature of a metric

Differentiating the Levi-Civita Christoffel symbols gives the mixed-index Riemann tensor
`R^ρ_{σμν} : ℝT[d, .up, .down, .down, .down]` in the commutator convention
`[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`.

-/

/-- Mixed-index components of the coordinate Riemann curvature tensor of a metric on `SpaceTime d`:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemannComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ μ (fun y => C.christoffel y ρ ν σ) x
    - ∂_ ν (fun y => C.christoffel y ρ μ σ) x
    + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
          - C.christoffel x ρ ν l * C.christoffel x l μ σ)

/-- Coordinate Riemann curvature tensor of a metric in mixed-index `(1, 3)` form
`ℝT[d, .up, .down, .down, .down]`. -/
noncomputable def riemann {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    ℝT[d, .up, .down, .down, .down] :=
  riemannOfConnection (C.christoffel x)
    (fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x)

/-- Explicit spacetime-derivative formula for `riemannComp`. -/
lemma riemannComp_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν =
      ∂_ μ (fun y => C.christoffel y ρ ν σ) x
        - ∂_ ν (fun y => C.christoffel y ρ μ σ) x
        + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l μ σ) :=
  rfl

/-- Standard-basis components of `CoordinateMetric.riemann` agree with `riemannComp`. -/
@[simp]
lemma riemann_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.up, .down, .down, .down]) :
    (Tensor.basis _).repr (C.riemann x) b = C.riemannComp x (b 0) (b 1) (b 2) (b 3) := by
  simp [riemann, riemannComp, riemannOfConnectionComp]

/-- The coordinate Riemann tensor equals `riemannOfConnection` evaluated at the metric's
Christoffel symbols and their spacetime partial derivatives. -/
lemma riemann_eq_riemannOfConnection {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    C.riemann x =
      riemannOfConnection (C.christoffel x)
        (fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x) :=
  rfl

/-- Antisymmetry of `riemannComp` in its last two curvature indices:
`R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemannComp_skew_last {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν = -C.riemannComp x ρ σ ν μ :=
  riemannOfConnectionComp_skew_last (C.christoffel x)
    (fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x) ρ σ μ ν

/-- Antisymmetry of the coordinate Riemann tensor in its last two curvature indices in tensor index
notation: `{C.riemann x | ρ σ μ ν = -(C.riemann x | ρ σ ν μ)}ᵀ`. -/
lemma riemann_skew_last {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    {C.riemann x | ρ σ μ ν = -(C.riemann x | ρ σ ν μ)}ᵀ :=
  riemannOfConnection_skew_last _ _

/-- Algebraic first Bianchi identity for the coordinate Riemann components:
`R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0`. -/
lemma riemannComp_first_bianchi {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν + C.riemannComp x ρ μ ν σ + C.riemannComp x ρ ν σ μ = 0 :=
  riemannOfConnectionComp_first_bianchi (C.christoffel x)
    (fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x)
    ρ σ μ ν (fun k i j => C.christoffel_symm x k i j)
    (fun α k i j => by
      have hsym : (fun y => C.christoffel y k i j) = fun y => C.christoffel y k j i :=
        funext fun y => C.christoffel_symm y k i j
      rw [hsym])

/-- Algebraic first Bianchi identity for the coordinate Riemann tensor in tensor index notation:
`{C.riemann x | ρ σ μ ν + C.riemann x | ρ μ ν σ + C.riemann x | ρ ν σ μ}ᵀ = 0`. -/
lemma riemann_first_bianchi {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    {C.riemann x | ρ σ μ ν + C.riemann x | ρ μ ν σ + C.riemann x | ρ ν σ μ}ᵀ = 0 :=
  riemannOfConnection_first_bianchi (C.christoffel x)
    (fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x)
    (fun k i j => C.christoffel_symm x k i j)
    (fun α k i j => by
      have hsym : (fun y => C.christoffel y k i j) = fun y => C.christoffel y k j i :=
        funext fun y => C.christoffel_symm y k i j
      rw [hsym])

/-!

### A.1. Agreement with closed-form connection expressions

When the Christoffel symbols of a metric agree with closed-form connection expressions at or near
a spacetime point, the coordinate Riemann components can be evaluated directly from
`riemannOfConnectionComp` using analytic derivatives rather than re-differentiating `g_{ij}`.

-/

/-- The coordinate Riemann components agree with `riemannOfConnectionComp` when the connection
coefficients match at the evaluation point and the two partial derivatives `∂_μ Γ^ρ_{νσ}` and
`∂_ν Γ^ρ_{μσ}` take the supplied values there. -/
lemma riemannComp_eq_riemannOfConnectionComp_of_eq {d : ℕ} (C : CoordinateMetric d)
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d)
    (hΓ : ∀ a b c, C.christoffel x a b c = Γ a b c)
    (hd1 : ∂_ μ (fun y => C.christoffel y ρ ν σ) x = dΓ μ ρ ν σ)
    (hd2 : ∂_ ν (fun y => C.christoffel y ρ μ σ) x = dΓ ν ρ μ σ) :
    C.riemannComp x ρ σ μ ν = riemannOfConnectionComp Γ dΓ ρ σ μ ν :=
  riemannOfConnectionComp_congr
    (Γ := C.christoffel x)
    (dΓ := fun α a b c => ∂_ α (fun z => C.christoffel z a b c) x)
    ρ σ μ ν hΓ hd1 hd2

/-- The coordinate Riemann components agree with `riemannOfConnectionComp` when the connection
coefficients match at the evaluation point, the differentiated components agree in a neighborhood of
that point, and their partial derivatives equal the supplied values there. -/
lemma riemannComp_eq_riemannOfConnectionComp_of_eventuallyEq {d : ℕ} (C : CoordinateMetric d)
    (G : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d)
    (hG : ∀ a b c, C.christoffel x a b c = G x a b c)
    (h1_eq : (fun y => C.christoffel y ρ ν σ) =ᶠ[nhds x] fun y => G y ρ ν σ)
    (h2_eq : (fun y => C.christoffel y ρ μ σ) =ᶠ[nhds x] fun y => G y ρ μ σ)
    (hd1 : ∂_ μ (fun y => G y ρ ν σ) x = dΓ μ ρ ν σ)
    (hd2 : ∂_ ν (fun y => G y ρ μ σ) x = dΓ ν ρ μ σ) :
    C.riemannComp x ρ σ μ ν = riemannOfConnectionComp (G x) dΓ ρ σ μ ν :=
  C.riemannComp_eq_riemannOfConnectionComp_of_eq (G x) dΓ x ρ σ μ ν hG
    (by rw [spaceTimeDeriv_congr_nhds μ h1_eq, hd1])
    (by rw [spaceTimeDeriv_congr_nhds ν h2_eq, hd2])

/-!

### A.2. Locally constant metrics

A locally constant metric has identically zero Christoffel symbols in a neighborhood of the
point, so its coordinate Riemann curvature tensor vanishes there.

-/

/-- If the metric is constant in a neighborhood of a spacetime point, its coordinate Riemann
curvature components vanish there. -/
lemma riemannComp_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν = 0 := by
  have hc := fun a b c => C.christoffel_eventuallyEq_zero_of_const x hg a b c
  rw [C.riemannComp_eq_riemannOfConnectionComp_of_eventuallyEq (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    x ρ σ μ ν (fun a b c => (hc a b c).eq_of_nhds) (hc ρ ν σ) (hc ρ μ σ)
    (spaceTimeDeriv_const μ 0 x) (spaceTimeDeriv_const ν 0 x),
    riemannOfConnectionComp_zero]

/-- If the metric is constant in a neighborhood of a spacetime point, its coordinate Riemann
curvature tensor vanishes there. -/
lemma riemann_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.riemann x = 0 := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp [C.riemannComp_const x hg]

end CoordinateMetric

end GeneralRelativity
