# Choosing between `abbrev`, `def` and `structure`

Lean gives three common ways to introduce something new. They differ in how much of the
underlying object Lean, and the reader, can see through. This page says which to reach for.

## Contents

1. [Quick guide](#quick-guide)
2. [`structure`: a new kind of object](#structure)
3. [`def`: the default](#def)
4. [`abbrev`: another name for the same thing](#abbrev)
5. [What Lean does with each](#what-lean-does)

<a id="quick-guide"></a>

## 1. Quick guide

- A physical system, or a quantity whose underlying representation should stay hidden:
  `structure`.
- A function, physical quantity or proposition about existing objects: `def`.
- A type that is the same as an existing type but needs different instances: `def`.
- A shorter name for something that should behave exactly like what it stands for: `abbrev`.

If in doubt, use `def`. It is easy to change a `def` into an `abbrev` later; going the other
way can break proofs that relied on Lean seeing through the `abbrev`.

<a id="structure"></a>

## 2. `structure`: a new kind of object

Use a structure for the basic objects of an area, as described in
[Use structures](Basic.md#use-structures) and
[Areas should be based around structures](Organization.md#area-organization), for example
`FLRW` and `CosmicFluid` in `Physlib/Cosmology/FLRW/Basic.lean`.

A structure is also the right choice when an object is represented by something familiar, but
should not inherit everything that familiar thing can do. `Time`, in
`Physlib/SpaceAndTime/Time/Basic.lean`, wraps a single real number `val`. Because it is a
structure, `Time` does not inherit the addition of real numbers: adding two instants only
makes sense once an origin of time has been chosen. `Basic.lean` instead gives `Time` the
structure that needs no origin, `AddTorsor ℝ Time`: two instants differ by a real number, and
a real number can be added to an instant. Addition of instants is defined separately, in
`Physlib/SpaceAndTime/Time/InnerProductSpace.lean`, which states that it picks an origin.
The configuration space of the harmonic oscillator,
`Physlib/ClassicalMechanics/HarmonicOscillator/Geometric/Basic.lean`, wraps its coordinate in
the same way.

The cost is that every instance and basic lemma must be given explicitly. That is usually the point: each one is a decision about the physics.

<a id="def"></a>

## 3. `def`: the default

Most definitions are functions or propositions about objects that already exist, and these
should be `def`s. Examples include `Trajectory.coord` and `Trajectory.velocity` in
`Physlib/ClassicalMechanics/HarmonicOscillator/Geometric/Trajectory.lean`, and the
proposition `CosmicFluid.EquationOfState` in `Physlib/Cosmology/FLRW/MatterContent.lean`.

Lean does not unfold a `def` automatically, so `simp` will not see inside it. Give it lemmas
instead, as described in
[Build API instead of unfolding definitions](Proofs.md#build-api-instead-of-unfolding).

A `def` can also define a type as an existing type under a new name. Lean then does not find
the instances of the old type for the new one, so you can give it different ones.
`ConjModule M`, in `Physlib/Mathematics/Modules/ConjModule.lean`, is defined to be `M`, but
with scalars acting through complex conjugation. As a `def` it gets this twisted `Module`
instance without clashing with the one on `M`.

<a id="abbrev"></a>

## 4. `abbrev`: another name for the same thing

Use `abbrev` when the new name is only for readability, and everything true of the old object
should apply to the new one without further work. In
`Physlib/ClassicalMechanics/HarmonicOscillator/Geometric/Trajectory.lean`,

```lean
abbrev Trajectory := Time → ConfigurationSpace
```

names the curves in configuration space. A trajectory is a function of time, and Lean treats
it as one, so the calculus and manifold API for functions applies to it directly. The metric
tensors in `Physlib/Relativity/Tensors/ComplexTensor/Metrics/Basic.lean`, such as `coMetric`,
are `abbrev`s for the same reason.

Do not use `abbrev` for a type that you intend to give its own instances or API; that is what
a `def` or a `structure` is for.

<a id="what-lean-does"></a>

## 5. What Lean does with each

For `abbrev A := ℝ`, `def D := ℝ` and `structure S where val : ℝ`:

| | `abbrev A` | `def D` | `structure S` |
|---|---|---|---|
| Instances of `ℝ` found, e.g. `Add` | yes | no | no |
| Equal to `ℝ` by `rfl` | yes | yes | no, it is a new type |
| `simp` sees through it | yes | no | not applicable |
