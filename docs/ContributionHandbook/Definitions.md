# Choosing between `abbrev`, `def` and `structure`

Lean gives three common ways to introduce something new. They differ in how much of the
underlying object Lean, and the reader, can see through. This page says which to reach for.

## Contents

1. [Quick guide](#quick-guide)
2. [`structure`: a new kind of object](#structure)
3. [`def`: the default](#def)
4. [`abbrev`: another name for the same thing](#abbrev)
5. [What Lean does with each](#what-lean-does)
6. [A collection of assumptions: `variable_alias` and `variable?`](#variable-alias)

<a id="quick-guide"></a>

## 1. Quick guide

- A physical system, or a quantity whose underlying representation should stay hidden:
  `structure`.
- A function, physical quantity or proposition about existing objects: `def`.
- A type that is the same as an existing type but needs different instances: `def`.
- A shorter name for something that should behave exactly like what it stands for: `abbrev`.
- The same collection of instances assumed over and over, such as those making a type a Hilbert
  space: a `variable_alias`, used with `variable?`.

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

The same reasoning applies to the state space of a particular quantum system. In
`Physlib/QuantumMechanics/HilbertSpaces/Qubit/Basic.lean`,

```lean
abbrev Qubit : Type := 𝓗[Fin 2]
```

names the Hilbert space of a qubit. Because it is an `abbrev`, the norm, inner product and
completeness of `𝓗[Fin 2]` are found on `Qubit` directly, and so are the lemmas about `𝓗[Fin 2]`.
Two systems that share a Hilbert space, such as a free particle and a hydrogen atom on the same
`L²` space, cannot then carry different canonical Hamiltonians as instances on that type. If
they need to, use a `def` type synonym for each, as in [the `def` section](#def).

Keep such names few and shallow. Each extra name is one more step for a reader tracing what the
underlying type actually is.

<a id="what-lean-does"></a>

## 5. What Lean does with each

For `abbrev A := ℝ`, `def D := ℝ` and `structure S where val : ℝ`:

| | `abbrev A` | `def D` | `structure S` |
|---|---|---|---|
| Instances of `ℝ` found, e.g. `Add` | yes | no | no |
| Equal to `ℝ` by `rfl` | yes | yes | no, it is a new type |
| `simp` sees through it | yes | no | not applicable |

<a id="variable-alias"></a>

## 6. A collection of assumptions: `variable_alias` and `variable?`

Some collections of instances are assumed together again and again. A complex Hilbert space,
for example, is a type `HS` with `[NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
[CompleteSpace HS]`. Bundling the type and its instances into one `structure` goes against the
usual Lean convention that a type is given on its own and its properties are separate instances,
and makes it harder for Lean to find those instances.

Instead, name the collection with a `variable_alias`: a `structure` with no fields, marked
`@[variable_alias]`. `QuantumHilbertSpace` in
`Physlib/QuantumMechanics/HilbertSpaces/Basic.lean` is one:

```lean
@[variable_alias]
structure QuantumHilbertSpace (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
    [CompleteSpace HS]
```

It is used with `variable?` instead of `variable`. Writing

```lean
variable? (H : Type*) [QuantumHilbertSpace H]
```

makes Lean insert the three instances and offer a `Try this` suggestion that appends them after
`=>`. Accept it, so the file records the expanded form, which Lean checks if the alias changes:

```lean
variable? (H : Type*) [QuantumHilbertSpace H] =>
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
```

Files in `Physlib/QuantumMechanics/HilbertSpaces/`, such as `Effect.lean`, use it. A reader
sees the physical assumption, "`H` is the Hilbert space of a quantum system", and Lean sees
ordinary instances. The type itself stays an explicit argument, so a definition about a general system
takes it as `(H : Type*)` and a concrete system, such as `Qubit`, supplies its own type.

The discussion that led to this design is in the Zulip thread
[Quantum Hilbert space type](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/topic/Quantum.20Hilbert.20space.20type).
