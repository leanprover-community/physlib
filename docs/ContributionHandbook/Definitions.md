# Choosing between `def`, `structure`, `abbrev` and `variable_alias`

Lean gives several ways to introduce a new type. In Physlib the choice should make the physics
meaning of the type manifest. This page gives the rules for choosing between them.

Not everything in Physlib follows these rules yet. Bringing older code in line with them is an
ongoing refactor.

## Contents

1. [Quick guide](#quick-guide)
2. [`def`: a physics name for a mathematical type](#def)
3. [`structure`: when the underlying type does not always carry the meaning](#structure)
4. [Physical ambient spaces: `variable_alias`](#variable-alias)
5. [Theories on an ambient space: do not bundle](#do-not-bundle)
6. [`abbrev`](#abbrev)
7. [What Lean does with each](#what-lean-does)

<a id="quick-guide"></a>

## 1. Quick guide

Ask whether every term of the underlying mathematical type, in every context, carries the
meaning given by the new name.

- Yes, as for a trajectory `Time → X`: use `def`.
- No, as for a temperature represented by a real number: use `structure`.
- The type is a physical ambient space, such as a Hilbert space, configuration space or phase
  space: use a `variable_alias`, with `variable?`.
- A theory on an ambient space, such as a configuration space with a Lagrangian: keep the
  ambient space and the extra data separate, and bundle them into a `structure` only to study
  the space of all such theories.

<a id="def"></a>

## 2. `def`: a physics name for a mathematical type

Use `def` when every term of the defining type, in every context, is expected to carry the
meaning described by the name. In other words, use `def` to give a physics name to a type that
is already defined mathematically. A trajectory in a configuration space `X` is an example:

```lean
def Trajectory : Type := Time → X
```

Every function from `Time` to `X` is a trajectory, so nothing is lost by making `Trajectory` a
synonym for `Time → X`. A channel in quantum information is another example.

Lean does not unfold a `def` automatically, so `simp` will not see inside it. Give it lemmas
instead, as described in
[Build API instead of unfolding definitions](Proofs.md#build-api-instead-of-unfolding).

Because Lean does not find the instances of the old type for a `def`, a `def` can also be given
instances of its own. `ConjModule M`, in `Physlib/Mathematics/Modules/ConjModule.lean`, is
defined to be `M`, but with scalars acting through complex conjugation. As a `def` it gets this
twisted `Module` instance without clashing with the one on `M`.

<a id="structure"></a>

## 3. `structure`: when the underlying type does not always carry the meaning

Use `structure` (or `inductive`) when not every term of the underlying type carries the meaning
of the new name. Temperature is an example. Writing

```lean
def Temperature : Type := ℝ
```

would be wrong, because not every real number is a temperature. Instead, as in
`Physlib/Thermodynamics/Temperature/Basic.lean`, wrap the number:

```lean
structure Temperature where
  val : ℝ
```

A structure does not inherit the instances of the type it wraps. `Time`, in
`Physlib/SpaceAndTime/Time/Basic.lean`, wraps a single real number, and so does not inherit the
addition of real numbers: adding two instants only makes sense once an origin of time has been
chosen. It is given only the structure that needs no origin, `AddTorsor ℝ Time`. The cost is
that every instance and basic lemma must be given explicitly, and that is usually the point:
each one is a decision about the physics.

<a id="variable-alias"></a>

## 4. Physical ambient spaces: `variable_alias`

Neither rule fits a physical ambient space, such as

- a Hilbert space,
- a configuration space,
- a phase space,
- a thermodynamic manifold,
- a probability space.

Such a space is a type together with a collection of instances, and Lean's convention is that
the type is given on its own, with its properties as separate instances. Name the collection
with a `variable_alias`, a `structure` with no fields marked `@[variable_alias]`.
`QuantumHilbertSpace`, in `Physlib/QuantumMechanics/HilbertSpaces/Basic.lean`, is one:

```lean
@[variable_alias]
structure QuantumHilbertSpace (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
    [CompleteSpace HS]
```

In general results, assume it with `variable?` instead of `variable`:

```lean
variable? [QuantumHilbertSpace M]
```

Lean inserts the instances and offers a `Try this` suggestion that appends them after `=>`.
Accept it, so the file records the expanded form, which Lean checks if the alias changes:

```lean
variable? [QuantumHilbertSpace M] =>
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
```

A reader sees the physical assumption, "`M` is the Hilbert space of a quantum system", and Lean
sees ordinary instances.

When defining the ambient space of a specific system, repeat the name of the alias in the
system's namespace, for example `HarmonicOscillator.QuantumHilbertSpace`.

The discussions that led to this design are in the Zulip threads
[Quantum Hilbert space type](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/topic/Quantum.20Hilbert.20space.20type)
and
[def, structure, etc... in physics](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/topic/def.2C.20structure.2C.20etc.2E.2E.2E.20in.20physics).

<a id="do-not-bundle"></a>

## 5. Theories on an ambient space: do not bundle

Many theories consist of an ambient space with extra data, such as a configuration space with a
Lagrangian. To study an individual theory, keep the ambient space and the data separate:

```lean
variable? [ConfigurationSpace X]

def Lagrangian : Type := X → X → ℝ

def HarmonicOscillator.lagrangian : Lagrangian HarmonicOscillator.ConfigurationSpace := ...
```

and study the dynamics through `HarmonicOscillator.lagrangian`. Do not bundle the space and the
data together:

```lean
structure LagrangianTheory where
  X : Type
  [inst : ConfigurationSpace X]
  lagrangian : X → X → ℝ

def HarmonicOscillator : LagrangianTheory := ...
```

Bundling the ambient space into a structure makes it much harder to add, compare or compose
objects on the same space, which physics does all the time, for example in perturbation theory.
Bundling also does not give the advantages it is sometimes assumed to. It is not a deep
embedding of an axiomatic system, so it has the same limitations as the unbundled approach; for
example, it does not separate a theory's axioms from the mathematics it imports.

Use a bundled structure only when the question is about the whole space of such theories, not
about an individual theory.

<a id="abbrev"></a>

## 6. `abbrev`

An `abbrev` is a `def` that Lean unfolds automatically, so the new name behaves exactly like
what it stands for: instances and lemmas of the underlying type apply to it directly. Use it
only for a shorter name for readability, where the name carries no physics meaning of its own
that the rules above would protect, such as the metric tensors in
`Physlib/Relativity/Tensors/ComplexTensor/Metrics/Basic.lean`. If in doubt, use `def`.

<a id="what-lean-does"></a>

## 7. What Lean does with each

For `abbrev A := ℝ`, `def D := ℝ` and `structure S where val : ℝ`:

| | `abbrev A` | `def D` | `structure S` |
|---|---|---|---|
| Instances of `ℝ` found, e.g. `Add` | yes | no | no |
| Equal to `ℝ` by `rfl` | yes | yes | no, it is a new type |
| `simp` sees through it | yes | no | not applicable |
