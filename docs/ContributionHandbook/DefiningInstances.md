# Ambient spaces and instances: `variable_alias`

[Defining types](DefiningTypes.md) covers a new type built on an existing mathematical type. A
physical ambient space is different: it is a type characterised by the type classes
(instances) it carries. This page covers how to state those assumptions, and how to treat
theories built on an ambient space.

## Contents

1. [Physical ambient spaces: `variable_alias`](#variable-alias)
2. [Theories on an ambient space: do not bundle](#do-not-bundle)

<a id="variable-alias"></a>

## 1. Physical ambient spaces: `variable_alias`

The questions in the [quick guide to defining types](DefiningTypes.md#quick-guide) do not
apply to a physical ambient space, because such a space is not a new type built on an old one:
it is characterised by the type classes it carries. Examples are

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

## 2. Theories on an ambient space: do not bundle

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
