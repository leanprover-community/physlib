# Types and instances: `def`, `abbrev`, `structure` and `variable_alias`

Lean gives several ways to introduce a new type. In Physlib the choice should make the physics
meaning of the type manifest. This page gives the rules for choosing between them.

Not everything in Physlib follows these rules yet. Bringing older code in line with them is an
ongoing refactor.

## Contents

1. [Quick guide](#quick-guide)
2. [`def`: a physics name for a mathematical type](#def)
3. [`abbrev`: only when every instance carries the meaning](#abbrev)
4. [`structure`: when the underlying type does not always carry the meaning](#structure)
5. [Choice: when the fields have no physical meaning](#choice)
6. [An additional class for a choice](#class-for-choice)
7. [Physical ambient spaces: `variable_alias`](#variable-alias)
8. [Theories on an ambient space: do not bundle](#do-not-bundle)
9. [What Lean does with each](#what-lean-does)

<a id="quick-guide"></a>

## 1. Quick guide

For a new type built on an existing mathematical type, ask three questions.

1. Does every term of the underlying type, in every context, carry the physics meaning of the
   new name?
2. If so, does every instance on the underlying type, now or ever, also have a physical
   meaning?
3. If the answer to question 1 is no, would each field of a `structure` make sense physically as a
   map out of the new type?

| Example | Underlying type | Question 1 | Question 2 | Question 3 | Use |
|---|---|---|---|---|---|
| A trajectory in `X` | `Time → X` | yes | no (`Mul`, for some `X`) | — | `def` |
| The harmonic oscillator's trajectories | `Trajectory ConfigurationSpace` | yes | yes | — | `abbrev` |
| A harmonic oscillator | `ℝ × ℝ` | no | — | yes (mass and spring constant) | `structure` |
| Time | `ℝ` | no | — | no | [choice](#choice) |

Physical ambient spaces, such as a Hilbert space, a configuration space or a phase space, are a
different case. They are not a new type built on an old one: they are characterised by the type
classes (instances) they carry. They are covered in [section 7](#variable-alias). How to treat a
theory built on such a space is in [section 8](#do-not-bundle).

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

The price is that the API of the underlying type has to be restated for the new name. This is
rarely more than a single file, and it is often useful: the instances the type gets are the ones
that make sense physically, and each can be given its physical context. Because Lean can still
see that a `def` is equal to its underlying type, proofs may unfold it and work on the
underlying type, which can break automation later. So only use a `def` when no other physical
quantity is expected to have the same underlying type.

<a id="abbrev"></a>

## 3. `abbrev`: only when every instance carries the meaning

An `abbrev` is unfolded by Lean automatically, so it has every instance of the type it stands
for. Use `abbrev` only if the conditions for `def` hold and, in addition, every instance that is
defined, or will ever be defined, on the underlying type has a concrete physical meaning.

The words "will ever be" matter, because an `abbrev` picks up instances that are added to its
underlying type later:

```lean
def A : Type := Nat
abbrev B : Type := A

instance : Add A where
  add a _ := a

#synth Add A  -- instAddA
#synth Add B  -- instAddA
```

For example, once `Trajectory` is a `def`, a specific system's trajectories can be an `abbrev`:

```lean
def Trajectory (X : Type) : Type := Time → X

abbrev HarmonicOscillator.Trajectory : Type :=
  Trajectory HarmonicOscillator.ConfigurationSpace
```

Making `Trajectory` itself an `abbrev` of `Time → X` would not be appropriate: for some `X`,
`Time → X` has instances such as `Mul`, which mean nothing for a trajectory.

<a id="structure"></a>

## 4. `structure`: when the underlying type does not always carry the meaning

Use `structure` (or `inductive`) when not every term of the underlying type carries the meaning
of the new name, and each field makes sense physically as a map. The harmonic oscillator is an
example. Writing

```lean
def HarmonicOscillator : Type := ℝ × ℝ
```

would be wrong, because not every pair of real numbers is a harmonic oscillator. Instead, as in
`Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean`, use a structure:

```lean
structure HarmonicOscillator where
  m : ℝ
  k : ℝ
  m_pos : 0 < m
  k_pos : 0 < k
```

Each field gives a map which is part of the API. Here `HarmonicOscillator.m` takes a harmonic
oscillator to its mass, and `HarmonicOscillator.k` takes it to its spring constant. If a field does
not make sense in this way, use [choice](#choice) instead.

Definitions should then take the structure as an input, for example
`energy (H : HarmonicOscillator)`, and not its fields separately, as in `energy (m k : ℝ)`.

A `def` would also allow defeq abuse. If `HarmonicOscillator` were a `def` equal to `ℝ × ℝ`, Lean
would accept any pair of real numbers wherever a harmonic oscillator is expected. If `Pendulum`,
with a mass and a length, were also a `def` equal to `ℝ × ℝ`, Lean would even prove
`HarmonicOscillator = Pendulum` by `rfl`. A `structure` rules these out.

A structure does not inherit the instances of the type it is built from. For example, pairs of real
numbers can be added, but adding two harmonic oscillators has no physical meaning. The cost is that
every instance and basic lemma must be given explicitly, and that is usually the point: each one is
a decision about the physics.

<a id="choice"></a>

## 5. Choice: when the fields have no physical meaning

If you would define a `structure`, but its fields would not make sense physically as maps, define
the type by choice instead. `Time` is an example. Writing

```lean
structure Time where
  val : ℝ
```

would give a map `Time.val : Time → ℝ`, but physics does not assign a real number to a time until
an origin and a unit have been chosen. Results could then use `Time.val`, and so depend on a choice
which their statements do not show.

Instead, define a `structure` in `Prop` which models the system, by saying what a type must satisfy
to describe it. Then prove that such a type exists, and use choice to pick one. The planned design
for `Time` is along the following lines:

```lean
structure IsTimeModel (T : Type) : Prop where
  torsor : Nonempty (AddTorsor ℝ T)

lemma exists_isTimeModel : ∃ T : Type, IsTimeModel T := ⟨ℝ, ⟨⟨inferInstance⟩⟩⟩

def Time : Type := Classical.choose exists_isTimeModel

noncomputable instance : AddTorsor ℝ Time :=
  Classical.choice (Classical.choose_spec exists_isTimeModel).torsor
```

The real numbers are only used to prove that such a type exists, and Lean does not remember that
they were used. All that is known about `Time` is what `IsTimeModel` says, so the model has to
contain all of the physics. Also prove that any two types satisfying the model are equivalent, so
that a reader can see that nothing depends on which one was picked.


<a id="class-for-choice"></a>

## 6. An additional class for a choice

Give a class for a choice of an element of a type when physics does not fix that choice, but
further instances on the type depend on it. The origin of `Time` is an example. Physics does not
single out a time to call zero, but adding two times only makes sense once an origin has been
chosen. The planned design for `Time` is

```lean
structure Time.Origin where
  val : Time

class Time.UsesOrigin (o : outParam Time.Origin) : Prop
```

Instances on `Time` which depend on the origin are then defined by assuming the class. For example,
the zero of `Time` is the chosen origin:

```lean
instance {o : Time.Origin} [Time.UsesOrigin o] : Zero Time where
  zero := o.val
```

Results which use these instances must also assume `[Time.UsesOrigin o]`, so their statements show
that they depend on a choice of origin.

In this example the origin is given a type of its own, `Time.Origin`, so that functions can take
more than one origin as an input. For example, the following takes a trajectory which starts at the
origin `o₁`, and gives the same motion starting at `o₂` instead:

```lean
def Time.Origin.restart (o₁ o₂ : Time.Origin) (x : Time → X) : Time → X :=
  fun t => x ((t -ᵥ o₂.val) +ᵥ o₁.val)
```

<a id="variable-alias"></a>

## 7. Physical ambient spaces: `variable_alias`

The questions in the [quick guide](#quick-guide) do not apply to a physical ambient space. Such a
space is still a type, but not a new type built on an old one: it is characterised by the type
classes it carries. Examples are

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

## 8. Theories on an ambient space: do not bundle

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

<a id="what-lean-does"></a>

## 9. What Lean does with each

Lean unfolds an `abbrev` automatically, so a type defined with it behaves exactly like the type
it stands for, with all of its instances; see [`abbrev`](#abbrev) for when that is allowed.

For `abbrev A := ℝ`, `def D := ℝ` and `structure S where val : ℝ`:

| | `abbrev A` | `def D` | `structure S` |
|---|---|---|---|
| Instances of `ℝ` found, e.g. `Add` | yes | no | no |
| Equal to `ℝ` by `rfl` | yes | yes | no, it is a new type |
| `simp` sees through it | yes | no | not applicable |
