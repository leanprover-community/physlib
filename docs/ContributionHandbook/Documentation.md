# Documentation

Clear documentation makes it easier for people to navigate Physlib, to extend the work that is already in it, and to reuse its results elsewhere in the project.

## Contents

1. [Write for a physicist, not a mathematician](#write-for-a-physicist)
2. [Use standard terminology](#use-standard-terminology)
3. [Keep it clear and concise](#keep-it-clear-and-concise)
4. [Let the documentation tell a story](#tell-a-story)
5. [Follow the module documentation structure](#module-documentation-structure)
6. [Notation in the documentation](#notation-in-documentation)
7. [Avoid complicated compound sentences](#compound-sentences)
8. [Documentation for lemmas as one simple sentence](#lemma-one-sentence)

<a id="write-for-a-physicist"></a>

## 1. Write for a physicist, not a mathematician

A common mistake is to write documentation for a mathematician. When it is written that way, a physicist may not understand why something has been done, which makes it hard to follow how the file progresses, and the underlying physics becomes less clear. Step back and ask whether an undergraduate physicist could read the file and understand what is in it. For example, avoid:

```lean
/-- The function `x ↦ A cos(ωt + φ)` satisfies the second-order
linear ODE with constant coefficients. -/
```

Instead, write

```lean
/-- The trajectory of the harmonic oscillator, oscillating about
equilibrium with amplitude `A` and phase `φ`, solves its
equation of motion. -/
```

<a id="use-standard-terminology"></a>

## 2. Use standard terminology

Documentation should be understandable by an undergraduate with the required background knowledge, without unnecessary expert words or jargon. Jargon is fine when it is standard, or when its meaning is made explicit. Don't invent terms: invented words, which AI tools in particular tend to produce, confuse things rather than help. Using standard terminology lets people read the documentation without having to worry about what each term means.

<a id="keep-it-clear-and-concise"></a>

## 3. Keep it clear and concise

Unclear or wordy documentation tries to over-explain something when a short, good explanation would do. This costs the reader time and effort, when a short explanation could have told them straight away. For example, avoid:

```lean
/-- This definition gives the energy, which is the total energy of
the harmonic oscillator, meaning the sum of its kinetic energy and
its potential energy, which are the two kinds of energy the
oscillator has. -/
```

Instead, write

```lean
/-- The total energy of the harmonic oscillator, the sum of its
kinetic and potential energies. -/
```

<a id="tell-a-story"></a>

## 4. Let the documentation tell a story

Each docstring should work on its own, independently of the others. But read straight through, the documentation in a file should tell a clear story, and it should be a physics story, not a maths story. A good check is to read all of the documentation in the file, even the parts you haven't edited.

<a id="module-documentation-structure"></a>

## 5. Follow the module documentation structure

Module documentation should follow the structure checked by the `module_doc_lint` linter. A consistent structure lets people navigate a file easily, and lets them know what to expect and where to look when they open a file they haven't seen before. For an example, see [the classical harmonic oscillator](../../Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean).

<a id="notation-in-documentation"></a>

## 6. Notation in the documentation

Any notation used in the documentation must match that used in the Lean code for the result. For example, the following would not be acceptable:

```lean
/-- The canonical commutation relations [A(x), A(y)] = iω(x, y) 1. -/
lemma commutation_relation (x y : V) : S x * S y - S y * S x = (I * ω x y) • 1 :=
  S.commutation_relation' x y
```

whilst the following would:

```lean
/-- The canonical commutation relations [A(x), A(y)] = iω(x, y) 1. -/
lemma commutation_relation (x y : V) : A x * A y - A y * A x = (I * ω x y) • 1 :=
  A.commutation_relation' x y
```

<a id="compound-sentences"></a>

## 7. Avoid complicated compound sentences

It is best to avoid complicated compound sentences with many distinct parts. Readability is improved using simple sentence structures. For example, avoid something along the following lines:

```quote
Here x and y run over a real vector space V, the classical phase space (or, in field theory, the space of test functions), and Π is an antisymmetric bilinear form on it, the symplectic form.
```

Colons often join several distinct parts into one sentence in the same way. Avoid this. For example, also avoid sentences like these:

```quote
The parallel-axis theorem: the inertia tensor about a point `p` is the inertia tensor about the centre of mass `c` plus the inertia tensor about `p` of a point particle carrying the total mass of the body and sitting at `c`, that is `M (|c − p|² 1 − (c − p) ⊗ (c − p))`.
```

```quote
The frequency of a transition from `n₂` up to `n₁`, with `n₂ < n₁`, is negative when `2 ≤ d` and `k ≠ 0`: the transition absorbs a photon.
```

```quote
Conjugation is an involution: conjugating twice returns the original tensor, up to the `bar_involution` recolouring (the identity permutation `permT`).
```

<a id="lemma-one-sentence"></a>

## 8. Documentation for lemmas as one simple sentence

In an ideal case, the documentation for a lemma should be one simple physics-oriented sentence where each variable or term introduced has its clear physical meaning elucidated. Not every lemma needs documentation.

Good examples of this include:

```quote
The mechanical energy vanishes exactly when both displacement and velocity vanish.
```

```quote
Any two smooth solutions of the damped equation of motion with the same initial position and velocity are equal.
```

Bad examples of this include:

```quote
A free particle satisfying the equation of motion conserves kinetic energy.

The proof follows the standard argument from classical mechanics:
Newton's second law implies that the acceleration vanishes, which in
turn implies that the velocity is constant. Since the kinetic energy
depends only on the square of the velocity, it follows that the kinetic
energy is constant in time.
```

```quote
`(s, τ) ↦ h (s, τ +ᵥ t₀)` is smooth.
```

```quote
Adiabatic relation in logarithmic form: If S(Ua,Va,N) = S(Ub,Vb,N) with N fixed,
then c * log (Ua/Ub) + log (Va/Vb) = 0.
```
