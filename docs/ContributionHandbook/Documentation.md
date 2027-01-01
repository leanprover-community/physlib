# Documentation

Clear documentation makes it easier for people to navigate Physlib, to extend the work that is already in it, and to reuse its results elsewhere in the project.

## Contents

1. [Write for a physicist, not a mathematician](#write-for-a-physicist)
2. [Use standard terminology](#use-standard-terminology)
3. [Keep it clear and concise](#keep-it-clear-and-concise)
4. [Make each docstring stand alone](#docstrings-stand-alone)
5. [Follow the module documentation structure](#module-documentation-structure)
6. [Notation in the documentation](#notation-in-documentation)
7. [Avoid complicated compound sentences](#compound-sentences)
8. [Say what a lemma or theorem means in one sentence](#lemma-one-sentence)
9. [Leave the proof out of the documentation](#leave-out-the-proof)
10. [Describe lemmas and theorems in words, not symbols](#lemma-words-not-symbols)
11. [Leave technical lemmas undocumented](#technical-lemmas)
12. [Start the overview with the physical context](#start-overview-with-context)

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

<a id="docstrings-stand-alone"></a>

## 4. Make each docstring stand alone

People often see a docstring without the rest of the file, for example by hovering over a name in their editor. A reader should be able to tell what every term in it refers to from the docstring alone. There are two common ways this goes wrong.

The first is pointing to another result, with phrases such as "as above", "the previous lemma" or "the same is true". For example, avoid:

```lean
/-- The same is true for the potential energy. -/
```

Instead, write

```lean
/-- The potential energy of the harmonic oscillator is never negative. -/
```

The second is using a term that only an earlier docstring makes specific. This is easier to miss, because the sentence looks complete. For example, avoid:

```lean
/-- The discriminant is positive exactly inside a band gap. -/
```

if only an earlier docstring says which discriminant is meant. Instead, write

```lean
/-- The discriminant of the characteristic polynomial of the transfer
matrix is positive exactly inside a band gap. -/
```

This does not mean defining standard terms. Here "transfer matrix" and "band gap" need no explanation, but "the discriminant" could be the discriminant of anything.

To check this, read each docstring you have written without looking at the rest of the file.

<a id="module-documentation-structure"></a>

## 5. Follow the module documentation structure

Module documentation should follow the structure checked by the `module_doc_lint` linter. A consistent structure lets people navigate a file easily, and lets them know what to expect and where to look when they open a file they haven't seen before. For an example, see [the classical harmonic oscillator](../../Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean).

<a id="notation-in-documentation"></a>

## 6. Notation in the documentation

Any notation used in the documentation must match that used in the Lean code for the result. For example, the following would not be acceptable:

```lean
/-- The angular frequency of the harmonic oscillator, `ω = √(κ/m)`,
where `κ` is the spring constant and `m` is the mass. -/
noncomputable def ω : ℝ := √(S.k / S.m)
```

whilst the following would:

```lean
/-- The angular frequency of the harmonic oscillator, `ω = √(k/m)`,
where `k` is the spring constant and `m` is the mass. -/
noncomputable def ω : ℝ := √(S.k / S.m)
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

Instead of the last of these, write

```quote
Conjugation of tensors is an involution.
```

<a id="lemma-one-sentence"></a>

## 8. Say what a lemma or theorem means in one sentence

The documentation for a lemma or theorem should be one simple sentence saying what the result means physically. Here "simple" means that the sentence makes one statement. It should not join on a second statement with "which", a colon or a semicolon. Use "and" to join two statements only when the lemma itself proves both. Otherwise, keep the main physical result and leave the rest to the Lean statement.

The sentence must not claim different physics from what the lemma proves. Include a condition only if a physicist would be misled without it, such as "at constant entropy". Leave technical conditions, such as a list being nonempty or a denominator being nonzero, to the Lean statement.

Add a second sentence only if the lemma includes a case where the Lean value is not the physical one, for example at zero temperature, where Physlib sets `β = 0`.

Good examples include:

```quote
The mechanical energy of the harmonic oscillator vanishes exactly when both displacement and velocity vanish.
```

```quote
Any two solutions of the damped harmonic oscillator's equation of motion with the same initial position and velocity are equal.
```

<a id="leave-out-the-proof"></a>

## 9. Leave the proof out of the documentation

The documentation for a lemma or theorem should say what the result is, not how it is proved. For example, avoid:

```quote
A free particle satisfying its equation of motion conserves kinetic energy.

The proof follows the standard argument from classical mechanics:
Newton's second law implies that the acceleration vanishes, which in
turn implies that the velocity is constant. Since the kinetic energy
depends only on the square of the velocity, it follows that the kinetic
energy is constant in time.
```

Instead, write

```quote
A free particle satisfying its equation of motion conserves kinetic energy.
```

<a id="lemma-words-not-symbols"></a>

## 10. Describe lemmas and theorems in words, not symbols

The Lean statement already gives the precise formula, so the documentation for a lemma or theorem does not need to repeat it. Name the physical quantities instead, for example "the mechanical energy" and not `E`. If you do include a symbol, say what it is as you use it, as in "the amplitude `A`". For example, avoid:

```quote
If `S.EquationOfMotion xₜ` then `∂ₜ (S.energy xₜ) = 0`.
```

Instead, write

```quote
The energy of the harmonic oscillator is conserved along any trajectory satisfying its equation of motion.
```

<a id="technical-lemmas"></a>

## 11. Leave technical lemmas undocumented

Not every lemma needs documentation. Some lemmas are only technical steps, with no physical meaning of their own. If all you can write is the Lean statement again, leave the documentation out. For example, avoid:

```quote
`(s, τ) ↦ h (s, τ +ᵥ t₀)` is smooth.
```

This does not apply to a `theorem` or a definition, which must always have documentation.

<a id="start-overview-with-context"></a>

## 12. Start the overview with the physical context

Somebody opening a file should be able to understand its context straight away. The first paragraph of the overview in the module documentation should therefore do one of the following.

1. If the file introduces a definition, start with the physics which motivates it, then say what it is. Where possible, use the physics to explain why its conditions are there.
2. If the file develops a definition from elsewhere, recall that definition and the physics behind it, then say what the file adds.
3. If the file is built around a result, state that result and why it matters physically.
4. If the file is purely mathematical, say where it is used in physics.

For example, in the first case, avoid:

```quote
In this module we define `QuantumChannel` and prove a number of lemmas about it.
```

Instead, write

```quote
A quantum system can evolve in time or be disturbed by noise from its environment. Such a change must keep the total probability equal to one. It must also never lead to a negative probability, even when the system is part of a larger one. A quantum channel is a map between observables which satisfies these two conditions, called preserving the identity and complete positivity.
```

To check this, read only the first paragraph of the overview. You should be able to say which of the four cases it follows, and point to the part that gives the physics.
