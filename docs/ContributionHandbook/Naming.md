# Naming of declarations

Good names make Physlib easy to navigate. If everyone follows the same conventions, it becomes easy to find results and to guess the name of something before you look it up.

## Contents

1. [Follow Mathlib's naming conventions](#follow-mathlib-conventions)
2. [Use names physicists recognize](#names-physicists-recognize)
3. [Spell names out in full](#spell-names-out)
4. [Use the namespace of the key structure](#use-namespaces)
5. [Only use definition names that exist](#only-existing-names)

<a id="follow-mathlib-conventions"></a>

## 1. Follow Mathlib's naming conventions

Physlib follows [Mathlib's naming conventions](https://leanprover-community.github.io/contribute/naming.html). In short, structures and types are written in UpperCamelCase, such as `HarmonicOscillator`; definitions are written in lowerCamelCase, such as `energy`; and lemmas and theorems are written in snake_case, such as `energy_nonneg`. The name of a lemma should describe what the lemma says, so `energy_nonneg` states that the energy is nonnegative.

<a id="names-physicists-recognize"></a>

## 2. Use names physicists recognize

Following Mathlib's conventions is not enough on its own. Names of definitions, structures and well-known results should be ones physicists would recognize, such as `CanonicalEnsemble`, `partitionFunction` or `noether_theorem`. Don't invent names for objects or results that already have a standard name. Names that come from people, such as "Gibbs state", are fine when they are the standard name.

Formalizing physics sometimes needs a definition with no standard name in the literature. In that case, choose a descriptive name from which a physicist can guess the meaning.

<a id="spell-names-out"></a>

## 3. Spell names out in full

Spell words out in names rather than abbreviating them, so write `partitionFunction` rather than something like `Z`. If you want a short symbol, introduce it as notation on top of the full name.

<a id="use-namespaces"></a>

## 4. Use the namespace of the key structure

Put declarations in the namespace of the key structure they are about, so that the name itself indicates the physics involved. For example, write `HarmonicOscillator.energy` rather than `harmonicOscillatorEnergy`. See also [Namespaces](Basic.md#namespaces) in the basics page.

<a id="only-existing-names"></a>

## 5. Only use definition names that exist

A lemma name should only refer to definitions that actually exist in Physlib. For example, if `HarmonicOscillator` has an `energy` but no `kineticEnergy`, then a lemma called `kineticEnergy_nonneg` is misleading. Readers will think `kineticEnergy` is a definition, go looking for it and for related results, and find nothing, because it was made up. Usually the fix is to rename the lemma using the definitions that do exist. Sometimes the right fix is instead to add the missing definition first.
