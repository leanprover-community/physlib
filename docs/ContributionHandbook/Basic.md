# Contribution handbook - the basics

In this file we summarize the basics of contributing to Physlib.
The rest of the directory goes into more specifics on different areas.

This handbook can either be read as a human, or you can see how much
your PR aligns with it using the AI skill `/handbook-alignment`.

## Contents

1. [Don't rush](#dont-rush)
2. [Build reusable foundations](#build-reusable-foundations)
3. [Let API design and formalization inform each other](#let-api-design-and-formalization-inform-each-other)
4. [Contribute in small coherent steps](#contribute-in-small-coherent-steps)
5. [Placement of lemmas](#placement-of-lemmas)
6. [Little math results](#little-math-results)
7. [Namespaces](#namespaces)
8. [Variable names in docstrings](#variable-names-in-docstrings)
9. [Generalizing review comments](#generalizing-review-comments)

<a id="dont-rush"></a>

## 1. Don't rush

The best contributions to the project are often those which are the most carefully thought through and executed. There is no prize for having the most PRs or getting things into the project as fast as possible. To echo the cliché: quality matters more than quantity.

<a id="build-reusable-foundations"></a>

## 2. Build reusable foundations

At this stage of Physlib, the most useful contribution is to improve the definitions and basic lemmas that other work depends on. Good foundations make later formalizations easier to write, understand, and review. If you keep fighting awkward hypotheses, repeated arguments or mismatched definitions, the API is probably the place to fix it. Working through these difficulties is valuable in its own right, even if it doesn't immediately lead to a major physics result.

<a id="let-api-design-and-formalization-inform-each-other"></a>

## 3. Let API design and formalization inform each other

When you're starting work in a new area, it's a good idea to sketch out a rough API map and start a conversation on Zulip. It gives others a chance to share advice or get involved, and you might discover that Physlib already covers some of what you have in mind, just in a different form. If so, plan to prove that your version and the existing one agree, so the two fit together. Don't worry about settling the whole design before you start writing Lean; small examples often uncover things that weren't obvious on paper, and working through them can lead you to a better approach. Let what you learn shape the design, and keep the API map up to date along the way.

<a id="contribute-in-small-coherent-steps"></a>

## 4. Contribute in small coherent steps

A large project is often easier to develop through a series of small contributions. You might begin with a few reusable definitions and supporting lemmas, get feedback on them, and then move on to their applications. Try to give each PR a clear purpose so that a reviewer can understand it without having to untangle the whole project. A little explanation of where it fits, and what other work it depends on, can go a long way.

<a id="placement-of-lemmas"></a>

## 5. Placement of lemmas

One of the most common review comments on Physlib is about the placement of lemmas. As a general rule, every lemma about an object should go directly next to its definition. Lemmas are often placed just above where they are needed instead, which hides them from anyone else using the object, so the same facts get proved again.

<a id="little-math-results"></a>

## 6. Little math results

Please don't put short, single-use math lemmas in physics files. However tidy it seems, a stray math result interrupts the progression of physics for the reader. If you need to write one, check whether the fact is already in Mathlib, perhaps as a special case of something more general. If it isn't, but it is genuinely general, state it in a usable form in the relevant mathematics file. If it only makes sense in context, state it in terms of the physical quantities involved, and if it is used just once, inline the proof.

<a id="namespaces"></a>

## 7. Namespaces

As a general rule each file should contain one namespace. If you are opening and closing namespaces throughout a file, then it is likely that your declarations are in the wrong place. There are exceptions to this rule, but these are rare, and likely do not hold in your case.

<a id="variable-names-in-docstrings"></a>

## 8. Variable names in docstrings

Be careful not to include variable names in docstrings without explanation. For example, avoid:

```lean
/-- The total energy of `H` -/
def energy (H : HarmonicOscillator) (x v : ℝ) : ℝ:=
  H.m * v ^ 2 / 2 + H.k * x ^ 2 / 2
```
Instead, write
```lean
/-- The total energy of the harmonic oscillator. -/
def energy (H : HarmonicOscillator) (x v : ℝ) : ℝ :=
  H.m * v ^ 2 / 2 + H.k * x ^ 2 / 2
```

<a id="generalizing-review-comments"></a>

## 9. Generalizing review comments

When a reviewer asks for a change, look for other places where the same comment applies. They may have spotted only one example, or expected you to fix the rest yourself. One comment should be enough for every instance of the same issue. Before asking for another review, check every change yourself, including any made with AI.
