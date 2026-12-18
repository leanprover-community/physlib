# Constants and units

Constants and units are used throughout physics. On this page, we go through how to use them and when to use them. This is really about semantics. Using them keeps the physics meaning in the code so that a reader can see what a quantity really is. Units can also help check and catch mistakes with proofs of dimensional correctness.

## Contents

1. [Use Physlib's constants](#use-physlib-constants)
2. [Natural units](#natural-units)
3. [Give types the `CarriesDimension` instance](#types-with-dimensions)
4. [Prove results are dimensionally correct](#dimensional-correctness)

<a id="use-physlib-constants"></a>

## 1. Use Physlib's constants

Whenever you use a physical constant, such as Planck's constant, use the version already defined in Physlib rather than writing it as a real number. A plain real number loses the physics semantics, and it becomes difficult to know that it actually is that constant. For example, do this

```lean
noncomputable def spectralRadiance (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant)
    (ν : Frequency) : ℝ :=
```

instead of this

```lean
noncomputable def spectralRadiance (B : BlackBody) (c kB : ℝ) (ν : Frequency) : ℝ :=
```

<a id="natural-units"></a>

## 2. Natural units

Textbooks often work in natural units, setting constants such as the speed of light or ℏ to one. In Physlib, always keep the constants in instead. This gives you more generality and flexibility, and it lets people see where the constants actually come in. You can always set them to one later.

<a id="types-with-dimensions"></a>

## 3. Give types the `CarriesDimension` instance

You should give a type that has a specific constant dimension the appropriate `CarriesDimension` instance. This allows us to write theorems and make proofs about dimensional correctness.

<a id="dimensional-correctness"></a>

## 4. Prove results are dimensionally correct

Lemmas and results should be proven to be dimensionally correct, using `IsDimensionallyCorrect`.
