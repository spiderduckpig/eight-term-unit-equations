# Exponentially many independent positive solutions of the eight-term unit equation

How many ways can eight distinct elements of one multiplicative group of
positive real numbers add up to one?

For **every sufficiently large integer $r$**, there is such a group
$\Gamma \cong \mathbb Z^r$ with more than $1.31^r$ different eight-element
subsets of sum one. For **arbitrarily large ranks**, the base increases to
$1.655$. This repository gives Lean proofs of both bounds.

| Ranks $r$ | Ordered solutions | Distinct eight-element sets |
| --- | ---: | ---: |
| [Every sufficiently large rank](PositiveUnits/UniformMain.lean) | $>1.31001^r$ | $>1.31^r$ |
| [Arbitrarily large ranks](PositiveUnits/UniformSequence.lean) | $>1.6553^r$ | $>1.655^r$ |

## What the counts mean

For each row and each rank covered by it, the construction gives a single
number field $F$ of degree at most $2r$, a real embedding, and a single
group $\Gamma$ in the positive part of its image. Both counts come from
the same family of solutions of

$$
x_1+x_2+\cdots+x_8=1,\qquad x_i\in\Gamma.
$$

Every tuple has two independence properties.

* If $\sum_i a_i x_i=0$ with $a_i\in\mathbb Q$, then every $a_i=0$.
* If $\prod_i x_i^{b_i}=1$ with $b_i\in\mathbb Z$, then every $b_i=0$.

The first property implies that the eight entries are distinct. Counting
their underlying sets identifies all permutations. Positivity rules out
vanishing nonempty subsums. The group may vary with the rank, and its
elements need not be units in the ring of integers. The proof gives no
practical threshold for the rank.

## Context

[Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2)
bound the number of nondegenerate solutions exponentially in the rank
for fixed dimension. [Bloom, Sawin, Schildkraut and Zhelezov, Theorems
1.5 and 6.2](https://arxiv.org/pdf/2605.28781#page=13) obtain exponential
lower bounds in one real multiplicative group for sufficiently many
summands. Here the number of summands is eight. We give explicit bases
and require both independence properties after normalization.

[Goel, Question 8.1](https://hexagonmath.org/pdf/2612.01634v1#page=27)
asks about subexponential bounds uniform in the field degree for small
fixed numbers of variables. In the convention of that question the
subgroup of the eight-dimensional torus is $\Gamma^8$ and its rank is
$R=8r$. The first row alone gives more than
$\exp((\log 1.31)R/8)$ nondegenerate solutions. This rules out a
degree-independent bound $C(8,\varepsilon)\exp(\varepsilon R)$ whenever
$0<\varepsilon<(\log 1.31)/8$. The examples allow the field degree
to grow. The theorem makes no assertion for smaller dimensions.

## Reading and checking the proof

The [proof guide](PROOF.md) explains the moment estimate, the removal of
dependent tuples and the passage from a sequence to all large ranks.
The [statement file](EightChallenge.lean) imports only Mathlib and spells
out the quantifiers, rational bases and counting conventions. Its two
placeholders specify the claims for comparison. [EightSolution.lean](EightSolution.lean)
proves the same statements. [comparator.json](comparator.json) lists
both declarations and the three permitted standard axioms.

Use Elan with the [pinned Lean toolchain](lean-toolchain) and the
[committed dependency manifest](lake-manifest.json). From the project
root run

~~~sh
lake exe cache get
lake build EightChallenge EightSolution
lake env leanchecker -v EightSolution
~~~

The last command replays the named module. A fresh replay of its imports
as well uses `lake env leanchecker --fresh -v EightSolution`.
The full build includes a substantial number-field development.

The [arithmetic dependency](https://github.com/spiderduckpig/planar-unit-distances/tree/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85)
supplies the tower and analytic inputs. The proof uses the
[critical-line theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
through [the port in that dependency](https://github.com/spiderduckpig/planar-unit-distances/tree/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85/third-party/openai-math).
[PositiveUnits.Line](PositiveUnits/Line.lean) instantiates the theorem
inside Lean. Neither bound has an extra hypothesis on zeta zeros.

[Apache License 2.0](LICENSE)
