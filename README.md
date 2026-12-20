# Finite dictionaries for rational tensor comparison

**Research draft · Lean 4.36.0 · Pending human review** · [Read the statement](Challenge.lean) · [Read the proofs](Solution.lean) · [Check the result](VERIFICATION.md)

Suppose you have many copies of one array of numbers, the supply $Y$. You want to produce another array, the target $X$. Each participant, called a *site*, can act on its own coordinate. As the number of copies grows, can these local operations do the job?

One way to answer is to exhibit a sequence of increasingly accurate approximations. Another is to look for a small collection of building blocks and ask what a bounded observer could distinguish. Theorem 1 says these tests agree in a precise rational tensor model. The key uniformity is that **one finite dictionary works for every sufficiently large power**, once the rates have been chosen.

## What a bounded test sees

For a toy example let the selected vectors be $(1,0)$ and $(0,1)$. A linear test with coefficients $(a,b)$ assigns these vectors the numbers $a$ and $b$. If it kills both, it also kills $(3,5)$, since $3a+5b=0$. Now keep just $(1,0)$. The test $(0,1)$ still kills the selected vector, but returns $5$ on the target.

In the theorem, a test has a prescribed size limit. It might take very large coefficients to distinguish two possibilities. Also, the selected vectors must be built from the supply, their number is restricted, and the choice must work for **all** the tests at that power. The toy example only illustrates the last quantifier.

## The four statements of record

1. **[FinitePackets.equivalence](Challenge.lean#L105)**. For a finite nonempty set of sites with finite coordinate types, the two comparisons below agree for arbitrary rational arrays. Coordinate types may be empty.
   - *Dyadic matrices.* At every positive overhead $ε$ and integer precision rate $c ≥ 1$, a height rate $H$ works for all sufficiently large powers $n$. Use at most $2^{εn}$ copies of the supply power with local dyadic matrices of height at most $Hn$ bits. Each residual coordinate is within $2^{-cn}$ of an integer multiple of $2^{cn}$.
   - *Finite dictionary.* For every real test rate $r$ and positive overhead $ε$, choose a finite dictionary of rational local restrictions of powers of the supply. For each sufficiently large $n$, select at most $2^{εn}$ products of these packets, with positive lengths summing to $n$. Every integral linear form with coefficients bounded individually by $2^{rn}$ that kills all selected words must kill the target power.
2. **[TensorComparison.dictionary_iff_bounded](Challenge.lean#L196)**. With integral entries and nonempty local coordinate types, the dictionary test agrees with an explicit test using binary images. Group sites arbitrarily and choose an output observation of the target. A short list of corresponding supply observations must pass every integral test with a prescribed bound on the sum of absolute coefficients.
3. **[TensorComparison.equivalence](Challenge.lean#L182)**. Under those same integral hypotheses, the matrix test is equivalent to this grouped test. The output observation and the grouping may vary before the supply list is chosen. The tests come last.
4. **[TensorComparison.fourier](Challenge.lean#L186)**. A finite estimate explains how bounded observations yield an approximation. If the dimension, number of supplied vectors and their absolute entries are at most $2^e$ for $e ≥ 1$, tests of mass at most $2^{13e}$ suffice for the stated conclusion. After scaling by $2^{16e}$, one obtains integral coefficients of magnitude below $2^{17e}$ and a coordinatewise error strictly below $2^{-e}$ in the unscaled approximation, modulo $2^e$.

Here integral entries in the two middle statements use the ring of integers of the rational field. The finite estimate is written over the ordinary integers.

## Related results and limits

In [*The Integers We Thought We Knew: Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI*](https://hexagonmath.org/pdf/2612.04265v1#page=16), Tokuhiro Eto compares two arithmetic preorders on integral tensors and connects their monotonicity conditions (Theorems 4.3 and 4.5). The rational equivalence above compares dyadic matrices with finite packets. In particular, it does not extend Eto’s unrestricted-growth equivalence to nonintegral supplies. The example in Theorem 4.3(d) shows why this distinction matters.

A single dictionary for all sufficiently large powers does not by itself give the condition for **every prescribed partition into bounded seeds** in [Eto’s Appendix B.2](https://hexagonmath.org/pdf/2612.04265v1#page=51). We leave that question open. The [companion review note](https://github.com/skippyssk/RationalTensorBridge/blob/main/ReviewNote.md#comparison-with-eto) asks how the two formulations correspond.

## Where the proof comes from

The two pinned source developments supply essential ingredients. This project gives a source-based comparison. It makes no claim of priority.

- [OpenAI's purchase lemma](OAI/NumberTheory/EllipticRank/Star/Base/Buy.lean) supplies the finite alphabet. [ActualBuy](ActualBuy.lean) applies it with context. [ActualPackets](ActualPackets.lean) translates the packet statement into the native order.
- [Sernau's tensor library](New/Seed/Tensor/Functional.lean) and [the integral comparison](Spectrum.lean) give the image-and-test formulation. [ActualFourier](ActualFourier.lean), [ActualMask](ActualMask.lean) and [ActualBack](ActualBack.lean) connect bounded detection to dyadic matrices.
- [ActualRational](ActualRational.lean) and [ActualOrder](ActualOrder.lean) handle the passage to rational entries. [Solution](Solution.lean) connects the internal results to all four statements. [Source inventory](source-map.json) records the original and submitted hashes.

The finite-site claim needs at least one site. With no sites, local matrix products are empty products, hence $+1$, whereas packets can carry the scalar $-1$. A small number of positive units cannot approximate $-1$ at all required dyadic scales. The companion research development treats this boundary explicitly.

The four statements do not identify the entire upstream theories, establish a converse for bare singleton weighted restriction, or prove a number-theoretic conjecture. The broader correspondence between functionals and prices belongs to the [separate native development](https://github.com/skippyssk/RationalTensorBridge).

## Reproduce locally

Use Linux with unprivileged user namespaces, bubblewrap, Python 3, Git and the pinned Lean toolchain. From the repository root run

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

The script fetches the pinned Mathlib cache and invokes Lake Comparator with the toolchain's Lean kernel, con-ron and NanoDa. [Challenge.lean](Challenge.lean) imports only Mathlib. Its four deliberate proof holes specify the questions. The definitions are fully given. The [Solution](Solution.lean) supplies the proofs and never imports Challenge. [Formalization metadata](formalization.yaml) records the source relationships, automation, and limits of review.

## Credits and licence

**David Gehring** initiated and directed the project and is its responsible maintainer. Astra, working in OpenAI Codex with delegated agents, developed the comparison and its Lean proofs. A separate Codex session prepared this module port, added the explicit comparator statements and proofs and ran independent local checks. The exposition is AI-assisted. No independent human peer review or upstream endorsement is claimed.

Based on [OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) and [Luke Sernau's simplification with Claude](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) of the [Alpöge–Anonymous–Claude development](https://math.mit.edu/~drew/alpoge-anon-claude/). See [NOTICE](NOTICE), [the upstream attribution](ATTRIBUTION.md) and [the Apache 2.0 licence](LICENSE).
