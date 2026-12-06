# Norin–Sun, Question 8

The target is `RobustNorinSun.question8_coefficient_one`. It states that the greatest real $c$ such that every finite simple graph satisfies $c\tau_1(G)\le\tau_2(G)$ is $1$.

## Proof and dependencies

- `ConeTriangleCover.lean` relates the numbers of the cone calculation to ordinary edge subsets meeting every triangle at least once or twice. It also verifies that the optimization can be restricted to actual graph edges.
- `Question8Criterion.lean` deduces the optimum from graphs with arbitrarily small independence ratio.
- `SmallIndependence.lean` constructs the required family by applying the formalization of Noga Alon's triangle-free process by Aristotle and Boris Alexeev to the empty graph. The proof uses the auxiliary declarations `Erdos134.exists_Gm_bounded_indep` and `Erdos134.binom_entropy_bound`. It sets $c=\min(1/10,\varepsilon/5)$ and checks the size conditions by limits in Mathlib.
- `Question8.lean` combines the two results. The sharp-order theorem of Kim supplies an alternative written proof of existence. The Lean proof uses the checked Alon intermediate.

The checker fetches the upstream Lean source at commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` and checks Git blob `419f5b74281ac79fb83ab0063f51bce7f39541af`. Its only compatibility edit for the pinned Lean toolchain replaces the obsolete name for a transitive relation by its explicit quantified type. Lean checks the upstream source and all local modules together. [Alon, Triangle-free graphs of diameter 2](https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf) · [Pinned Lean source](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos134.lean)

## Replay

From the project root where the pinned Mathlib dependencies are available, run:

~~~sh
lake env python question8/verify.py
~~~

For an offline replay, pass `--alon-source PATH` with the unmodified file from the pinned commit. A successful replay prints the final theorem's axiom report. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

[Written argument and historical question](../review-draft-0.1/ramsey-question-8.md)


The replay on Lean v4.35.0-rc3 compiled the pinned upstream module and all five local modules. The resulting axiom report for the final theorem was [propext, Classical.choice, Quot.sound].
