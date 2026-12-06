# A Robust Norin–Sun Inequality for Marked Graphs

This snapshot formalizes Theorem 1 of the
[preprint](https://doi.org/10.5281/zenodo.24883965). It proves that a graph
on $n$ vertices with a set of marked edges admits a cut for which the
number of marks plus the number of internal edges is at most
$n^2/4 + \min(Cnt, 2\sqrt{CnQ})$, where $t$ bounds the conflicts on
any marked edge, $Q$ counts the conflicting pairs and
$C=(13+\sqrt{133})/32$. Two marked edges conflict if they belong to the
same triangle.

`Challenge.lean` states the theorem independently. `Solution.lean` proves
it using the Lean sources included here. The proof uses the three standard
axioms `propext`, `Classical.choice`, and `Quot.sound`, with no custom
axioms. See [formalization.yaml](formalization.yaml) for authorship, scope,
and use of AI, and [LICENSE](LICENSE) for the terms of this snapshot.
