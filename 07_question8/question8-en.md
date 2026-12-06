# Question 8 and the triangle-free input

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · December 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repository](https://github.com/jtraverso/norin-sun-robust)

## Theorem needed

Theorem 1.1 of Jeong Han Kim’s *The Ramsey Number $R(3,t)$ has Order of Magnitude $t^2/\log t$* provides, for every sufficiently large $n$, an $n$-vertex triangle-free graph $H$ with
$$
\alpha(H)\le 9\sqrt{n\log n}.
$$
Dividing by $n$ gives $\alpha(H)/n\le9\sqrt{\log n/n}\to0$. The proof of Kim's bound uses a semirandom edge process and the concentration argument in Lemma 2.1. The application to Question 8 needs only a sequence with independence ratio tending to zero. [Kim, Theorem 1.1 and Lemma 2.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf)

## Consequence for the precise question

Let $H^+$ be obtained from a triangle-free $H$ by adding a universal apex. Its triangles consist of a base edge $uv$ of $H$ and the two spokes to $u,v$. Write $\tau_i$ for the minimum size of an edge set that meets each triangle in at least $i$ edges.

A minimum vertex cover of $H$ gives a one-edge triangle cover of $H^+$ by selecting its spokes. Conversely, take any one-edge cover of $H^+$. Include in a vertex set the endpoints in $H$ of the chosen spokes and one endpoint of each chosen base edge. Every edge of $H$ meets this vertex set, whose cardinality is at most the cover size. This proves $\tau_1(H^+)=n-\alpha(H)$. All $n$ spokes form a two-edge cover. Hence, whenever $\alpha(H)<n$,
$$
1\le \frac{\tau_2(H^+)}{\tau_1(H^+)}
 \le \frac{n}{n-\alpha(H)}.
$$
For the preceding family, the right-hand side tends to $1$. Norin and Sun identify $c_\tau$ in Question 8 with the largest universal lower bound on this ratio over graphs with a triangle. The cone family gives $c_\tau\le1$ and $\tau_2\ge\tau_1$ gives $c_\tau\ge1$. Thus the written argument yields $c_\tau=1$. The [complete Lean proof](../question8/Question8.lean) uses the checked Alon intermediate for the graph family and identifies cone covers with ordinary edge covers of triangles. [Norin–Sun, Question 8](https://arxiv.org/pdf/1602.04370#page=13)

## A finite test of the proposed $5/3$ bound

The Clebsch graph has the 16 even subsets of a five-element set as vertices, with adjacency when the symmetric difference has size four. Exact enumeration gives 40 edges, no triangles, and independence number five. For independence, test the 8,008 six-subsets of its 16 vertices and take the empty set together with the four two-subsets containing one fixed element as a five-vertex witness. The cone has 17 vertices, $\tau_1=11$, and $\tau_2\le16$, giving $\tau_2/\tau_1\le16/11<5/3$. This finite check addresses the proposed lower bound. The asymptotic family determines the exact universal coefficient.

## Shorter self-contained route to the required existence theorem

For integers $k\ge2$, sample a graph on $N=k^8$ vertices, choosing each edge independently with probability $p=k^{-6}$. Write $T$ for the number of triangles and put $s=k^7$. Then
$$
\mathbb E T=\binom N3 p^3\le k^6/6,\qquad
\Pr(T\ge N/2)\le 1/(3k^2).
$$
For each fixed $s$-set, independence requires all $\binom{s}{2}$ edge choices within it to be absent. Summing over the $s$-sets and using $1-p\le e^{-p}$ gives
$$
\Pr(\alpha(G)\ge s)
 \le \binom Ns(1-p)^{\binom s2}
 \le \exp\bigl(8k^7\log k-(k^8-k)/2\bigr)\longrightarrow0.
$$
The exponent tends to $-\infty$ because its quotient by $k^8$ tends to $-1/2$. For sufficiently large $k$, the two failure probabilities sum to less than one. Choose a graph outside both bad events. Remove one vertex of every triangle in that graph and take the induced graph on the remaining vertices. This deletes at most $T$ vertices, leaves more than $k^8/2$, and cannot create a new independent $s$-set. The resulting triangle-free graph therefore has independence ratio less than $2/k$.

This argument gives an independent route to the needed existence result with a finite product distribution, Markov's inequality, a union bound, and vertex deletion. The convergence argument and cone reduction can be developed separately from the finite probability calculation.

## Checked source of the formalization

The source for the Lean formalization of Alon's theorem about diameter-two triangle-free graphs contains two relevant intermediate declarations. `Erdos134.exists_Gm_bounded_indep` produces a triangle-free supergraph with independence number at most $5cn$ under explicit hypotheses, and `Erdos134.binom_entropy_bound` discharges its binomial estimate. Take the starting graph empty and choose a fixed small positive $c\le1/10$. For large $n$, the lower conditions on $c$ hold and the independence ratio is at most $5c$. Taking $c$ arbitrarily small gives the required existence lemma. The formal proof pins and replays the relevant source with attribution. The [replay guide](../question8/README.md) records the compatibility edit and the axiom audit. [Lean source by Aristotle and Boris Alexeev](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos134.lean)
