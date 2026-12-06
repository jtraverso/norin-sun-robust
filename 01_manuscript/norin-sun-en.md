# A Robust Norin–Sun Inequality for Marked Graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · December 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repository](https://github.com/jtraverso/norin-sun-robust)

## Abstract

Norin and Sun proved that the size of a triangle-independent edge set plus the minimum number of edges whose deletion makes an $n$-vertex graph bipartite is at most $n^2/4$. We extend this inequality to marked edge sets with conflicts. Two marks conflict when they belong to the same triangle. For an $n$-vertex graph, our error is at most $Cnt$ when each mark has at most $t$ conflicts, and at most $2\sqrt{CnQ}$ when there are $Q$ conflicting pairs, where $C=(13+\sqrt{133})/32$. Examples show that both orders of error are necessary. A threshold argument applies the bound to fractional triangle packing with a cap on each triangle weight. The resulting inequality includes a refinement that depends on the probability that thresholding produces any conflict. The graph theorem and the capped-packing application are formalized in Lean.

## 1. Introduction

Let $G$ be a finite simple graph. Write $b(G)$ for the minimum number of edges internal to the two classes of a vertex bipartition. A set of edges is triangle independent if each triangle contains at most one of its edges. Norin and Sun proved that the largest such set, of size $\alpha_1(G)$, satisfies $\alpha_1(G)+b(G)\le n^2/4$, where $n=|V(G)|$ [1, Theorem 4]. We ask how much this bound changes when a prescribed set of edges has some conflicts.

For a marked set $S\subseteq E(G)$, let $\Gamma$ be the graph on $S$ in which two marks are adjacent if they belong to a common triangle in $G$. Put $m=|S|$, $t=\Delta(\Gamma)$, and $Q=|E(\Gamma)|$. We take $t=0$ when $S$ is empty. Each conflicting pair determines a unique triangle, so
$$
Q=\sum_{T\in\mathcal T(G)}\binom{|S\cap E(T)|}{2}.
$$

**Theorem 1 (Robust cut inequality).** Put $C=(13+\sqrt{133})/32$. Then
$$
m+b(G)\le \frac{n^2}{4}+\min\{Cnt,\,2\sqrt{CnQ}\}. \tag{1}
$$
In particular, maximizing over $S$ with $Q=0$ recovers the Norin–Sun inequality. We also prove a weighted form and a capped fractional packing inequality.

The application comes from the author's work on Tuza's conjecture for split graphs [2]. There a fractional solution assigns prices to physical edges, and a threshold turns the prices into marks. A cap on individual triangle weights introduces slack in the dual. That slack can permit conflicts among the marks. Theorem 1 gives a quantitative way to retain those marks in the cut argument. The finite packing and covering duality used in this application comes from the author's earlier Lean development for fractional split profiles and is included with its proof [3]. The accompanying formalization companion identifies the corresponding Lean declarations and describes the finite verification.

## 2. Proof of the maximum-conflict bound

Write $g_{uv}$ and $s_{uv}$ for the edge and mark indicators, and $d_u=\sum_v s_{uv}$. Both indicators vanish on the diagonal. For disjoint sets $X,Y$, write $e(X,Y)$ and $s(X,Y)$ for the number of edges and marks between them. Write $e(X)$ and $s(X)$ for the corresponding internal counts.

### 2.1. The pivot and its local inequality

For an ordered marked edge $uv$, set
$$
A=N_S(u),\qquad B=N_S(v)\setminus A,\qquad U=A\cup B,\qquad Z=V(G)\setminus U.
$$
Given a cut of $Z$, place $A$ and $B$ on opposite sides and flip their placement with probability $1/2$. The expected number of additional internal edges is $e(A)+e(B)+e(U,Z)/2$. Including the marks that meet $U$, the excess over the change in the quadratic term is
$$
\Phi_{uv}=e(A)+e(B)+\tfrac12e(U,Z)+s(U)+s(U,Z)
+\tfrac14|Z|^2-\tfrac14n^2. \tag{2}
$$
The next inequality applies when no triangle has three marks. The diagram gives the two possibilities for a pair of marks at a common vertex.

![Open and closed marked wedges. Thick edges are marked. A dashed pair is missing.](marked-wedges.svg)

Define
$$
\begin{aligned}
L&=4\sum_{u,v}s_{uv}\Phi_{uv},\\
D_1&=\sum_{u,v}s_{uv}(d_u-d_v)^2,\\
f_{uv}(w)&=s_{uw}(1-g_{vw})-s_{vw}(1-g_{uw}),\\
D_2&=\sum_{u,v}(1-s_{uv})\left(\sum_w f_{uv}(w)\right)^2,\\
P&=\sum_{u,v,w}s_{uv}s_{uw}g_{vw}(d_u+d_v+d_w).
\end{aligned}
$$
Then
$$
L+D_1+2D_2\le 4P. \tag{3}
$$

We verify (3) by a finite case check. In the four positions $u,v,w,x$, use $A,B,U,Z$ determined by $u,v$ and write $[E]$ for the indicator of a condition $E$. The contribution to the left side is
$$
\begin{aligned}
s_{uv}\big(&2g_{wx}([w,x\in A]+[w,x\in B])
 +(2g_{wx}+4s_{wx})[w\in U,x\in Z]\\
 &+2s_{wx}[w,x\in U]+[w,x\in Z]-1\\
 &+(s_{uw}-s_{vw})(s_{ux}-s_{vx})\big)
 +2(1-s_{uv})f_{uv}(w)f_{uv}(x).
\end{aligned}
$$
Internal edges and marks appear twice in the ordered pair $w,x$, which gives the factors of two. The term $[w,x\in Z]-1$ sums to $|Z|^2-n^2$. The last two products expand the two squares. The contribution to $4P$ is
$$
4s_{uv}s_{uw}g_{vw}(s_{ux}+s_{vx}+s_{wx}).
$$
Group the quadruples by their support, the set of distinct vertices used by the four positions. For each support of size $k$, label its unordered pairs as missing, ordinary, or marked. Sum the two expressions over all maps from the four positions onto the support. The finite check compares these two sums for every labeling with no all-marked triangle. Thus the comparison includes repeated positions and uses the zero diagonal.

| Support order $k$ | Pair labelings before filtering | Maps onto a fixed support |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 3 | 14 |
| 3 | 27 | 36 |
| 4 | 729 | 24 |

After filtering there are 666 labelings across the four support orders. The following loop checks them. In Lean, summing the checked inequalities over supports gives (3) for arbitrary finite graphs.

```text
for k = 1, 2, 3, 4:
    for each labeling of the unordered pairs of {0, ..., k-1}:
        if some triple has three marked pairs: continue
        total = 0
        for (u, v, w, x) with support {0, ..., k-1}:
            total += right contribution - left contribution
        assert total >= 0
```

### 2.2. Conflict counts and a degree bound

Put $D=\sum_u d_u^2=\sum_{\{u,v\}\in S}(d_u+d_v)$. For a marked edge $uv$, order its ends so $d_v\ge d_u$. Let $a$ and $b$ count its conflicts incident with $u$ and $v$, respectively. Write $s=d_u+d_v$ and $\delta=d_v-d_u$. Thus $a+b\le t$. A conflict between $uv$ and $uw$ contributes $2(d_u+d_v+d_w)$ to $P$, from the two orders of the marked neighbors of $u$. Assign $3s/2+\delta/2=d_u+2d_v$ to the occurrence on $uv$ and $d_u+2d_w$ to the occurrence on $uw$. Their sum is $2(d_u+d_v+d_w)$. A conflict centered at the higher-degree endpoint of an edge reverses the sign of $\delta/2$. The term $D_1/4$ charges $\delta^2/2$ per marked edge. Consequently,
$$
\begin{aligned}
P-D_1/4
&=\sum_{\{u,v\}\in S}
\left(\tfrac32(a+b)s+\tfrac12((a-b)\delta-\delta^2)\right)\\
&\le \tfrac32tD+\tfrac18t^2m.
\end{aligned}
\tag{4}
$$
The last step uses $(a-b)\delta-\delta^2=(a-b)^2/4-(\delta-(a-b)/2)^2$.

Let $M=\binom n2-e(G)$, $\mu=2m/n$, and $V=\sum_u(d_u-\mu)^2=D-2\mu m$. When $n>0$,
$$
D\le(t+2)m+4\mu M+4V. \tag{5}
$$
To see this, count ordered pairs of distinct marked neighbors of each center. There are $D-2m$ such pairs. If their endpoints are adjacent, the wedge is closed. Each conflicting pair contributes two orders, and $2Q\le tm$. If the endpoints form a missing pair and one endpoint has degree at most $2\mu$, there are at most $2\mu$ common marked neighbors and two orders per missing pair. This accounts for at most $4\mu M$. For the remaining wedges both endpoints lie in $H=\{u:d_u>2\mu\}$. Put $a_u=|N_S(u)\cap H|$. Then
$$
a_u^2\le 2\mu a_u+(d_u-2\mu)_+d_u.
$$
When $a_u\le2\mu$, the first term suffices. Otherwise $a_u(a_u-2\mu)\le d_u(d_u-2\mu)$. Summing and using $\sum_u a_u=\sum_{v\in H}d_v$ gives $\sum_u a_u^2\le\sum_{v\in H}d_v^2$. For $v\in H$, the inequality $d_v>2\mu$ implies $d_v\le2(d_v-\mu)$. Thus $\sum_{v\in H}d_v^2\le4V$, proving (5).

### 2.3. Induction and the constant

Fix $t$ and induct on $n$ for graphs of conflict degree at most $t$. The empty graph gives the base case. A uniform random cut has expected internal cost $e(G)/2$. Since $e(G)=n(n-1)/2-M$, this proves the desired bound whenever
$$
m\le Cnt+n/4+M/2. \tag{6}
$$

Suppose first there is an all-marked triangle. Remove its vertices and apply induction. The three vertices contribute one internal edge and three marks. Independently flip a fixed $1+2$ placement of the triangle. For an outside vertex with $j$ neighbors and $h$ marked neighbors on the triangle, the expected cost is $j/2+h$. For all $0\le h\le j\le3$,
$$
j/2+h\le 3/2+3h(j-1)/4.
$$
For $j=0,1,2,3$, the difference between right and left is $3/2,\ 1-h,\ 1/2-h/4,\ h/2$, respectively. Each marked edge from the vertex to the triangle gives $j-1$ conflicts with the three internal marks. The internal marks each already have two conflicts in the triangle. Therefore the sum of $h(j-1)$ over outside vertices is at most $3(t-2)$. Restoring the triangle costs at most $4+3(n-3)/2+9(t-2)/4$. Subtracting $n^2/4-(n-3)^2/4$ leaves $9t/4-11/4$, at most $3Ct$ since $C>3/4$.

Now suppose there is no all-marked triangle and (6) fails. Then $m>0$. Multiply the strict reverse of (6) by $8\mu$ to obtain
$$
8\mu m>(16Ct+4)m+4\mu M.
$$
Substituting $V=D-2\mu m$ into (5) and using this inequality gives $((16C-1)t+2)m\le3D$. Since
$$
(16C-12)(16C-1)=3,
$$
we obtain
$$
\frac32tD+\frac18t^2m
\le\left(\frac32+\frac{3}{8(16C-1)}\right)tD=2CtD.
$$
This bounds $P-D_1/4$ by (4). By (3) and $D_2\ge0$, we have $\sum_{u,v}s_{uv}\Phi_{uv}\le2CtD$. For a marked edge $uv$, the two marked neighborhoods are disjoint. A shared marked neighbor would form an all-marked triangle. Thus $\sum_{u,v}s_{uv}|U|=2D$. Some ordered marked edge has $\Phi_{uv}\le Ct|U|$. Apply induction on $Z$ and extend the cut as in (2). One orientation attains at most the expected cost. The total cost, including all marks, is at most $n^2/4+Ct|Z|+\Phi_{uv}\le n^2/4+Cnt$. This completes the induction.

## 3. Total conflicts and vertex weights

For an integer $j\ge1$, remove marks of conflict degree at least $j$, one at a time, measuring degrees on the remaining marked set. Each removal destroys at least $j$ remaining conflicts, so there are at most $Q/j$ removals. The underlying graph and its cut cost are unchanged. The remaining marks have conflict degree at most $j-1$. Hence
$$
m+b(G)\le n^2/4+Cn(j-1)+Q/j. \tag{7}
$$
For a real $a>0$, one may instead remove marks while the current degree exceeds $a$. The cost is at most $Q/a$, and the surviving conflict degree is at most $a$. For $Q>0$ minimize $Cna+Q/a$ at $a=\sqrt{Q/(Cn)}$. For $Q=0$ use the maximum-conflict bound with $t=0$. Together these prove (1).

**Theorem 2 (Weighted cut inequality).** Give vertex $u$ a nonnegative real weight $w_u$. Let $W=\sum_u w_u$, count each edge $uv$ with weight $w_uw_v$, and write $m_w,b_w$ for the resulting marked weight and minimum internal weight. For a marked $uv$ of positive endpoint weights, its weighted conflict degree is
$$
\sum_x w_x(s_{ux}g_{vx}+s_{vx}g_{ux}).
$$
Let $t_w$ be the maximum of these degrees, with value zero for an empty maximum, and put $Q_w=\sum_T(\prod_{u\in T}w_u)\binom{|S\cap E(T)|}{2}$. Then
$$
m_w+b_w\le W^2/4+\min\{CWt_w,\,2\sqrt{CWQ_w}\}. \tag{8}
$$

*Proof.* For rational weights, choose an integer scale $k$ for which $kw_u$ is integral. Replace vertex $u$ by that many independent copies. Each original edge or mark becomes a complete bipartite graph with its original status. The vertex count, marked count, maximum conflict degree, and total conflicts scale by $k,k^2,k,k^3$, respectively. The cut cost scales by $k^2$. Indeed, with all other classes fixed, the cut cost is affine in the number of copies of one vertex on either side. We can move that entire class to the cheaper side and repeat for every class. Applying (1) and dividing by $k^2$ gives (8). For real weights, take rational approximations with the same positive support. Each fixed cut cost and all the weighted counts converge. The minimum over the finite set of cuts and the maximum over the fixed set of positive marked edges also converge, so (8) follows. $\square$

## 4. Application to capped fractional triangle packing

For $0<\kappa\le1$, let $\lambda_\kappa(G)$ be the maximum of $\sum_T w_T$ subject to $0\le w_T\le\kappa$ and $\sum_{T\ni e}w_T\le1$. Finite packing and covering duality gives the minimum of
$$
Z+\kappa U_0,\qquad
z_e,u_T\ge0,\quad \sum_{e\in T}z_e+u_T\ge1,\qquad
Z=\sum_e z_e,\quad U_0=\sum_T u_T,
$$
as the same value. One can take $z_e\le1$ by truncation, and for fixed prices the minimum $u_T$ is the positive part of the triangle deficit. Thus the minimum is attained by continuity on the compact price box. Write $S_+=\sum_e(3z_e-1)_+$.

**Theorem 3 (Capped price–cut inequality).** For optimum prices and slacks,
$$
b(G)\le n^2/4-e(G)+3\lambda_\kappa(G)-S_+/2+3Cn/(2\kappa). \tag{9}
$$
For the threshold experiment below let $p$ be the probability of at least one conflict, $\rho=2\kappa/3$, and $j=\lfloor1/\rho\rfloor$. The last term in (9) may be replaced by
$$
pCn\bigl(2j-\rho j(j+1)\bigr). \tag{10}
$$

*Proof.* Choose $a$ uniformly in $(0,1/3]$. Delete edges with $z_e>1-2a$ and mark edges with $z_e<a$. A mark survives since $a\le1-2a$. An edge is deleted when $a>(1-z_e)/2$ and is marked when $a>z_e$. Intersect each interval with $(0,1/3]$ and multiply its length by three. The deletion probability is $3(1/3-(1-z_e)/2)_+=(3z_e-1)_+/2$. The marking probability is $(1-3z_e)_+=1-3z_e+(3z_e-1)_+$. If a given pair of triangle edges is marked, put $B$ equal to the larger of their prices and $P$ equal to the third price. For a surviving triangle the threshold lies in $B<a\le(1-P)/2$. Since $P+2B\ge 1-u_T$, this interval has length at most $u_T/2$. Its probability is at most $3u_T/2$. Summing over the three pairs yields $q=\mathbb E Q\le 9U_0/2$, where $Q$ now counts conflicts in the surviving graph.

Apply (1) to the surviving graph, restore the deleted edges, and average. The expected mark count is $e(G)-3Z+S_+$; the expected deletion count is $S_+/2$. Thus for $A=Cn$,
$$
F:=b(G)-(n^2/4-e(G)+3Z-S_+/2)\le \mathbb E[2\sqrt{AQ}].
$$
For $\rho>0$, expanding $(\sqrt{A/\rho}-\sqrt{\rho Q})^2\ge0$ gives $2\sqrt{AQ}\le A/\rho+\rho Q$. At $\rho=2\kappa/3$, $\rho q\le3\kappa U_0$, which proves (9).

For (10), use (7) with $j$ when $Q>0$ and the zero-conflict bound otherwise. This gives $F\le pA(j-1)+q/j$ for each integer $j\ge1$. Multiply the inequalities for $j$ and $j+1$ by $j$ and $j+1$, respectively. Take their weighted sum with weights $(j+1)\rho-1$ and $1-j\rho$. The weights are nonnegative since $j\le1/\rho<j+1$. They sum to $\rho$, which is the coefficient on $q$. The other coefficients simplify as follows.
$$
\begin{aligned}
j((j+1)\rho-1)+(j+1)(1-j\rho)&=1,\\
j(j-1)((j+1)\rho-1)+j(j+1)(1-j\rho)&=2j-\rho j(j+1).
\end{aligned}
$$
The first line gives the coefficient on $F$ and the second gives the coefficient on $pA$. Thus
$$
F\le pA[2j-\rho j(j+1)]+\rho q.
$$
Again use $\rho q\le3\kappa U_0$. $\square$

For a graph with a triangle, the feasible prices $z_e=8/25$ with $u_T=1/25$ give $p=1/25$. Indeed, conflicts occur exactly for $8/25<a\le1/3$. This illustrates the support term for feasible prices. Equations (9)–(10) use optimum prices so that the objective is $\lambda_\kappa(G)$.

## 5. Examples and the scale of the error

The following three families illustrate the scale of the error terms in Theorem 1.

| Graph and marked set | Maximum conflict degree | Excess $m+b(G)-n^2/4$ |
|---|---:|---:|
| $K_{s,s,s}$, all edges marked | $2s$ | $7s^2/4$ |
| $K_{s,s}$, all cross edges marked, with an ordinary perfect matching in one part, $s$ even | $1$ | $s/2$ |
| $K_n$ for even $n$, marks forming disjoint $K_h$'s, $h\ge3$, $h\mid n$ | $2(h-2)$ | $n(h-2)/2$ |

In the first example, $m=3s^2$. A cut can be chosen constant on each of the three independent parts by moving each part intact to its cheaper side. It leaves $s^2$ edges internal. Each marked edge belongs to $s$ triangles with two other marked edges, so $t=2s$. Substituting in $Cnt$ shows that any universal coefficient in the linear bound is at least $7/24$.

In the second example, each cross edge conflicts with its mate at the same vertex of the opposite part. The bipartition leaves the added $s/2$ matching edges internal. Conversely, fixing one vertex of the opposite part gives $s/2$ edge-disjoint triangles, one per matching edge, so every cut has at least that many internal edges. Here $m=s^2=n^2/4$, and the excess is $n/4$ even with $t=1$.

In the last example, $m=n(h-1)/2$, $b(G)=\binom n2-n^2/4$, and $Q=3(n/h)\binom h3=n(h-1)(h-2)/2$. The ratio of the excess to $\sqrt{nQ}$ is $\sqrt{(h-2)/(2(h-1))}$. Taking $h=k+3$ and $n=2(k+1)(k+3)$ gives $Q/n^3\to0$ and the ratio tends to $1/\sqrt2$. This shows that the total-conflict estimate has the right order even when conflicts are sparse relative to $n^3$.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex, by OpenAI, was used to explore and check arguments, develop and check Lean code, and prepare the manuscript. The author remains responsible for the arguments, citations, code and presentation. No AI system is listed as an author.

## References

1. Sergey Norin and Yue Ru Sun. *Triangle-independent sets vs. cuts*. 2016. [arXiv:1602.04370](https://arxiv.org/abs/1602.04370).
2. Juan Pablo Traverso Gianini. *Tuza and Norin–Sun formalization project*. [Project repository](https://github.com/jtraverso/tuza-norin-sun-palomar).
3. Juan Pablo Traverso Gianini. *Finite packing and covering duality*, in the fractional split profiles formalization. [Pinned Lean source](https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean).
