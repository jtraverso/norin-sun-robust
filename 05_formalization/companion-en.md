# Formalization Companion to *A Robust Norin–Sun Inequality for Marked Graphs*

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · December 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repository](https://github.com/jtraverso/norin-sun-robust)

This companion identifies the Lean statements behind the [manuscript](../01_manuscript/norin-sun-en.md), describes the finite check, and records the proof dependencies. The [proof ledger](../06_proof_ledger/ledger-en.md) maps each part of the proof to its formal verification.

## 1. From the manuscript to Lean

A graph and its marks are represented by simple graphs `G` and `S` on the same finite type with $S\le G$. A cut is a Boolean assignment on vertices. The Lean theorems produce a cut with the stated budget. Minimizing its internal cost over cuts gives the manuscript's statements in terms of $b(G)$.

| Manuscript | Lean declaration | Source |
|---|---|---|
| §2.1, four-position inequality | `RobustNorinSun.FourPositions.inequalities_on_graph` | [FourPositionGlobal.lean](../formalizacion/FourPositionGlobal.lean) |
| §2.2, conflict accounting | `weighted_wedge_sum` and the pivot absorption calculation | [PivotIncidence.lean](../formalizacion/PivotIncidence.lean), [PivotAbsorption.lean](../formalizacion/PivotAbsorption.lean) |
| §2.3, constant and graph induction | `RobustNorinSunDensity.cutConstant`, `robust_norin_sun_linear`, `RobustNorinSun.exists_cut_robust` | [RobustNorinSunDensity.lean](../optimizacion/RobustNorinSunDensity.lean), [RobustNorinSunLinear.lean](../formalizacion/RobustNorinSunLinear.lean), [RobustNorinSunGraph.lean](../formalizacion/RobustNorinSunGraph.lean) |
| Theorem 1, common cut for both bounds | `RobustNorinSun.exists_cut_robust_min` | [RobustNorinSunSqrt.lean](../formalizacion/RobustNorinSunSqrt.lean) |
| Equation (7), integer pruning | `RobustNorinSun.exists_cut_integer_threshold` | [IntegerConflictCut.lean](../formalizacion/IntegerConflictCut.lean) |
| Theorem 2, weighted bound | `RobustNorinSun.exists_cut_weighted` | [WeightedRobust.lean](../formalizacion/WeightedRobust.lean) |
| Theorem 3, attainment and primal–dual equality | `RobustNorinSun.capped_primal_attains_dual`, `RobustNorinSun.capped_primal_eq_dual` | [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean) |
| Theorem 3, general and support-sensitive bounds | `RobustNorinSun.exists_cut_capped_dual`, `RobustNorinSun.exists_cut_capped_primal_support` | [CappedDualOptimum.lean](../formalizacion/CappedDualOptimum.lean), [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean) |
| §4, threshold support and example | `supportProbability_eq_measure`, `supportProbability_const_example` | [ThresholdSupport.lean](../formalizacion/ThresholdSupport.lean) |
| §5, extremal examples and limit | `tripartite_constant_lower`, `matching_linear_excess`, `block_excess_attained`, `block_scale_limits` | [ExtremalTripartite.lean](../formalizacion/ExtremalTripartite.lean), [ExtremalMatching.lean](../formalizacion/ExtremalMatching.lean), [AsymptoticBlocks.lean](../formalizacion/AsymptoticBlocks.lean) |

The graph induction holds uniformly in a conflict bound $t$, which is kept fixed on induced subgraphs. The certificate is carried from graphs of order at most four to an arbitrary finite type by grouping ordered quadruples by their support, relabeling each support, and summing the certified inequality. The integer identity used for the threshold refinement is proved before the final substitution of the optimum primal value.

## 2. Finite verification

Each of the $\binom k2$ unordered pairs on a support of size $k\le4$ has three possible statuses. The certificate ranges over all $1+1+3+27+729=761$ colorings including order zero. It checks the onto quadruples, including tuples with repeated entries. The ordinary Lean tactic `decide` proves the finite comparisons. The main graph theorem uses their transported inequality through the certified weighted pivot calculation.

The Python reader computes the corresponding coefficients by inclusion–exclusion over induced supports. This gives an independent way to reconstruct the sums. The written paper also specifies the direct loop used in Section 2.1. [Lean certificate](../formalizacion/FourPositionCertificate.lean) · [Transport](../formalizacion/FourPositionTransport.lean) · [Python reader](../verificar_norin_robusto.py)

## 3. Dependencies and rebuilding

The [toolchain](../lean-toolchain) pins Lean `v4.35.0-rc3`. The [Lake configuration](../lakefile.toml) pins Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. It declares the component libraries and the formalization target. The proof of finite packing and covering duality is vendored in the tree. It originated in the author's fractional split profiles development at commit `f8690bcba57bddc5deefd8626f5b07e0d63e6086`. The capped packing applies the theorem to rows indexed by physical edges and an additional cap row per triangle. Its columns are triangles. [Vendored proof](../formalizacion/FiniteLPDuality.lean) · [Original source](https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean)

With the pinned dependencies available, run these commands from the project root.

~~~sh
lake build RobustNorinSunArithmetic RobustNorinSunDensity
lake build RobustNorinSunFormalization
python verificar_norin_robusto.py
python optimizacion/verify_open_wedges.py
~~~

The release audit recompiles the recorded Lean sources and records the axiom reports in [the build log](../audit/LEAN-BUILD.txt). The audit of the declarations behind the manuscript reported only `propext`, `Classical.choice`, and `Quot.sound` as axioms, with no `sorryAx`. In particular, capped primal–dual equality depends on the checked finite LP proof. Norin and Sun's result is recovered by setting $Q=0$, so their theorem enters as historical attribution.

## 4. Separate formalization of Question 8

The cone calculation in [ConeRatio.lean](../formalizacion/ConeRatio.lean) proves the limit of the cone-specific covering ratio from a family with independence ratio tending to zero. Kim's Theorem 1.1 supplies such a family in the written argument through $\alpha(H)\le9\sqrt{n\log n}$. The two declarations in [RamseyConeBridge.lean](../formalizacion/RamseyConeBridge.lean) check the implication from Kim’s estimate and the passage from arbitrarily small independence ratio to a sequence of cones. The [Question 8 record](../07_question8/question8-en.md) derives the exact coefficient $c_\tau=1$ and gives a shorter existence proof by random sampling and vertex deletion. The checked proof of [Question 8](../question8/Question8.lean) gives the exact value $c_\tau=1$. [ConeTriangleCover.lean](../formalizacion/ConeTriangleCover.lean) identifies the cone parameters with ordinary triangle-cover numbers. [SmallIndependence.lean](../question8/SmallIndependence.lean) obtains the graph family from the checked Alon formalization. The [reproduction instructions](../question8/README.md) pin that source and give the replay command. [Kim, Theorem 1.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf) · [Norin and Sun, Question 8](https://arxiv.org/pdf/1602.04370#page=13)
