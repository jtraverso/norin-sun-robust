# Proof ledger for the robust Norin–Sun inequality

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · December 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repository](https://github.com/jtraverso/norin-sun-robust)

## 1. Cut budget and induction

The [manuscript](../01_manuscript/norin-sun-en.md) sets $C=(13+\sqrt{133})/32$ and proves
$$
m+b(G)\le n^2/4+\min\{Cnt,\,2\sqrt{CnQ}\}.
$$

| Step | Check |
|---|---|
| Pivot and local inequality (2)–(3) | Group the ordered quadruples by their support. The finite certificate includes repeated vertices. [FourPositionGlobal.lean](../formalizacion/FourPositionGlobal.lean) |
| Conflict accounting (4)–(5) | Charge each conflicting pair to its two marks and retain the degree square. Count open wedges by missing pairs and high marked degrees. [PivotIncidence.lean](../formalizacion/PivotIncidence.lean) · [ColoredBudget.lean](../formalizacion/ColoredBudget.lean) |
| Inductive restoration | Fix the conflict bound. Use either the uniform cut, an all-marked triangle, or a pivot. The scalar budget uses $(16C-12)(16C-1)=3$. [RobustNorinSunLinear.lean](../formalizacion/RobustNorinSunLinear.lean) |
| Total conflict count | Remove marks with large remaining conflict degree and minimize the resulting bound. [RobustNorinSunSqrt.lean](../formalizacion/RobustNorinSunSqrt.lean) |

## 2. Weighted and capped bounds

For the weighted theorem, integer multiplicities replace vertices by independent classes. The four quantities for order, marked weight, maximum conflict degree, and conflict count scale by $k,k^2,k,k^3$. The cut cost scales by $k^2$. Rational approximation preserves the positive support. [WeightedRobust.lean](../formalizacion/WeightedRobust.lean)

For the capped packing theorem, the LP uses one row for each actual edge and a cap row for each triangle. The expected counts of deleted edges, marks, and conflicts are evaluated before the cut is averaged. The support refinement uses adjacent integer pruning thresholds. [ThresholdMoments.lean](../formalizacion/ThresholdMoments.lean) · [ThresholdSupport.lean](../formalizacion/ThresholdSupport.lean) · [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean)

## 3. Reproduction

The [formalization companion](../05_formalization/companion-en.md) maps the statements to Lean declarations. The [build log](../audit/LEAN-BUILD.txt) records the axiom checks. The [note on Question 8](../07_question8/question8-en.md) gives the separate cone argument and its formal proof source.

