# Internal audit · Preprint 1.0

Verdict: **PASS**  
Editorial verdict: **EDITORIALLY_READY**

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Preprint repository](https://github.com/jtraverso/norin-sun-robust)

## Scope and protected elements

| ID | Location | Protected content | Editorial change |
|---|---|---|---|
| M1 | Theorem 1 and equations (1)–(7) | Marked-edge and conflict definitions, constant, quantitative bounds, local certificate and induction | Translation and typesetting |
| M2 | Theorem 2 and equation (8) | Positive endpoint support, weighted conflict terms, and scale of each quantity in the blow-up | Restored the omitted degree factor in the prose list. The order, marked count, maximum conflict degree and total conflicts scale by $k,k^2,k,k^3$, respectively. |
| M3 | Theorem 3 and equations (9)–(10) | The cap, feasible packing and dual, attainment, conflict-support probability and threshold calculation | Translation and typesetting |
| M4 | Section 5 | Example families, constants and limiting regimes | The third table row now states $h\ge3$, matching the $h=k+3$ family and ensuring a nonzero conflict count in the ratio. |
| Q8 | Separate note and theorem | Exact universal coefficient $c_\tau=1$, cone identification and existence of the required triangle-free family | Translation and production metadata |

The mathematical owner is Juan Pablo Traverso Gianini. The baseline is frozen in [BASELINE.sha256](BASELINE.sha256). The two proof-aligned corrections are explicit above. The theorem statements, displayed equations, quantifiers of the main results, dependencies, and scope of the novelty claims were preserved. The original Norin–Sun theorem is background and is obtained with $Q=0$. The Question 8 result checks Alon's formal source at the pinned revision as part of the build. The independent probabilistic argument stays in the mathematical note.

## Writing and bilingual parity

The general mathematical preprint profile uses the author's Split Gap III LaTeX and PDF as layout references. No particular journal convention is assumed. The six sciwrite checks covered the following.

| Pass | Review outcome |
|---|---|
| Clutter | The compact theorem statements and proof signposts remain in place. The separate companion carries the implementation names. |
| Voice | The proof uses direct verbs for the operations on cuts, marks and triangle weights. |
| Structure | The quantitative cut theorem appears in the introduction. The weighted theorem, capped bound, examples and separate Question 8 note each retain their own scope. |
| Terminology | Mark, conflict, cut, cap and threshold were kept consistent. The Spanish translation uses the same distinctions. |
| Numerical and citation consistency | The scalar constant, ten numbered equations, three principal statements, table counts and citation numbering were checked against their counterparts. |
| Abstract | The paragraph states the antecedent, conflict model, two quantitative errors, application and formal status. The constants are part of the result. |

The full inline-math inventory and each display agree across the English and Spanish Markdown sources. Display content agrees with the matching TeX sources. Figure geometry is identical across languages. The TeX and PDF hashes are bound pairwise in [PDF-BINDINGS.json](PDF-BINDINGS.json).

## Formal checks

PASS: 44 source modules including the pinned upstream source; 113 declarations audited.

The [build log](LEAN-BUILD.txt) and [Lean source hashes](LEAN-SOURCES.sha256) bind the evidence to the sources in this edition. The checks compile separate explicit modules from the Lake inventory, plus the separate Question 8 closure with the pinned upstream source. The final reports for the manuscript's main statements and the Question 8 theorem use only propext, Classical.choice, and Quot.sound. The project has explicit build targets. The audit makes no claim that a single library name re-exports all declarations.

The independent [finite checks](FINITE-CHECKS.txt) passed for the 761 colored inputs, the 666 supports in the paper's direct formulation, the 43,833 open-wedge checks, and the Clebsch example. These checks accompany the Lean evidence.

## Rendered review and sealing

Eight PDF 1.7 files were built from the delivered LuaLaTeX sources with two passes. The final job logs reported the expected outputs and no overfull boxes, missing glyphs or unresolved references. All 25 pages were rendered and inspected in contact sheets. The first pages, theorem, figure, table, and references were compared with representative pages from the author's previous preprint. Dense and changed areas were inspected at readable resolution. URI targets and relative sources were checked.

Unresolved editorial queries: none. The public payload uses the reserved DOI and the repository version tag. The edition and its archive are sealed after this audit and artifact verification.
