# Graph Isomorphism with an Excluded Topological Minor

Xuda Ye · Deming Chu · Zhihan Zhang

[Manuscript](main.pdf) · [Project overview](../README.md) · [Proof reader](../Pseudo-Proofs/dependencies.html) · [BibTeX](../citation.bib)

The 25 December 2026 manuscript has 57 pages. The PDF page numbers match the printed numbers. Some sections share a page.

## Reading the argument

For the statement and applications, start with [Theorem 1](main.pdf#page=3) and [Table 2](main.pdf#page=6). For a short route to fixed-parameter tractability, use [Proposition 6.2](main.pdf#page=26) for the boundary comparisons and continue with [Section 9.3](main.pdf#page=43). This gives $2^{O(h)}n^{O(1)}$. The refinement in Sections 6–8 gives the sharper $h^{O(\log h)}n^{O(1)}$ bound.

| Source | PDF | Main question |
| --- | --- | --- |
| [1. Common boundaries](sections/01-introduction.tex) | [2–5](main.pdf#page=2) | Why can four individually feasible matches be incompatible? |
| [2. Polynomial ranges](sections/02-families.tex) | [6–10](main.pdf#page=6) | Which structural bounds suffice, and what follows for hypergraphs? |
| [3. Transport](sections/03-transport.tex) | [10–14](main.pdf#page=10) | How do comparisons in a smaller action retain the kernel on the original points? |
| [4. Invariant cores](sections/04-cores.tex) | [14–20](main.pdf#page=14) | How are the pieces chosen before any map is tried? |
| [5. Extension](sections/05-extension.tex) | [20–25](main.pdf#page=20) | How do compatible tables enforce a single map on overlapping boundaries? |
| [6. Occupied cosets](sections/06-labelings.tex) | [25–29](main.pdf#page=25) | How do we refine a list without enumerating all finer cosets? |
| [7. Linear forms](sections/07-linear.tex) | [29–38](main.pdf#page=29) | How do we find a small orbit of actual forms spanning the dual? |
| [8. Simple factors](sections/08-simple.tex) | [38–42](main.pdf#page=38) | How can a nonabelian factor force a strict decrease? |
| [9. Total cost](sections/09-exclusion.tex) | [42–44](main.pdf#page=42) | Why do at most $4n^4$ ordered boundary list comparisons suffice? |
| [10. Conclusion](sections/10-conclusion.tex) | [44](main.pdf#page=44) | What remains open for canonical labeling? |
| [Formal verification](verification.tex) | [44](main.pdf#page=44) | What does Lean check about the running time, outputs and classification theorem? |
| [A. Local parameters](appendices/a-parameters.tex) | [45–46](main.pdf#page=45) | How do successful parameter choices bound the cost on a particular input? |
| [B. Incidence moments](appendices/b-subsets.tex) | [47–55](main.pdf#page=47) | How can we double the order of a moment without storing the full tensor? |
| [References](references.bib) | [56–57](main.pdf#page=56) | Which results are used from earlier work? |

[Corollary 2.4](main.pdf#page=9) gives the hypergraph bound. Its [proof](main.pdf#page=13) encodes the multiplicities of the edges in fixed positions, so only the vertices contribute to the group parameter.

The [proof outline](../Pseudo-Proofs/README.md#reading-order) orders the arguments by dependency. In particular, [Proposition B.6](main.pdf#page=52) supplies the vector calculation for [Proposition 3.8](main.pdf#page=13), whose proof starts on [page 54](main.pdf#page=54).

## Formal verification

Lean 4 verifies [Theorem 1](main.pdf#page=3) and [Corollary 2.4](main.pdf#page=9). The [verification page](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/verification.html) explains the input words, the cost of each RAM instruction and the theorem statements. The [final module](../Lean/GIE/Integration/Classification.lean) applies the classification proof from [AxiomMath](https://github.com/AxiomMath/CFSG) through the bounded-degree library. The [verification instructions](../Lean/README.md#verification) identify the reused libraries and the [log](../Lean/Build.log) records the check.

## Results from the bounded-degree paper

The manuscript and [proof outline](../Pseudo-Proofs/references.md#references::ref::YCL) cite the [23 December version](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/main.pdf) of the bounded-degree paper by Ye, Chu and Lin. For an action on $s$ points, the [24 December revision](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/fe51ade3376d0bbd28c91dae0b2f2b1751f22b28/Paper/chapters/12-intersection.tex#L89-L105) stops subdividing each block once its size is at most $\sqrt{s}$. This changes the proof of [Proposition 12.8](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/fe51ade3376d0bbd28c91dae0b2f2b1751f22b28/Paper/chapters/12-intersection.tex#L219-L235) and preserves its hypotheses and conclusion.

Our [Proposition 3.6](main.pdf#page=12) uses their [Corollary 24.12](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/fe51ade3376d0bbd28c91dae0b2f2b1751f22b28/Paper/chapters/24-degree.tex#L314-L323), which is identical in both versions. For $t\ge5$, the hypothesis is that every composition factor of $\Gamma=L/K$ embeds in $S_t$. There is no such restriction on $K$. Coset intersection, compatible-table matching and string transport in explicit actions each have bit cost $2^{O(\log^2(t+2))}N^{O(1)}$. For a nonempty answer $Ju$, the algorithm returns a lift of $u$ and generators of the full preimage of $J$ in $L$.

## Building the PDF

From this directory, use a TeX Live installation with pdfLaTeX, BibTeX and latexmk. The [preamble](preamble.tex) lists the packages. Figures are drawn in TeX.

```sh
latexmk -pdf -synctex=1 -interaction=nonstopmode -halt-on-error main.tex
```

The master file [main.tex](main.tex) fixes the manuscript date at 25 December 2026. After repagination, check links in both homepages, the reading guides and the offline reader. The comments beginning with `% PP` in the source identify related proof entries.
