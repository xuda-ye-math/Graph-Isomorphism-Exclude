---
namespace: references
imports: []
---

# References

All references to Ye, Chu and Lin use the same [revision 29e29d6](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/main.pdf). The numbered links point to the manuscript and the named links to its proof outline.

<a id="references::ref::YCL"></a>`ref::YCL`

X. Ye, D. Chu and G. Lin, [Graph Isomorphism at Bounded Maximum Degree is FPT](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/main.pdf). [Cor. 24.12](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/24-degree.tex#L314) gives [transport in explicit actions](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::cor::explicit) with a lift and generators of the full preimage. It applies [Prop. 12.8](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/12-intersection.tex#L188), [Thm. 24.11](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/24-degree.tex#L304) and [Prop. 4.15](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/04-finite-groups.tex#L414).

The sources for the linear parts of the affine comparisons come from [Lem. 10.3](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/10-common-translation.tex#L56) for nonempty sets of [moving rows](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/10_abelian/1_projections.md#10_abelian/1_projections::lem::moving) and [Lem. 12.2](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/12-intersection.tex#L18) for [pairs acting on an elementary abelian chief factor](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/11_bounds/3_small.md#11_bounds/3_small::lem::paired_source). [Lem. 2.8](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/02-computation.tex#L275) accounts for bit complexity.

---

<a id="references::ref::YCLGroups"></a>`ref::YCLGroups`

Ye, Chu and Lin, [Ch. 3](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/03-graph-reduction.tex#L66) and [Ch. 4](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/04-finite-groups.tex#L16). Defs. 3.2, 3.6, 3.8, 3.11 and [4.16](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/04-finite-groups.tex#L431) specify the [input and cost scales](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/2_groups/3_services.md#2_groups/3_services::def::sizes). Lemmas 3.3–3.4, 3.9–3.10 and 3.12 handle lifts, solution cosets and sections. See Lemmas 4.2, 4.5, 4.7, 4.10–4.11, (4.8), (4.16) and [Props. 4.17–4.18](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/04-finite-groups.tex#L470-L509) for the structure of chief factors, order bounds and [quotient algorithms](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/2_groups/3_services.md#2_groups/3_services::lem::basic).

---

<a id="references::ref::YCLSlots"></a>`ref::YCLSlots`

Ye, Chu and Lin, [Ch. 5](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/05-algebras.tex#L365), Props. 5.13 and 5.16, Cor. 5.14 on modules and Lemmas 5.18–5.19 on scalar preimages and line transport. In [Ch. 7](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L77), [Lem. 7.6](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L87) gives the split used along a single path. Def. 7.5, Lemmas 7.7–7.8 and Prop. 7.9 give the [simple slots](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/1_slots.md#7_vectors/1_slots::prop::simple_slots). Lem. 7.10 supplies the elementary lines. [Prop. 7.11 and Lem. 7.12](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L207-L266) give the [alternating dual line](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short) and its quotients.

For a module from a normal section use [Def. 7.14](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L306) and [Prop. 7.18](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L379) for the [slot cost](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/4_sources.md#7_vectors/4_sources::thm::cost). The source condition in [Def. 7.19](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L407) is part of the hypothesis on [ordinary transport](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/5_entries.md#7_vectors/5_entries::def::oracle).

---

<a id="references::ref::YCLCoordinates"></a>`ref::YCLCoordinates`

Ye, Chu and Lin, [Def. 5.5 and Lem. 5.6](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/05-algebras.tex#L104-L114) for the classical subgroup and its character orbit. See [Lem. 7.20, Defs. 7.21–7.22 and Lem. 7.23](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L428-L471) for the projections, transitions and formal action, with the contraction in [(7.45)](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L723).

Use [Lem. 23.16](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/23-rational-coordinates.tex#L425) for the [refined projections](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::refined) and [Prop. 24.8](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/24-degree.tex#L195) for the [coordinate cover](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Pseudo-Proofs/7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::reduce) before applying any source estimate. Equations (24.9) and (24.11) give the actual preimage and the total weight with the log index. Only the large classical case in defining characteristic can produce a heavy position. In coprime characteristic every position is light. The line comparison uses [Def. 24.1 and Lem. 24.2](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/24-degree.tex#L11-L28) on the full preimage of the actual subgroup. The two scalar tests are described in [Prop. 24.10](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/24-degree.tex#L266) and [Prop. 7.30](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/29e29d675f7b545c8bfe30723417e73c52a8c200/Paper/chapters/07-vector-transport.tex#L711).

---

<a id="references::ref::GPS"></a>`ref::GPS`

N. Gill, L. Pyber and E. Szabó, [A generalization of a theorem of Rodgers and Saxl for simple groups of bounded rank](https://doi.org/10.1112/blms.12338), Bulletin of the London Mathematical Society 52 (2020), 464–471. [Prop. 2.3, version 2](https://arxiv.org/pdf/1901.09255v2#page=2) bounds the order of a simple group of Lie rank $r$ by the $8r^2$-th power of its least nontrivial complex representation degree. We use it only in bounded rank.

---

<a id="references::ref::HJ"></a>`ref::HJ`

M. Hajiaghayi and M. JafariRaviz, [Deterministic $n^{O(\log n)}$ Graph Isomorphism Algorithm via Inherited Decompositions](https://arxiv.org/abs/2611.01399v2), preprint, version 2. [Prop. 7.2](https://arxiv.org/pdf/2611.01399v2#page=24) is the arbitrary-group string algorithm used by Ye, Chu and Lin on short domains.

---

<a id="references::ref::Wiebking"></a>`ref::Wiebking`

D. Wiebking, [A Decomposition-Compatible Canonization Framework for the Graph Isomorphism Problem](https://doi.org/10.18154/RWTH-2021-06242), doctoral dissertation, RWTH Aachen University, 2021. [Def. 5.10 and Thm. 5.11(2)](https://publications.rwth-aachen.de/record/821407/files/821407.pdf#page=80) concern a set of labeling cosets with one common group on the labels. The orbit parameter is measured in that group.

---

<a id="references::ref::Neuen"></a>`ref::Neuen`

D. Neuen, [Isomorphism Testing for Graphs Excluding Small Topological Subgraphs](https://doi.org/10.1145/3651986), ACM Transactions on Algorithms 20 (2024), article 25. We use the [full version, v3](https://arxiv.org/pdf/2011.14730v3#page=6), Sections 2–3 for arc colors, the two refinement operations and the definition of closure. [Thm. 3.3](https://arxiv.org/pdf/2011.14730v3#page=8) bounds boundaries. [Equation (1), Thm. 4.1 and Cor. 4.2](https://arxiv.org/pdf/2011.14730v3#page=9) supply a polynomial threshold and a nonempty invariant diagonal class in a connected graph.

---

<a id="references::ref::NeuenSurvey"></a>`ref::NeuenSurvey`

D. Neuen, [Parameterized complexity of graph isomorphism testing](https://doi.org/10.1016/j.cosrev.2026.100918), Computer Science Review 60 (2026), 100918. See [Sections 5.1.3, 5.2.1–5.2.2 and Question 5.17](https://epub.uni-regensburg.de/78630/1/1-s2.0-S1574013726000274-main.pdf#page=10) for the parameter comparisons, the role of small color classes and the planar deletion number.
