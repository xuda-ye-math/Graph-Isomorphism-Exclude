# External libraries for graph isomorphism

This table lists the external libraries used in the Lean proof of graph isomorphism with an excluded topological minor. It identifies the authors of each formalization, links to the original GitHub repository, and explains where the proof uses their work. Follow a library name to find the local sources, the exact upstream revision, the license, and any changes made for this project.

**AxiomMath** proves the classification of finite simple groups using **Tau Ceti**’s indexed list. The [family comparisons](Graph-Isomorphism/Equivalence/Families.lean#L67-L68) transport this result to the precise [`GI.CFSG`](Graph-Isomorphism/GITheory/FPT/Classification.lean#L24) statement that the graph proof takes as input. Tau Ceti also supplies the 26 sporadic presentations. The string isomorphism solver and the proof of Maróti’s bound use AxiomMath results independently.

| Library and local source | Authors and contributors | GitHub repository | Role |
|---|---|---|---|
| [Graph Isomorphism](Graph-Isomorphism/) | **Xuda Ye, Deming Chu and Guang Lin** | <https://github.com/xuda-ye-math/Graph-Isomorphism> | Bit RAM, codecs, transport and classification bridge |
| [CFSG and Certificates](cfsg/) | **AxiomMath** · [Dean Cureton, Vasily Ilin, Bhavik Mehta, Niels Voss and collaborators](https://cfsg.axiommath.ai/) | <https://github.com/AxiomMath/CFSG> | Finite group results supplied as external inputs |
| [Tau Ceti](tau-ceti/) | [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/graphs/contributors) | <https://github.com/TauCetiProject/TauCeti> | Group models and sporadic presentations |
| [GraphIso](graph-iso-lean/) | [Troy Lee](https://github.com/troyjlee/graph-iso-lean/graphs/contributors) | <https://github.com/troyjlee/graph-iso-lean> | Permutation group algorithms and machine simulation |
| [GraphIsomorphismLog2](GraphIsomorphismLog2/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismLog2/graphs/contributors) · [algorithm with MohammadTaghi Hajiaghayi](https://arxiv.org/abs/2611.01399) | <https://github.com/mahdi-jfri/GraphIsomorphismLog2> | String isomorphism algorithm and its running time |
| [Maróti](MarotiOrdersOfPrimitiveGroups/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/graphs/contributors) · [theorem by Attila Maróti](https://doi.org/10.1016/S0021-8693(02)00646-4) | <https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups> | Primitive group order bound |
| [Mathlib and its dependencies](../lake-manifest.json) | [Lean community](https://github.com/leanprover-community/mathlib4/graphs/contributors) | <https://github.com/leanprover-community/mathlib4> | Only Mathlib may use its compiled cache in a clean verification. All eight prerequisites have local sources. |

## Development and verification

The pinned [GI implementation](Graph-Isomorphism/README.md) is a local Lake dependency. Its transitive dependencies appear once in this directory. In development we reuse matching compiled modules from the upstream GI build. These are excluded from Git and do not count as a clean verification of this project.

The [AxiomMath import map](cfsg/Imports.md) links every directly imported interface to the original source and its callers. The [inventory](cfsg/Inputs.md) identifies the two separately supplied namespaces. Their compiled inputs are distinct from the files rebuilt here. The conditional theorem keeps the classification hypothesis explicit. The separate [application](Graph-Isomorphism/Equivalence/Classification.lean) proves that hypothesis using the certified input.
