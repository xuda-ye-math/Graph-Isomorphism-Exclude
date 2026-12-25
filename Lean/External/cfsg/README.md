# AxiomMath · Classification input

**GitHub repository** <https://github.com/AxiomMath/CFSG>  
**Project and research credits** <https://cfsg.axiommath.ai/>

The [AxiomMath project](https://cfsg.axiommath.ai/) credits Dean Cureton, Vasily Ilin, Bhavik Mehta and Niels Voss as core contributors and lists the full team in its citation.

[Direct import map](Imports.md) · [Supplied input inventory](Inputs.md) · [License](LICENSE) · [Checksums](UPSTREAM.sha256)

This directory preserves 159 CFSG modules and 7 certificate modules imported directly by 68 files in the graph build. Two modules in the supplemental build use interfaces already in that set. These are the original upstream files, with their theorem statements and proofs intact. Their further imports belong to the supplied input. The local package declares no compilation target for them.

The [graph theorem](../Graph-Isomorphism/Integration/LogSquared/Main.lean#L30) takes [`GI.CFSG`](../Graph-Isomorphism/GITheory/FPT/Classification.lean#L24) as an explicit hypothesis. [Equivalence.Classification](../Graph-Isomorphism/Equivalence/Classification.lean#L19-L24) invokes [AxiomMath’s certified theorem](CFSG/Certified/Classification.lean#L4615-L4617) and uses the [family comparisons](../Graph-Isomorphism/Equivalence/Families.lean#L67-L68) to prove that exact hypothesis. [Equivalence.Main](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/9e749ecf3ff5f4bfbb83c4759cb27442e3762acf/Lean/Equivalence/Main.lean#L25-L34) applies the graph theorem to this proof.

The [external solver](../GraphIsomorphismLog2/Workspace/Cited/Facts.lean) also imports results from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356). This build accepts two supplied namespaces, CFSG (48,958 modules) and Certificates (11,824 modules). It does not recompile them or count them as locally proved. Their joint SHA-256 inventory is `dbe98ac18bfe3dc2e9dca842316bd5171132b6702659ddd7004f639af1f57cd1`.

[TauCeti.txt](TauCeti.txt) lists the 144 entry modules needed to prepare the input dependencies. Their [source tree](../tau-ceti/) is part of this repository.
