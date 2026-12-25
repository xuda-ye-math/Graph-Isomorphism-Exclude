# Tau Ceti in the graph isomorphism proof

**The Tau Ceti contributors** · **GitHub** <https://github.com/TauCetiProject/TauCeti>  
[@tauceti-ai-for-science](https://github.com/tauceti-ai-for-science), [@sqrt-of-2](https://github.com/sqrt-of-2), [@kim-em](https://github.com/kim-em) · [contributors](https://github.com/TauCetiProject/TauCeti/graphs/contributors)

[Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) is an independent Lean mathematics library maintained by the Tau Ceti project. This directory contains the **1,941 original Lean modules** needed by this build, at revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. The [license](LICENSE) and [file checksums](UPSTREAM.sha256) accompany the sources.

## Where to start

- [The list of finite simple groups](TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean) defines the proposition `TauCeti.ClassificationStatement`. It does not prove the classification theorem.
- [The sporadic names](TauCeti/GroupTheory/SpecificGroups/CFSG/Index.lean) and [the presentations](TauCeti/GroupTheory/SpecificGroups/CFSG/Sporadic/Presentation.lean) give concrete groups for the 26 sporadic alternatives in [the graph isomorphism hypothesis](../Graph-Isomorphism/GITheory/FPT/Classification.lean). The other alternatives in `GI.CFSG` use the graph isomorphism project's own models.
- [The external solver](../GraphIsomorphismLog2/Workspace/Cited/Facts.lean) and [Maróti's theorem](../MarotiOrdersOfPrimitiveGroups/Maroti/Main.lean) also use this library. The [entry modules](../cfsg/TauCeti.txt) include dependencies of the supplied classification input.

The [global audit](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/9e749ecf3ff5f4bfbb83c4759cb27442e3762acf/Lean/Verification/GlobalAudit.lean) spells out the classification assumption. The graph isomorphism theorem remains conditional on `GI.CFSG`. Compiling these files does not discharge it.

These files have the same relative paths as upstream. For example, `TauCeti.GroupTheory.SpecificGroups.CFSG.Classification` is the module in `TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean`. Run `sha256sum --quiet -c UPSTREAM.sha256` in this directory to compare the local files with the pinned inventory.
