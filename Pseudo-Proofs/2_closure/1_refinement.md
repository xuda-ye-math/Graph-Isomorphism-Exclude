---
namespace: 2_closure/1_refinement
imports:
  - ../1_groups/1_actions.md
---

# Color refinement and small classes

For a vertex in a singleton class, an image of the class determines an image of the vertex. It need not determine the images of all its neighbors. We separate the computation of the partition from the computation of possible maps between its parts.

<a id="2_closure/1_refinement::def::closure"></a>`def::closure` << [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (Two refinement operations).**

Let $G$ be a graph with vertex colors and a color on each oriented edge. The two directions may have different colors. For $A\subseteq V(G)$ start by giving every vertex in $A$ its own name, recording the old color and distinguishing all these names from the colors outside $A$. Write $\gamma$ for the current vertex coloring and $\eta$ for the fixed arc colors.

1. A round of color refinement replaces $\gamma(v)$ by the pair consisting of $\gamma(v)$ and the multiplicities of the triples
   $$
       \big(\gamma(w),\eta(v,w),\eta(w,v)\big),\qquad w\in N_G(v).
   $$
   Continue until the partition stops changing.
2. A small split replaces each class of size between $2$ and $t$ by distinct singleton classes and retains all other classes.

Alternate these operations until both leave the partition unchanged. Let $\operatorname{cl}_t(G,A)$ denote the vertices in singleton classes of the final partition. For an ordinary uncolored graph take constant initial colors away from $A$ and constant arc colors. In this convention $A$ is a set of individual seeds, even when the allowed maps permute them.

---

<a id="2_closure/1_refinement::def::pairs"></a>`def::pairs` << [def::closure](#2_closure/1_refinement::def::closure)

**Definition (Closure for a pair coloring).**

Given a coloring $\chi$ of ordered pairs, use the complete graph on $V(G)$, with vertex color $\chi(v,v)$ and arc color
$$
                  \big(\mathbf 1_{\{v,w\}\in E(G)},\chi(v,w)\big)
                    \quad(v\ne w).
$$
Apply [closure](#2_closure/1_refinement::def::closure) to this graph and write $\operatorname{cl}_t(G,\chi,A)$. This is the pair convention of [Neuen](../references.md#references::ref::Neuen). The distinct-pair counts include nonedges. Later we use a bound on component boundaries only for ordinary closure in the original graph.

---

<a id="2_closure/1_refinement::lem::stable"></a>`lem::stable` << [def::closure](#2_closure/1_refinement::def::closure), [def::pairs](#2_closure/1_refinement::def::pairs)

**Lemma (Least stable refinement).**

The final partition is the coarsest refinement of the initial partition stable under both operations. Both closures are equivariant under isomorphisms, increasing in the seed set and in $t$, and idempotent in the seed set. They are computable in polynomial time.

**Proof.**

Let $\mathcal P$ refine $\mathcal Q$. Equal refined signatures in $\mathcal P$ imply equal refined signatures in $\mathcal Q$ by summing the counts of finer classes. A part of $\mathcal P$ inside a part of size at most $t$ has size at most $t$. Consequently each operation is increasing in refinement order, and increasing $t$ can only refine the output of a small split.

Both operations refine their input. Any common stable refinement of the initial partition continues to refine every intermediate partition, by induction. An execution terminating at a common fixed point therefore gives the asserted coarsest partition. In particular an extra nonchanging refinement round before a split has no effect. At most $|V(G)|$ proper changes occur, and recording counts by short class indices costs polynomial time. The rules depend only on the input relations and the seeds, giving equivariance of the partitions.

Adding seeds refines the starting partition, and increasing $t$ preserves the comparison at every round. For idempotence let $D$ be the set of final singletons. The final partition refines the initial one with all of $D$ individualized and is stable. The run from $D$ therefore ends at the same partition, by monotonicity in the other direction. In particular
$$
                  A\subseteq B\subseteq D
        \quad\Longrightarrow\quad
                  \operatorname{cl}_t(G,B)=D
$$
for ordinary closure, and the same implication holds with a fixed pair coloring. $\blacksquare$
