---
namespace: 5_graphs/1_cores
imports:
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../2_closure/1_refinement.md
  - ../2_closure/2_action.md
  - ../4_pieces/1_boundaries.md
  - ../4_pieces/2_pasting.md
  - ../4_pieces/3_trees.md
---

# One core expansion per piece

The interior is connected before we choose any new seeds. We can use this connectivity immediately. A single selected class removes at least one vertex from the interior, even if the next piece retains every vertex of the graph.

<a id="5_graphs/1_cores::def::diagonal"></a>`def::diagonal` << [2_closure/1_refinement::def::pairs](../2_closure/1_refinement.md#2_closure/1_refinement::def::pairs), [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece)

**Definition (A pair coloring of the interior).**

For a nonempty connected uncolored graph $W$, run three-dimensional Weisfeiler–Leman refinement in the convention of [Neuen](../references.md#references::ref::Neuen). The initial color of a triple records equalities and adjacencies. Given the current color $\xi$, retain the old color of $(u,v,w)$ and add the multiset of triples
$$
              \big(\xi(a,v,w),\xi(u,a,w),\xi(u,v,a)\big),
                         \qquad a\in V(W).
$$
The same $a$ is used in all three entries. Sort signatures and assign consecutive indices in lexicographic order. At the first stable partition use its colors $\xi_\infty$ to form
$$
                     \chi_W(v,w)=\xi_\infty(v,w,w).
$$
A diagonal class is a nonempty set of all $v$ with the same $\chi_W(v,v)$. Their order by color is preserved by isomorphisms. There are at most $|V(W)|^3$ proper refinements, with polynomial work per round.

---

<a id="5_graphs/1_cores::def::rule"></a>`def::rule` << [def::diagonal](#5_graphs/1_cores::def::diagonal), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure), [2_closure/1_refinement::def::pairs](../2_closure/1_refinement.md#2_closure/1_refinement::def::pairs), [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece), [4_pieces/3_trees::def::decomposition](../4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition)

**Definition (A checked rule with one expansion).**

Fix $1\le b\le t$, $t\ge5$ and a positive integer $\kappa$. At every piece $(G,S)$ use the same rule on both inputs, ignoring the original colors for this construction.

1. In the connected graph $W=G-S$ choose a diagonal class $X$ invariantly or report failure. Exhibit an ordered tuple $\mathbf a$ of at most $\kappa$ distinct vertices of $W$ with
   $$
                  X\subseteq\operatorname{cl}_t(W,\chi_W,\{\mathbf a\}).
   $$
   Here $\{\mathbf a\}$ denotes the set of entries. Only the class must be invariant. The tuple certifies the inclusion.
2. Take one ordinary closure in the whole piece,
   $$
                      D=\operatorname{cl}_t(G,S\cup X).
   $$
   For each component $Z$ of $G-D$ check $|U_Z|\le b$. Recurse on the children in [piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece).

A failure anywhere discards this parameter choice for both inputs and makes no isomorphism decision. A root has $S=\varnothing$. The check at the parent gives $|S|\le b$ everywhere else.

---

<a id="5_graphs/1_cores::lem::invariant"></a>`lem::invariant` << [def::rule](#5_graphs/1_cores::def::rule), [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece)

**Lemma (Invariance and termination).**

On success this rule produces invariant cores and child families, with at most $n$ pieces per input. The same size bound holds up to the first failure.

**Proof.**

A marked isomorphism carries $W$ to the other interior and preserves the pair coloring and the selection of $X$. By [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable) it carries the ordinary closure of $S\cup X$ to its counterpart, hence also the components and their boundaries. The ordinary seed set depends only on $S$ and $X$, even when the tuple uses vertices outside $X$.

Since $\varnothing\ne X\subseteq D\setminus S$, the interior partition in [count](../4_pieces/3_trees.md#4_pieces/3_trees::lem::count) applies at every expanded piece. Every child has a nonempty connected interior by construction. This proves termination and the size bound, including a frontier at which selection or a boundary check fails. $\blacksquare$

---

<a id="5_graphs/1_cores::prop::trials"></a>`prop::trials` << [def::rule](#5_graphs/1_cores::def::rule), [4_pieces/2_pasting::def::trial](../4_pieces/2_pasting.md#4_pieces/2_pasting::def::trial), [2_closure/2_action::def::names](../2_closure/2_action.md#2_closure/2_action::def::names), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Trials from one witness).**

Given two pieces from successful trees with their recorded classes and witnesses, a covering list of at most $(n+2)^\kappa$ trials is computable in $2^{O(r_t^2+\kappa\log(n+2))}(n+2)^{O(1)}$ bit operations. If a single vertex of $X$ is a witness, at most $|X'|\le n$ trials suffice, where primes denote the target data.

**Proof.**

Check the sizes of the boundaries, interiors, selected classes and cores. A discrepancy precludes a marked isomorphism by [invariant](#5_graphs/1_cores::lem::invariant). No comparison of the two recorded witness tuples is needed.

1. **On the interior.** Fix a source witness $\mathbf a$ in $W$. Try every ordered image of the same length with distinct entries in $W'$. For a single witness $v\in X$ it suffices to try $v'\in X'$. For each image run [closure](../2_closure/2_action.md#2_closure/2_action::thm::closure) on the pair-colored interiors with the unique seed map specified by the two tuples. Discard a rejection or a target closure missing any vertex of $X'$.

2. **On the selected class.** The two singleton sets now contain $X$ and $X'$. Impose $X\mapsto X'$ by a two-color test using [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit). Only after this test restrict the surviving generators and representative to $X$. The projected group lies in $\widehat\Gamma_t$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections).

3. **On the whole piece.** Take the product with all bijections $S\to S'$. The domains $S,X$ are disjoint and $|S|\le b\le t$, so the product group is still in $\widehat\Gamma_t$. Use this family on $S\cup X$ to run [closure](../2_closure/2_action.md#2_closure/2_action::thm::closure) on the ordinary uncolored pieces. Its singleton sets are exactly $D,D'$. Keep each nonempty candidate.

Every genuine map carries the fixed witness to a tried tuple. For that tuple its restriction survives the two closures and the intermediate test. Projecting may forget the witness and admit extra maps. These are allowed by [trial](../4_pieces/2_pasting.md#4_pieces/2_pasting::def::trial). All calls act on polynomial-size domains with compressed groups, so [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting) gives the asserted cost. $\blacksquare$
