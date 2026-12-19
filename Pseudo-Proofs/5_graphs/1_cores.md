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

# The last expansion of a core

A small old boundary is cheap to move. A set of many new vertices can also be cheap if one vertex of it controls the others by refinement. The useful feature is that only the last expansion of a core needs a choice of images.

<a id="5_graphs/1_cores::def::diagonal"></a>`def::diagonal` << [2_closure/1_refinement::def::pairs](../2_closure/1_refinement.md#2_closure/1_refinement::def::pairs), [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece)

**Definition (A pair coloring of a connected remainder).**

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

**Definition (A checked rule for growing cores).**

Take $1\le b\le t$, $t\ge5$, and a positive integer $\kappa$. Use the same selection rule for both input trees. It must choose a diagonal class $X$ invariantly in each remainder $W$ where called, or report failure. It must exhibit a tuple $\mathbf a$ of at most $\kappa$ distinct vertices of $W$ such that
$$
                  X\subseteq\operatorname{cl}_t(W,\chi_W,\{\mathbf a\}),
$$
where $\{\mathbf a\}$ denotes the set of entries. The tuple itself need not be invariant. Its only role in constructing the tree is to certify the inclusion. It may be chosen anew in a comparison.

Starting at a piece $(G,S)$ use the following rule, forgetting all colors and boundary bits except for the choice of the initial seeds.

1. Put $D=\operatorname{cl}_t(G,S)$ in the uncolored graph.
2. While $|D|\le b$ and $G-D$ has exactly one component, take $W=G-D$ and select $X$ by the stated rule. If it fails, abandon this parameter choice. Replace $D$ by the ordinary closure $\operatorname{cl}_t(G,D\cup X)$ in the whole piece.
3. At termination check $D\ne\varnothing$. For every remaining component $Z$ check $|U_Z|\le b$ and $|Z\cup U_Z|<|V(G)|$. Recurse on precisely the children in [piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece). If any check fails, abandon the parameter choice on both inputs. Such a failure makes no isomorphism decision.

---

<a id="5_graphs/1_cores::lem::invariant"></a>`lem::invariant` << [def::rule](#5_graphs/1_cores::def::rule), [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece)

**Lemma (Invariance and termination).**

Whenever the construction succeeds the cores and children are equivariant under marked isomorphisms. Each core contains the old boundary, is nonempty and is an ordinary closure. The number of expansions per piece is at most its size.

**Proof.**

By [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable) the first $D$ is invariant. If the test for another expansion holds, isomorphisms map the entire remaining connected graph to its counterpart. The selection rule carries $X$ to its counterpart, so the next ordinary closure is invariant as well. This does not use a preferred witness tuple. Each expansion adds at least one new vertex and retains all earlier vertices.

If the initial $D$ is empty, the piece is nonempty and connected, so the loop must attempt an expansion. At termination with at least two outside components, each child omits another component. With one outside component the loop has stopped at $|D|\ge b+1$, and $|U_Z|\le b$ then forces strict decrease. Each child is connected since every member of $U_Z$ has a neighbor in the connected interior. The last operation producing $D$ is always ordinary closure. $\blacksquare$

---

<a id="5_graphs/1_cores::prop::trials"></a>`prop::trials` << [def::rule](#5_graphs/1_cores::def::rule), [4_pieces/2_pasting::def::trial](../4_pieces/2_pasting.md#4_pieces/2_pasting::def::trial), [2_closure/2_action::def::names](../2_closure/2_action.md#2_closure/2_action::def::names), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Only the last tuple needs images).**

On successful trees, given the expansion records, there is a covering list of at most $(n+2)^\kappa$ trials for each pair. It can be computed in $2^{O(r_t^2+\kappa\log(n+2))}(n+2)^{O(1)}$ bit operations. If no expansion occurred, at most one trial is needed.

**Proof.**

First compare invariant data such as the number of expansions, their sizes, and the selected diagonal colors. A discrepancy is incompatible with a marked isomorphism by [invariant](#5_graphs/1_cores::lem::invariant). In particular we may assume the two sides end in corresponding stages. No equality test between the chosen witness tuples is made.

1. **No expansion.** The old boundary is empty at a root and otherwise has at most $b$ vertices. Start from all bijections $S\to S'$. The source symmetric group belongs to $\widehat\Gamma_t$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). Use [closure](../2_closure/2_action.md#2_closure/2_action::thm::closure) in the ordinary uncolored pieces. Any genuine isomorphism is present on the initial seed and hence on the resulting core.

2. **The last expansion.** Write $D_0$ for the core just before it, $W=G-D_0$ and $X$ for the selected class. Use primed names on the other side. Choose one witnessing tuple $\mathbf a$ in $W$ and try every ordered tuple of the same length with distinct entries in $W'$. For each, start [closure](../2_closure/2_action.md#2_closure/2_action::thm::closure) on the two pair-colored remainders with the unique specified seed map. Discard a rejection or a target singleton set that misses any vertex of $X'$.

   The two singleton sets contain $X$ and $X'$ respectively. Restrict the resulting candidate to send $X$ onto $X'$ by a two-color test using [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit). Only then project its generators and representative to $X$. This gives a candidate from $X$ to $X'$ with group in $\widehat\Gamma_t$. The projection need only cover genuine restrictions.

3. **Returning to the whole piece.** Take the product of this candidate with all maps $D_0\to D_0'$. The sets are disjoint from the selected classes and $|D_0|\le b\le t$. The product group is allowed by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). Use it as a seed family for [closure](../2_closure/2_action.md#2_closure/2_action::thm::closure) on the entire uncolored pieces. The resulting domain is exactly the final $D$, since the seed was $D_0\cup X$. Keep the returned candidate unless the procedure rejects.

A genuine map carries $D_0,W,X$ to their counterparts and carries the chosen tuple to one of those tried. For that tuple, both closure procedures keep its restrictions. All earlier expansions enter only through the small set $D_0$. We paid for one tuple of images in this comparison, regardless of the number of earlier expansions. All calls use polynomial-size domains and compressed groups and satisfy the claimed cost by [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting). $\blacksquare$
