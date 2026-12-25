---
namespace: 5_graphs/3_consequences
imports:
  - 2_exclusion.md
  - 1_cores.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/6_records.md
  - ../4_pieces/3_trees.md
---

# Consequences for structural parameters

The graph algorithm needs neither an embedding in a surface nor a tree decomposition. These structures serve to bound the order of a clique whose subdivision cannot occur. The same procedure can be run without knowing the obstruction in advance.

<a id="5_graphs/3_consequences::def::parameters"></a>`def::parameters` << [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (Obstructions and widths).**

A graph contains $F$ as a topological subgraph if it contains a subdivision of $F$. It contains $F$ as a minor if some subgraph contracts to $F$. We use the following parameters.

- A tree decomposition assigns a bag of vertices to each node of a tree. Each vertex occurs on a nonempty connected set of nodes and the endpoints of each edge occur together. The width is the maximum bag size minus one. Treewidth is the minimum width. Pathwidth requires the tree to be a path. Tree-depth is the least height, counted in vertices, of a rooted forest on the vertices in which the two ends of every edge are comparable by ancestry.
- The Euler genus of a connected closed surface is two minus its Euler characteristic. An embedding has neither crossings nor intersections of edge interiors with vertices.
- A vertex cover meets every edge. Removing a feedback vertex set leaves a forest. A block is a maximal 2-connected subgraph, a bridge with its ends, or an isolated vertex. Here 2-connectivity requires at least three vertices and connectivity after deletion of any one vertex.
- The planar deletion number is the least number of vertices whose removal leaves a planar graph.

---

<a id="5_graphs/3_consequences::lem::unknown"></a>`lem::unknown` << [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion), [5_graphs/1_cores::def::rule](1_cores.md#5_graphs/1_cores::def::rule), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (The cost of a search without an obstruction parameter).**

The same run of [exclusion](2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) respects the cost bound for every common excluded order. After the search there are at most $4n^2$ ordered comparisons of boundary lists and $4n^3$ entries across all boundary tables.

**Proof.**

The search of [uniform](2_exclusion.md#5_graphs/2_exclusion::lem::uniform) depends only on the two input graphs. For each applicable $h$ the same successful pair satisfies $b=O(h)$ and $t=O(h^5)$. The checks of [rule](1_cores.md#5_graphs/1_cores::def::rule) and [invariant](1_cores.md#5_graphs/1_cores::lem::invariant) justify the chosen trees even at a threshold below the structural guarantee. Thus the algorithm requires no test for the forbidden subdivision.

Use the order of [count](../4_pieces/3_trees.md#4_pieces/3_trees::lem::count). There are at most $2n$ pieces over both inputs, including the roots. Index each list by its parent piece and an occurring boundary there. There are at most $2n$ such lists, since each contains a row from at least one child and each child contributes to just one list. Compare each ordered pair of lists at most once, giving at most $4n^2$ comparisons.

An entry of a boundary table corresponds to an ordered pair of lists. The representative maps the second boundary name bijectively to a target name, so for a fixed trial different entries use different pairs. By [trials](1_cores.md#5_graphs/1_cores::prop::trials) each piece pair has at most $n$ trials because the source witness belongs to $X$ and its image lies in $X^{\prime}$. Thus all boundary tables together have at most $4n^3$ entries.

In [pasting](../4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting) we have $r_t=O(r_h)$ and $r_b=O(r_h)$. The preliminary list comparison has parameter exponent $O(b+1)$ and strict descent has exponent $O(r_b^2)$. This proves the two bounds for a single search schedule. $\blacksquare$

---

<a id="5_graphs/3_consequences::cor::structural"></a>`cor::structural` << [def::parameters](#5_graphs/3_consequences::def::parameters), [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (Explicit choices of an excluded order).**

Use common bounds on the two graphs, increasing any displayed order below three to three. Each row supplies a valid choice in both estimates of [exclusion](2_exclusion.md#5_graphs/2_exclusion::thm::exclusion).

For the last column take $n\ge2$ to be the larger graph order. If each listed quantity is at most $2^{O(\sqrt{\log n})}$, the algorithm runs in polynomial time. Indeed, the displayed order is bounded by the same expression because a fixed sum and a fixed additive constant preserve this range. Thus $\log^2(h+2)=O(\log n)$ in the strict descent bound.

| Hypothesis on each graph | Excluded order $h$ | At most $2^{O(\sqrt{\log n})}$ |
| --- | --- | --- |
| Maximum degree at most $d$ | $d+2$ | $d$ |
| At most $k$ vertices of degree greater than $d$ | $\max(k+1,d+2)$ | $k,d$ |
| Treewidth at most $w$ | $w+2$ | $w$ |
| Pathwidth or tree-depth at most $p$ | $p+2$ | $p$ |
| Vertex cover of size at most $k$ | $k+2$ | $k$ |
| Feedback vertex set of size at most $k$ | $k+3$ | $k$ |
| Euler genus at most $g$ | $5+\lceil\sqrt{6g}\rceil$ | $\sqrt{g}$ |
| Planar deletion number at most $k$ | $k+5$ | $k$ |
| Deleting at most $k$ vertices leaves maximum degree at most $d$ | $k+d+2$ | $k,d$ |
| Excludes $K_{3,s}$ as a minor | $s+3$ | $s$ |
| Excludes an $a$-vertex graph as a topological subgraph or as a minor | $a$ | $a$ |
| Every block excludes a subdivision of $K_u$, where $u\ge3$ | $u$ | $u$ |
| A set of at most $k$ vertices meets every subdivision of $K_u$ | $k+u$ | $k,u$ |
| Uncolored graphs whose complements satisfy an earlier row | Use that row on both complements | Use its conditions |

**Proof.**

- **Forbidden graphs.** A subdivision of $K_a$ contains a subdivision of any specified graph of order $a$ by keeping the paths for its edges. Keep the branches even for isolated vertices. Contract each retained path to a single edge for the minor assertion. In particular $K_{3,s}$ has $s+3$ vertices. The two graphs may exclude different graphs of the same order.
- **Degree.** Each branch vertex has degree at least $h-1$. For $h\ge d+2$ a subdivision would need $h$ vertices of degree greater than $d$. This is impossible in either degree row.
- **Treewidth.** Contracting an edge in a tree decomposition replaces its two endpoints by one vertex. The two subtrees meet in a bag, so their union is connected and no bag grows. Deletions cannot increase the width either. For a clique the vertex subtrees meet pairwise and hence all meet. To see this, root the tree and choose the deepest among their vertices closest to the root. Each other subtree contains that vertex on the path from its own closest vertex to an intersection with the chosen subtree. Hence $K_h$ requires width at least $h-1$.
- **Related widths.** A path is a tree. In a rooted forest of height $p$, use the chain of ancestors including each vertex as its bag and join the roots to an empty bag. Each edge has comparable ends, and the bags containing a vertex occupy its descendant subtree. This gives width at most $p$ also for the empty graph. For a vertex cover use it as the central bag and attach one enlarged copy for each outside vertex, adding just that vertex. All edges are covered and the width is at most the size of the cover.
- **Surfaces.** Suppressing the internal vertices of the paths in an embedding would embed $K_h$. For a simple complete graph with $h\ge3$ the Euler inequality gives $\binom h2\le3h-6+3g$. Indeed, thicken the embedded graph and cap boundary circles to obtain a cellular embedding of no greater Euler genus. Every face has length at least three and the sum of their lengths is twice the edge count. The Euler formula gives the inequality, or $(h-3)(h-4)\le6g$, contradicted by the stated choice.
- **Deletion.** A set meets every subdivision of $K_u$ exactly when its deletion leaves no such subdivision. In a subdivision with $k+u$ branches, discard every deleted branch. For a deleted interior vertex discard one endpoint of its unique path if both endpoints remain. At most $k$ branches are lost. All paths between surviving branches are intact, giving a subdivision of $K_u$. In a clique minor at most $k$ disjoint connected branch sets can meet the deletion set. The rest still give a clique minor.
- **Special deletion sets.** A forest excludes a subdivision of $K_3$. A planar graph excludes even a $K_5$ minor, since contractions preserve planarity and the Euler inequality excludes a planar $K_5$. For the degree row after deletion take $u=d+2$, measuring the degree in the remaining graph only.
- **Blocks.** A subdivision of $K_u$ with $u\ge3$ is 2-connected. Removing a branch leaves paths attached to the connected subdivision on the remaining branches. Removing an interior vertex leaves the two ends joined through a third branch. Thus the entire subdivision would lie in a single block.
- **Complements.** A bijection preserves adjacency in both directions exactly when it preserves nonadjacency of distinct vertices in both directions. Complementing both graphs preserves the full isomorphism set and both automorphism groups. If needed interleave the direct and complement computations and use the first completed answer. Both always terminate correctly.

Apply [unknown](#5_graphs/3_consequences::lem::unknown) if the parameter or the structural witness is absent. In particular the algorithm for planar deletion needs no given deletion set. These comparisons use the parameter conventions of [NeuenSurvey](../references.md#references::ref::NeuenSurvey). $\blacksquare$

---

<a id="5_graphs/3_consequences::cor::window"></a>`cor::window` << [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (The polynomial range).**

Take $n$ to be the larger graph order. The preliminary algorithm is polynomial if $h=O(\log(n+2))$. The algorithm using strict descent is polynomial throughout
$$
                          h\le2^{O(\sqrt{\log(n+2)})}.
$$
Every sum of a fixed number of quantities in this second range, or such a sum plus a constant, stays in that range. For unrestricted graphs the choice $h=\max(3,n+1)$ gives $(n+2)^{O(\log(n+2))}$.

**Proof.**

In the first range $h+1=O(\log(n+2))$. In the second, $\log^2(h+2)=O(\log(n+2))$. Substitution in [exclusion](2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) proves both claims.

A sum of a fixed number of nonnegative terms is bounded by their maximum times that number. Thus [structural](#5_graphs/3_consequences::cor::structural) applies as soon as each term contributing to the excluded order is in the range, using $\sqrt g$ for the surface row. The exponent on $n+2$ may depend on the implicit constant in the range.

Subpolynomial growth alone does not suffice for this substitution, as $h=\lceil 2^{(\log n)^{2/3}}\rceil$ shows. For unrestricted inputs there are too few vertices to serve as branches of the stated clique. This last substitution gives no strict improvement for unrestricted graph isomorphism. $\blacksquare$

---

<a id="5_graphs/3_consequences::cor::incidence"></a>`cor::incidence` << [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (Hypergraph isomorphism by incidence rows).**

Let each input have at most $n$ vertices numbered consecutively from zero and at most $m$ explicitly listed hyperedge occurrences, each given as a subset of the vertices. Empty and repeated edges are allowed. A vertex bijection must carry the edge multiset onto the other one. Under unrestricted vertex bijections we can return both vertex automorphism groups by generators and a witness or an empty answer in
$$
                   (n+2)^{O(\log(n+2))}(m+1)^{O(1)}
$$
bit operations.

**Proof.**

For an input with vertex set $[v]$ take $J=S_v$ and $t=\max(5,v)$. Then $J\in\widehat\Gamma_t$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). Write one incidence row for each distinct edge $E$ and let $c(E)$ be its positive multiplicity. With a common binary width on the two sides, encode the row as
$$
                   E\ \cup\ \{v+i:\text{bit } i\text{ of }c(E)\text{ is one}\},
$$
where the least significant bit has index zero. The group moves the first $v$ positions and fixes all the others. Equality of the transported sets of rows is therefore equivalent to equality of the edge multisets. An empty edge has a nonempty multiplicity code, while an empty list gives no rows.

Use [lists](../1_groups/6_records.md#1_groups/6_records::cor::lists) to compare each input with itself and obtain both vertex automorphism groups. If the vertex counts differ, report nonisomorphism. Otherwise compare the two inputs on the common vertex set, returning a witness from the resulting coset or reporting that it is empty. This includes $v=0$.

The input to each comparison has size $N\le((n+2)(m+1))^{O(1)}$. The fixed positions do not enlarge $t$, so $(\mathfrak q_t N)^{O(1)}$ gives the claimed bound. $\blacksquare$

---

<a id="5_graphs/3_consequences::rem::scope"></a>`rem::scope` << [def::parameters](#5_graphs/3_consequences::def::parameters), [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion)

**Remark (The scope of subdivision exclusion).**

A fixed excluded subdivision permits both large degrees and arbitrarily large clique minors. For $q\ge5$ replace each vertex of $K_q$ by a tree of maximum degree three with $q-1$ leaves. Use a different leaf for each incident edge. The resulting graph has minimum degree two, maximum degree three and a $K_q$ minor. Replace each edge by $q$ paths of length two with fresh, distinct interior vertices. Retaining one path per edge and contracting shows that the minor persists. Every old vertex now has degree at least $2q$.

In a subdivision of $K_5$ each branch would be an old vertex. The four paths from a branch must have four distinct first old vertices after it. Otherwise two paths share an interior point, a path passes through a different branch or two paths end at the same branch. Only three first old vertices are available. Thus $h=5$ works for this family.

A small edge count alone gives no such reduction to a fixed excluded order. Starting with any graph, subdivide every edge once and add three private leaves at each original vertex. The result is bipartite and every nonempty subgraph has a vertex of degree at most two. With $v$ vertices and $e$ edges initially, the new graph has $4v+e$ vertices and $3v+2e$ edges. The vertices of degree at least three recover the original vertices and the two neighbors of each degree-two vertex recover an original edge. Every original isomorphism extends and every isomorphism of the new graphs restricts to one of the originals.
