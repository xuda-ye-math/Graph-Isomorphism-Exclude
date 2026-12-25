---
namespace: 4_pieces/3_trees
imports:
  - 1_boundaries.md
  - 2_pasting.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../3_labels/1_rows.md
---

# A tree computed before any comparisons

The dependence on the group parameter is paid per comparison. It would have a different effect if every core trial generated a new recursive comparison. We use an invariant rule to determine all the pieces before trying any maps.

<a id="4_pieces/3_trees::def::decomposition"></a>`def::decomposition` << [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [4_pieces/2_pasting::def::trial](2_pasting.md#4_pieces/2_pasting::def::trial), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (Admissible decompositions).**

Fix $b\ge0$, $t\ge5$ and $\alpha\ge0$. For the two input graphs on at most $n$ vertices each, suppose the following data are available.

1. Each connected component has a tree of pieces as in [piece](1_boundaries.md#4_pieces/1_boundaries::def::piece). The rule for the core is invariant under marked isomorphisms, including those between pieces of different trees. Every core meets the interior and all child boundaries have size at most $b$.
2. Each pair of pieces, including a piece with itself, admits a covering list as in [trial](2_pasting.md#4_pieces/2_pasting::def::trial) of size at most $2^{O(\alpha)}(n+2)^{O(1)}$. Each trial uses compressed permutations on the core. Constructing the trees and the lists takes at most $2^{O(\alpha+r_t^2)}(n+2)^{O(1)}$ time in total, or per pair for the lists.

Write $m$ for the largest number of distinct boundary rows in any single batch at a boundary, zero if there are none. It is a size parameter of the instances produced in [lists](1_boundaries.md#4_pieces/1_boundaries::prop::lists) and need not be known in advance.

---

<a id="4_pieces/3_trees::lem::count"></a>`lem::count` << [def::decomposition](#4_pieces/3_trees::def::decomposition), [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (A linear bound on the number of pieces).**

Each input has at most $n$ pieces. The combined pool gives at most $4n^2$ ordered comparisons, scheduled independently of the core trials. Their complete answers have polynomial total length in $n+2$.

**Proof.**

At a piece $(G,S)$ with core $D$, partition its interior as
$$
             V(G)\setminus S=(D\setminus S)\ \sqcup\
                    \bigsqcup_{Z\text{ component of }G-D} Z .
$$
The first part is nonempty. The remaining parts are exactly the child interiors, each strictly smaller than the parent interior. Iterating from the roots partitions the input vertices into the sets $D\setminus S$, one per piece. Repeated occurrences of boundary vertices make no contribution. The same bound holds in a partial forest by counting the unprocessed interiors at the frontier in place of their partitions.

Compare all ordered pairs by increasing maximum of the two interior sizes, computing self comparisons first at each size. Reject unequal interior sizes or unequal boundary sizes immediately. For any remaining comparison all the children on either side have smaller interiors, so their self groups and all their mutual comparisons are available. This gives their types and a common reference for each type within the earlier pool. A child may have the same underlying graph as its parent when a single component touches the whole core. Its larger boundary still makes its interior smaller.

Each answer is an empty flag or one witness with group generators on at most $n$ vertices, compressed by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). Copies of original induced graphs, boundaries and these answers therefore have polynomial total size. The trial lists and their auxiliary records need not be passed to the next level. $\blacksquare$

---

<a id="4_pieces/3_trees::thm::pasting"></a>`thm::pasting` << [def::decomposition](#4_pieces/3_trees::def::decomposition), [3_labels/1_rows::def::row](../3_labels/1_rows.md#3_labels/1_rows::def::row), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Theorem (Complete transport from invariant pieces).**

Suppose the decompositions are admissible and each required boundary list comparison can be performed with cost $F(b)N^{O(1)}$. Here $F(b)$ bounds the parameter factor uniformly over all boundary sizes at most $b$. We can find both automorphism groups and either reject isomorphism or give the full isomorphism coset in
$$
             \bigl(F(b)+2^{O(\alpha)}(\mathfrak q_t\mathfrak q_b)^{O(1)}\bigr)(n+2)^{O(1)}
$$
deterministic bit operations. For $\alpha=0$ and $b\le t$ the second term in parentheses is $\mathfrak q_t^{O(1)}$. The preliminary list algorithms allow $F(b)=2^{O(b+1)}$. With the batch size bounded by $m$ throughout the calculation, one can sharpen this to
$$
                        F(b)=2^{O(r_b^2+\min\{b,r_m^2\})}.
$$

**Proof.**

Use the schedule of [count](#4_pieces/3_trees::lem::count). For each pair apply [lists](1_boundaries.md#4_pieces/1_boundaries::prop::lists) to all equal-size boundary pairs, once for that comparison. On a boundary of size $s$ use the local parameter $\max(5,s)$ in the list comparison. Its input consists of the stored child answers and the induced rows, so $N\le(n+2)^{O(1)}$ independently of $t$. There are only polynomially many pairs, giving $F(b)(n+2)^{O(1)}$ time in all. The stated choice of $F(b)$ follows from [list](../3_labels/1_rows.md#3_labels/1_rows::cor::list), since every label orbit has size at most the boundary size. Only the compressed answers are needed after the list computations.

For each trial perform [align](2_pasting.md#4_pieces/2_pasting::lem::align) and [table](2_pasting.md#4_pieces/2_pasting::lem::table). All explicit group calls now have parameter at most $\max(5,t,b)$ on records of polynomial length in $n+2$. Charging the group parameter by value is absorbed in $(\mathfrak q_t\mathfrak q_b)^{O(1)}$. Recover the complete self groups and the witnesses by [recover](2_pasting.md#4_pieces/2_pasting::prop::recover).

A leaf has no boundary rows from children and the table there is vacuous. Induction on the maximum interior size proves correctness at all pieces. The time bound follows by multiplying the per-trial cost by the number of trials and summing over the polynomial pool. The list comparisons are made once per piece pair, outside the loop over trials. No trial is passed to a child, and the merged image is never used as a trial group.

Finally compare the multisets of types of connected components. Equal multiplicities yield a witness by pairing components and using the stored isomorphisms. For each input take the component automorphisms and exchanges of identical components, using any stored isomorphism and its inverse. These generate the full group since they realize every allowed permutation of components and generate the kernel on components. The same calculation gives the two groups independently if the multisets differ. For an empty graph take the trivial group on the empty set. This last work is polynomial. $\blacksquare$
