---
namespace: 3_labels/1_rows
imports:
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
---

# Several labeling cosets on one set

A component of a graph may have many maps to a reference copy. On its boundary only the coset of induced bijections matters. If many components have the same boundary, one boundary map must transport the entire list at once.

<a id="3_labels/1_rows::def::row"></a>`def::row` << [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (A row of labelings).**

Let $U$ have $b$ points. A row has a fixed color, a group $\Theta\le S_b$ on the labels, given by generators, and a bijection $x:\{1,\ldots,b\}\to U$. It represents the following set of maps from labels to points
$$
                 \Theta x=\{\theta x:\theta\in\Theta\}.
$$
For $f:U\to U'$ a bijection, its transport is $\Theta x f$. Equivalently the inverse maps form $x^{-1}\Theta$, a set of labelings of $U$. Compare two unordered lists of rows by a single $f$, returning the complete answer. Multiplicities may be supplied in binary. Lists with different ground sizes are incompatible. If $b\le1$, just check equality under the unique map.

---

<a id="3_labels/1_rows::lem::batches"></a>`lem::batches` << [def::row](#3_labels/1_rows::def::row), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Reduction to one actual subgroup).**

It suffices to solve sets of distinct rows with one fixed group $\Theta$ and one fixed color. The additional time to obtain the complete answer is $(\mathfrak q_b N)^{O(1)}$.

**Proof.**

If $C=\Theta x$ then
$$
             \{uv^{-1}:u,v\in C\}=\Theta .
$$
Transport on the right cancels from this expression. Hence equal transported rows have the same subgroup on the actual labels, even when the input uses different generating sets. Group by color and equality of this subgroup. Test subgroup equality by membership in both directions. Within a group, $\Theta x=\Theta y$ exactly when $xy^{-1}\in\Theta$. Coalesce equal rows by adding their multiplicities and discard zero totals. Treat the total as a further fixed color.

Any solution must carry each resulting set onto the corresponding set. Conversely a map doing so carries the original lists onto each other. For missing batches or different cardinalities reject. For no rows every bijection is allowed. Otherwise identify both ground sets with $\{1,\ldots,b\}$ by arbitrary fixed coordinates and intersect the complete answers inside $S_b$ by [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) with parameter $\max(5,b)$. This use of the symmetric group is on the $b$ points only. Restore the coordinates. The number of batches and all membership work by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) are polynomial in the explicit input. $\blacksquare$

---

<a id="3_labels/1_rows::prop::baseline"></a>`prop::baseline` << [def::row](#3_labels/1_rows::def::row), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (A single exponential bound).**

Let $k_0$ be the maximum size of an orbit on labels in any one of the row groups, zero for empty lists. The complete list problem costs
$$
               2^{O(r_b^2+k_0)}N^{O(1)}\ \le\ 2^{O(b+1)}N^{O(1)}.
$$

**Proof.**

For each batch of [batches](#3_labels/1_rows::lem::batches), invert the row maps. The set of labeling cosets $x^{-1}\Theta$ now has one common group on labels in the sense of [Wiebking](../references.md#references::ref::Wiebking). Apply the canonical labeling algorithm there to each side. The orbit parameter in that theorem is bounded by $k_0$. Its output is a canonical labeling coset. The group on the source of such a coset is exactly the automorphism group of the batch.

Choose labeling representatives $\lambda:U\to\{1,\ldots,b\}$ and $\lambda':U'\to\{1,\ldots,b\}$. Compare the two labeled objects, by the equality test in [batches](#3_labels/1_rows::lem::batches). Isomorphic inputs have identical labeled objects by invariance of the canonical labeling coset. Equality conversely gives $\lambda(\lambda')^{-1}$ as a witness, with the full source group just obtained. This proves the assertion by intersection. No canonization algorithm for a list with varying label groups is required. $\blacksquare$

---

<a id="3_labels/1_rows::prop::few"></a>`prop::few` << [def::row](#3_labels/1_rows::def::row), [1_groups/1_actions::def::table](../1_groups/1_actions.md#1_groups/1_actions::def::table), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (A bound using the number of distinct rows).**

If each batch has at most $m$ distinct rows, complete transport takes $2^{O(r_b^2+r_m^2)}N^{O(1)}$ bit operations.

**Proof.**

Work in one batch of size $s$ in common coordinates, with representatives $x_i$ and $y_j$ on the two sides. Let $S_b\times S_s$ act on row indices through the second factor. Put
$$
         T_{ij}=\big\{(f,\sigma): f\in x_i^{-1}\Theta y_j,\ i^\sigma=j\big\}.
$$
These are cosets. In a product of three first-coordinate conditions along a rectangle, the intermediate $y_j$ and $x_{i'}$ cancel and the three group elements multiply in $\Theta$. The same rectangle law holds for the point conditions. A solution is precisely a common point map and a compatible row permutation. Apply [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) with parameter $\max(5,b,s)$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections) and project the full answer onto the first factor. Combine by [batches](#3_labels/1_rows::lem::batches). This argument charges for $s$ in the exponent. The descent below removes that charge. $\blacksquare$
---

<a id="3_labels/1_rows::cor::list"></a>`cor::list` << [def::row](#3_labels/1_rows::def::row), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Corollary (Alternative costs for the same answer).**

If the maximum orbit size in a label group is $k_0$ and the largest number of distinct rows of one batch is $m$, one may also use the bound
$$
                2^{O(r_b^2+\min\{k_0,r_m^2\})}N^{O(1)}
$$
without any of the chief-factor constructions.

**Proof.**

Take the cheaper of [baseline](#3_labels/1_rows::prop::baseline) and [few](#3_labels/1_rows::prop::few), using the two explicit integer estimates $k_0$ and $r_m^2$. The input preparation is the same in both cases. Since $k_0\le b$, this is singly exponential in $b$ even with no restriction on the number of rows. $\blacksquare$
