---
namespace: 4_pieces/1_boundaries
imports:
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../3_labels/1_rows.md
---

# What a child contributes on its boundary

If two connected components attach at the same vertices, their individual extendibility tests cannot be made independently. An automorphism of the core may exchange them, and the same map of the attachment vertices must work for both. We first encode the possible restrictions for one child.

<a id="4_pieces/1_boundaries::def::piece"></a>`def::piece` << [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Definition (Marked pieces and invariant cores).**

A piece $(G,S)$ is a nonempty connected induced graph $G$ with original vertex and arc colors and a designated subset $S$ called the old boundary. Its interior $V(G)\setminus S$ is nonempty and induces a connected graph. An isomorphism from $(G,S)$ to $(H,S')$ preserves the colors and sends $S$ onto $S'$. A root is a connected component of an input graph with $S=\varnothing$.

Suppose a rule assigns a core $D=D(G,S)$ containing $S$ and at least one interior vertex, equivariantly under marked isomorphisms. For each connected component $Z$ of $G-D$ put
$$
              U_Z=N_G(Z),\qquad C_Z=(G[Z\cup U_Z],U_Z).
$$
Here $N_G(Z)$ is the set of vertices outside $Z$ with a neighbor in $Z$, hence is contained in $D$. Call $C_Z$ a child, $Z$ its interior and $U_Z$ its boundary. Each child is connected since each vertex of $U_Z$ has a neighbor in $Z$. Its new mark is just $U_Z$. The child retains the original colors. The test for the old mark $S$ takes place on $D$.

---

<a id="4_pieces/1_boundaries::lem::separate"></a>`lem::separate` << [def::piece](#4_pieces/1_boundaries::def::piece)

**Lemma (Intersections and extension).**

Suppose a bijection $f:D\to D'$ is an isomorphism of the induced cores preserving all their colors and old boundary marks. It extends to an isomorphism of the two pieces exactly when the children can be paired bijectively with isomorphisms inducing $f$ on every child boundary.

**Proof.**

By invariance a piece isomorphism takes core to core. It permutes the components of the complements and carries their outside neighborhoods onto each other, giving the indicated matching.

Conversely the child maps agree wherever they overlap because all overlaps lie in the core. They map the disjoint interiors bijectively onto the target interiors. The union with $f$ is therefore a bijection. Every edge is in the core or is incident with a unique interior and has both endpoints in its child. The same description applies to the inverse, proving preservation of the full graph, including nonedges. Any old boundary vertex belongs to the core, so its mark has already been checked. This explains why marking $U_Z$ on the child suffices. $\blacksquare$

---

<a id="4_pieces/1_boundaries::def::type"></a>`def::type` << [def::piece](#4_pieces/1_boundaries::def::piece), [3_labels/1_rows::def::row](../3_labels/1_rows.md#3_labels/1_rows::def::row), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Definition (Type and boundary row).**

Suppose complete comparisons of all the children under consideration, including self comparisons, are available. Type means marked isomorphism class in this collection. For a type $\tau$ choose one reference child $C_*$ with boundary $U_*$, size $s=|U_*|$, a bijection $\delta:\{1,\ldots,s\}\to U_*$ and the image $B_*$ of $\operatorname{Aut}(C_*)$ on $U_*$. Define
$$
               \Theta_\tau=\delta B_* \delta^{-1}\le S_s .
$$
For a child $C$ of type $\tau$ choose a stored isomorphism $a_C:C_*\to C$ and let $\bar a_C:U_*\to U_C$ be its boundary map. Assign the row of color $\tau$
$$
                    \Theta_\tau x_C,\qquad x_C=\delta\bar a_C .
$$
All occurrences of the same type use the same reference and label coordinates on both sides.

---

<a id="4_pieces/1_boundaries::lem::extension"></a>`lem::extension` << [def::type](#4_pieces/1_boundaries::def::type), [def::piece](#4_pieces/1_boundaries::def::piece), [3_labels/1_rows::def::row](../3_labels/1_rows.md#3_labels/1_rows::def::row), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Which arrows extend).**

The row of $C$ is independent of $a_C$. A bijection $f:U_C\to U_{C'}$ extends to a marked isomorphism $C\to C'$ exactly when the types agree and
$$
                           \Theta_\tau x_C f=\Theta_\tau x_{C'}.
$$
For an allowed $f$ we can construct a lift and the pointwise boundary kernel in polynomial time in the stored data.

**Proof.**

All isomorphisms from $C_*$ to $C$ form $\operatorname{Aut}(C_*)a_C$. Postcomposing $\delta$ with their restrictions gives precisely $\Theta_\tau x_C$. Changing $a_C$ thus does not affect the row. Composing all these maps with an extension of $f$ gives the row for $C'$. Conversely equality means $x_C f=\theta x_{C'}$ for some $\theta\in\Theta_\tau$. Choose $u\in\operatorname{Aut}(C_*)$ inducing $\delta^{-1}\theta\delta$. The map $a_C^{-1}u a_{C'}$ has boundary restriction $f$.

Compute $\theta=x_C f x_{C'}^{-1}$, and lift in the reference image by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). The kernel for $C$ is the pointwise stabilizer of $U_C$ in its stored automorphism group. This also gives the complete coset of lifts on replacing the chosen lift by its left multiples from this kernel. $\blacksquare$

---

<a id="4_pieces/1_boundaries::prop::lists"></a>`prop::lists` << [def::type](#4_pieces/1_boundaries::def::type), [def::piece](#4_pieces/1_boundaries::def::piece), [3_labels/1_rows::def::row](../3_labels/1_rows.md#3_labels/1_rows::def::row), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Proposition (One condition for a whole boundary).**

For each occurring boundary $U$ store the multiset $\mathcal B_U$ of rows of all children having exactly that boundary. For $U,U'$ of equal size $s$, the complete set
$$
       \mathcal A(U,U')=\{f:U\to U'\text{ bijective}:\mathcal B_U^f=\mathcal B_{U'}\}
$$
is precisely the family allowing simultaneous extension between the two collections of children. It takes one complete comparison of labeling cosets on $s$ points and polynomial additional work. Set the entry empty when the sizes differ.

**Proof.**

Matching the transported rows with multiplicity means they can be paired within each color and coset. Such a pairing exists exactly when the individual extensions in [extension](#4_pieces/1_boundaries::lem::extension) exist with the same $f$. The union is consistent on the common boundary. Find the pairing by grouping equal rows using [batches](../3_labels/1_rows.md#3_labels/1_rows::lem::batches). For the complete family use a labeling-coset algorithm on the two multisets, for instance [list](../3_labels/1_rows.md#3_labels/1_rows::cor::list). The pairing and one lift for every matched child are recoverable after any particular $f$ is chosen. $\blacksquare$
