---
namespace: 4_pieces/2_pasting
imports:
  - 1_boundaries.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/5_moments.md
---

# One map of the core

Each boundary list has its own family of admissible maps. Two such families can intersect on the core in complicated ways even when their boundaries are disjoint. We impose all conditions inside the group of a single trial.

<a id="4_pieces/2_pasting::def::trial"></a>`def::trial` << [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [4_pieces/1_boundaries::def::type](1_boundaries.md#4_pieces/1_boundaries::def::type), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (Core trial).**

A trial between two pieces is a coset of bijections $D\to D'$ whose source group belongs to $\widehat\Gamma_t$. It may contain maps that do not extend. A covering list of trials contains every restriction of a genuine isomorphism in its union. The empty list is permitted when no such restriction exists. Let $\mathcal U$ and $\mathcal U'$ be the sets of distinct boundaries of children of the two pieces. Write $b$ for an upper bound on their sizes. The marked graphs and all previously computed answers are given explicitly.

---

<a id="4_pieces/2_pasting::lem::align"></a>`lem::align` << [def::trial](#4_pieces/2_pasting::def::trial), [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (The induced action on actual boundaries).**

In $(\mathfrak q_t N)^{O(1)}$ time a trial can be restricted exactly to the maps preserving the induced cores, old boundary marks and the two sets of occurring boundaries. If nonempty write the result as $\Pi f$. Then $\Pi$ acts on $\mathcal U$ and $f$ induces a bijection $\mathcal U\to\mathcal U'$.

**Proof.**

Test the colors, old boundary bit and adjacency by [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) on vertices and ordered pairs, including both arc colors as applicable. Compare the sets of distinct boundaries by [subsets](../1_groups/5_moments.md#1_groups/5_moments::prop::subsets). Use [translate](../1_groups/1_actions.md#1_groups/1_actions::lem::translate) for the current representative. This compares the actual sets of subsets without assuming the initial group preserves them. Every genuine map survives by [separate](1_boundaries.md#4_pieces/1_boundaries::lem::separate). For the resulting source generators and representative, evaluate each image set and find its name in the proper dictionary. Empty sets of names require no tests. $\blacksquare$

---

<a id="4_pieces/2_pasting::lem::table"></a>`lem::table` << [def::trial](#4_pieces/2_pasting::def::trial), [1_groups/1_actions::def::table](../1_groups/1_actions.md#1_groups/1_actions::def::table), [4_pieces/1_boundaries::def::type](1_boundaries.md#4_pieces/1_boundaries::def::type), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (A compatible table on the core).**

Suppose the families $\mathcal A$ from [lists](1_boundaries.md#4_pieces/1_boundaries::prop::lists) have been computed. In a nonempty $\Pi f$ from [align](#4_pieces/2_pasting::lem::align), the trial maps extendible to piece isomorphisms form the answer to one compatible table on $\Pi$, followed by $f$. The additional cost is $(\mathfrak q_b\mathfrak q_t N)^{O(1)}$.

**Proof.**

For $U,V\in\mathcal U$ use the entry
$$
       T_{UV}=
       \big\{g\in \Pi: U^g=V,\quad
              (gf)|_U\in\mathcal A(U,V^f)\big\}.
$$
Here the second argument of $\mathcal A$ is an actual target boundary. The candidate $g$ is still a permutation of the source core. Pulling back the indices alone must not erase the action of $f$ on the boundary points.

1. **Construction.** By [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) the first condition gives an empty answer or $\Pi_U s$, where $\Pi_U$ stabilizes $U$ as a set and $U^s=V$. In the latter case the induced family on $U$ consists of the restrictions of $\Pi_U$ followed by $(sf)|_U$. Impose the second condition by [restriction](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::restriction) and remove the final $f$ to obtain the entry in $\Pi$. This gives a coset or the empty set and retains every element of $\Pi_U$ fixing $U$ pointwise in the entry subgroup when nonempty.

2. **Compatibility.** Suppose $g\in T_{UV}$, $h_1\in T_{WV}$ and $k\in T_{WY}$. The three restricted arrows for $gf,h_1f,kf$ take the lists over $U,W,W$ to the lists over $V^f,V^f,Y^f$, respectively. The middle one can be inverted. Thus the restriction of
   $$
                       (gf)(h_1f)^{-1}(kf)=gh_1^{-1}kf
   $$
   transports $\mathcal B_U$ to $\mathcal B_{Y^f}$. Also $U^{gh_1^{-1}k}=Y$. Hence $gh_1^{-1}k\in T_{UY}$. This proves the rectangle law even when some boundaries overlap.

3. **Equivalence.** Solve by [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) in the group $\Pi$ of this trial. A solution gives one $gf$ passing every boundary test. Distinct source boundaries have distinct target boundaries. The child matchings of [lists](1_boundaries.md#4_pieces/1_boundaries::prop::lists) thus combine, and [separate](1_boundaries.md#4_pieces/1_boundaries::lem::separate) gives an extension. Conversely an extension necessarily carries each child collection to the corresponding one and satisfies every row. The number of boundary names and entries is polynomial in the explicit data. This proves the cost by [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting). $\blacksquare$

---

<a id="4_pieces/2_pasting::prop::recover"></a>`prop::recover` << [def::trial](#4_pieces/2_pasting::def::trial), [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [4_pieces/1_boundaries::def::type](1_boundaries.md#4_pieces/1_boundaries::def::type), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Proposition (From core restrictions to full generators).**

Given exact core answers for a covering list and all child data, the full isomorphism answer can be recovered in polynomial time in their total written size. Use the self comparison on the source for its automorphism group.

**Proof.**

1. **Merging.** By [table](#4_pieces/2_pasting::lem::table) the union of the successful core answers is precisely the restriction of the full isomorphism family. If the latter is nonempty it is a coset of the source automorphism group. Since the core is invariant, its restriction is a coset of the image group on the core. Now apply [merge](../1_groups/1_actions.md#1_groups/1_actions::lem::merge). There is no composition-factor claim for this merged group. An empty union means the comparison is negative.

2. **Lifting the image.** For a witness or for each generator of the self image, pair equal transported rows and use [extension](1_boundaries.md#4_pieces/1_boundaries::lem::extension) to lift the prescribed boundary maps. Combine them by [separate](1_boundaries.md#4_pieces/1_boundaries::lem::separate). This works also for merged generators formed as products, since every member of the exact image is extendible.

3. **Generating the kernel.** For a core fixed pointwise, the children can be permuted only within classes of identical boundary, type and row. Conversely two such children admit an isomorphism fixing the boundary pointwise by [extension](1_boundaries.md#4_pieces/1_boundaries::lem::extension). Use it in one direction and its inverse in the other, fixing everything else. This is an automorphism by [separate](1_boundaries.md#4_pieces/1_boundaries::lem::separate). Transpositions with one chosen child per class generate the full product of symmetric groups on these classes.

   After composing with such exchanges to fix each child setwise, a kernel element acts independently inside the children by their pointwise boundary kernels. Extend generators of those kernels by the identity. Together with the exchanges these generate the full pointwise core kernel. Adjoining the lifts of the image generators therefore gives the whole automorphism group. Compress by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). For a positive pair multiply the source group by the chosen witness. $\blacksquare$

---

<a id="4_pieces/2_pasting::rem::paths"></a>`rem::paths` << [4_pieces/1_boundaries::def::piece](1_boundaries.md#4_pieces/1_boundaries::def::piece), [4_pieces/1_boundaries::def::type](1_boundaries.md#4_pieces/1_boundaries::def::type)

**Remark (Many paths on one boundary).**

For $r,s\ge0$ with $r+s\ge3$, start with an edge $xy$ and add $r+s$ internally disjoint paths $xa_i b_i y$. Give $a_i$ an extra leaf on $r$ paths and $b_i$ an extra leaf on the other $s$. Call the graph $B_{r,s}$. Only $x,y$ have degree at least four. It contains no subdivision of $K_4$, since leaves cannot belong to one and after removing them only $x,y$ have degree at least three.

Take $\{x,y\}$ as core. Every component has the same type with this boundary marked as a set. Fixing the boundary pointwise distinguishes two possible rows according to the end next to the leaf attachment. Their counts are $r,s$. Preserving the order of the boundary preserves these counts and interchanging the ends exchanges them. Every compatible matching of the paths extends uniquely when the boundary map is fixed.

The pointwise kernel in [recover](#4_pieces/2_pasting::prop::recover) is therefore $S_r\times S_s$. The full group has order $r!s!$ if $r\ne s$ and $2r!s!$ if $r=s$. In particular $B_{3,1}$ and $B_{2,2}$ have the same degree sequence but automorphism groups of orders six and eight. They are nonisomorphic, whereas $B_{3,1}$ has six isomorphisms to $B_{1,3}$.
