---
namespace: 1_groups/6_records
imports:
  - 1_actions.md
  - 2_algorithms.md
  - 5_moments.md
---

# From subsets to rows and marked records

The sets of class records, the marks on labeling cosets and the boundaries of components share one difficulty. Before comparison the acting group need not permute the objects that occur. We first impose equality of the two collections. Only then do we give their members names on which the surviving group acts.

<a id="1_groups/6_records::cor::lists"></a>`cor::lists` << [1_groups/5_moments::def::moments](5_moments.md#1_groups/5_moments::def::moments), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action)

**Corollary (Binary rows on a moving domain).**

Let $\Pi\le S_v$ belong to $\widehat\Gamma_t$ and act by given permutations on a coordinate set $I$, possibly with a kernel. For two multisets of binary rows on the two coordinate domains and a candidate family $\Pi z$ with its coordinate bijection, complete transport on the original $v$ points costs $(\mathfrak q_t N)^{O(1)}$ bit operations. Fixed tags and binary multiplicities are allowed.

**Proof.**

Pull the target back by $z^{-1}$ as in [translate](1_actions.md#1_groups/1_actions::lem::translate). Replace each row by the set of its one-positions. Combine equal records, with their tags, by adding multiplicities and discard zero totals. Append the tag and the total count on separate fixed blocks, using the same injective binary encodings on both sides. The resulting subsets are distinct. A map of $I$ carries the coded sets to one another exactly when it matches the original multiset.

Adjoin a disjoint copy of the $v$ original points, unused by the subsets. For every generator take the product of its original permutation on this copy and its given permutation on $I$, fixing the code positions. The generated group is isomorphic to $\Pi$ by restriction to the copy. Apply [subsets](5_moments.md#1_groups/5_moments::prop::subsets) to this group. Restrict the entire answer to the copy and restore $z$ on the right. This retains every element of the action kernel. Compress the returned generators on the original $v$ points by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus). All additional domains and records have polynomial size. $\blacksquare$

---

<a id="1_groups/6_records::def::family"></a>`def::family` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Definition (Tuple sets with a moving marker).**

Let the group of a candidate family $\Pi z$ act on a letter domain $\Omega$ and on a disjoint marker domain $C$, with both actions and both bijections given. A tuple is an ordered list of letters of any explicitly written length. A record $(c,Z)$ consists of a marker $c\in C$ and a finite set $Z$ of tuples. A candidate sends the marker and every tuple entry by its respective action. The input is a multiset of such records on each side. A marker may occur in several records and $Z$ may be empty.

---

<a id="1_groups/6_records::lem::tuples"></a>`lem::tuples` << [def::family](#1_groups/6_records::def::family), [1_groups/5_moments::def::moments](5_moments.md#1_groups/5_moments::def::moments), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Lemma (Transport of one set of tuples).**

If $\Pi\le S_v$ belongs to $\widehat\Gamma_t$, the complete transporter of two sets of tuples in $\Pi z$ costs $(\mathfrak q_t N)^{O(1)}$ bit operations.

**Proof.**

Let $L$ be the maximum written length on either side, or zero for two empty sets. In the domain $\{1,\ldots,L\}\times\Omega$ encode $(x_1,\ldots,x_j)$ by $\{(i,x_i):1\le i\le j\}$. The action fixes positions and moves letters. This code is injective and equivariant, including the empty tuple. Apply [lists](#1_groups/6_records::cor::lists) to the indicator rows. The number of coordinates is $L|\Omega|$ and no domain of all tuples is formed. $\blacksquare$

---

<a id="1_groups/6_records::prop::nested"></a>`prop::nested` << [def::family](#1_groups/6_records::def::family), [1_groups/5_moments::def::moments](5_moments.md#1_groups/5_moments::def::moments), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Proposition (Transport of marked tuple sets).**

If $\Pi\le S_v$ belongs to $\widehat\Gamma_t$, complete transport of the record multisets in $\Pi z$ costs $(\mathfrak q_t N)^{O(1)}$ deterministic bit operations.

**Proof.**

First discard records of multiplicity zero on both sides. Form the union $T$ of the tuple sets occurring in positive source records, and $T'$ on the target. Every solution carries $T$ onto $T'$. Compute all such maps by [tuples](#1_groups/6_records::lem::tuples). Reject if this fails. For a nonempty answer $\Pi_1 u$, each generator of $\Pi_1$ permutes $T$ and $u$ gives a bijection from $T$ to $T'$. Evaluate these maps by lookup on the occurring tuples. The marker actions are obtained by the same generator evaluations using [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus).

Encode $(c,Z)$ as the subset $\{c\}\sqcup Z$ of $C\sqcup T$. Its first block remembers the parent even for $Z=\varnothing$. In $\Pi_1 u$ this is an injective equivariant code. Apply [lists](#1_groups/6_records::cor::lists) to the multiset of its rows. Necessity of the first comparison and exactness of the second prove equality with the full transporter. Both steps use the original permutation points, $\Pi_1$ stays in $\widehat\Gamma_t$ by [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections), and the number of names is bounded by the written input. $\blacksquare$
