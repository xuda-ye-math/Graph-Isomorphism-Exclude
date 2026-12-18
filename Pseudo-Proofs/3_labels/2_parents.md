---
namespace: 3_labels/2_parents
imports:
  - 1_rows.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/6_records.md
---

# Refining the occupied cosets

There may be far more cosets of $\Theta$ in $S_b$ than there are rows in the input. At an intermediate stage use one name for several rows and retain the number of rows with that name. The name is an occupied coset of an overgroup of $\Theta$.

<a id="3_labels/2_parents::def::parent"></a>`def::parent` << [3_labels/1_rows::def::row](1_rows.md#3_labels/1_rows::def::row), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Definition (The overgroup and the group of maps).**

Work with one batch of distinct rows as in [batches](1_rows.md#3_labels/1_rows::lem::batches). At $\Theta\le R\le S_b$, the parent of $\Theta x$ is $C=Rx$. List the parents with multiplicity, counting the original rows over each parent. A current answer $\Pi f$ consists of exactly the bijections carrying the source parent multiset to the target parent multiset. The group $R$ acts on labels. The group $\Pi$ acts on the source points and need have no inclusion relation with $R$ in common coordinates.

At $R=S_b$ all rows have one parent and only the row count matters. At $R=\Theta$ the parents are the original rows. Occupied means obtained from an original row on the side in question. For every occupied parent $C$ choose $\rho_C\in C$, a map from the labels onto its ground set.

---

<a id="3_labels/2_parents::def::mark"></a>`def::mark` << [def::parent](#3_labels/2_parents::def::parent), [1_groups/6_records::def::family](../1_groups/6_records.md#1_groups/6_records::def::family), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (A certificate of strict descent).**

A certificate for $\Theta<R$ consists of an explicit finite $R$-set $\Omega$ and a subset of $\Omega$ or a set of ordered tuples on $\Omega$, denoted by $Z$. It satisfies
$$
                  \Theta\le J=\operatorname{Stab}_R(Z)<R .
$$
We require the domain, the generator images, and the total length of the stored object to be at most $(\mathfrak q_b N)^{O(1)}$. An element of $R$ acts entrywise. We can encode a subset by one-letter tuples. The stabilizer can strictly contain $\Theta$.

---

<a id="3_labels/2_parents::lem::local"></a>`lem::local` << [def::parent](#3_labels/2_parents::def::parent), [def::mark](#3_labels/2_parents::def::mark)

**Lemma (Coordinates over one parent).**

For a current arrow $g$ sending $C$ to $C'$ put
$$
           k_C(g)=\rho_C g \rho_{C'}^{-1}.
$$
This lies in $R$. In the copy of $\Omega$ over $C$, encode the child $Jx$ by the parent name together with $Z^{x \rho_C^{-1}}$. This is an injective encoding of the children, equivariant for all current arrows.

**Proof.**

The relation $R\rho_C g=R\rho_{C'}$ gives membership. For successive arrows $g,h$ the representative of their common parent cancels, so
$$
              k_C(gh)=k_C(g)k_{C^g}(h).
$$
This holds for two source automorphisms and also across two ground sets. For $x,y\in C$ the two marks agree exactly when
$$
            (x \rho_C^{-1})(y \rho_C^{-1})^{-1}=xy^{-1}\in J ,
$$
or equivalently $Jx=Jy$. Replacing $x$ by $\theta x$ leaves the mark unchanged since $\theta\in J$. Marks in different parents are separated by the parent name. Finally
$$
           \big(Z^{x \rho_C^{-1}}\big)^{k_C(g)}
                    =Z^{xg \rho_{C'}^{-1}},
$$
as required. Thus the arbitrary representatives are only choices of coordinates. $\blacksquare$

---

<a id="3_labels/2_parents::prop::step"></a>`prop::step` << [def::parent](#3_labels/2_parents::def::parent), [def::mark](#3_labels/2_parents::def::mark), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (One strict step on the original points).**

Given a certificate, the group $J$ and the exact answer for the $J$-parents can be computed in $(\mathfrak q_b N)^{O(1)}$ deterministic bit operations.

**Proof.**

1. Compute $J$ by comparing $Z$ with itself under $R$. Use [tuples](../1_groups/6_records.md#1_groups/6_records::lem::tuples) or the direct string constraint of [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit). Even if $\Omega$ is large the acting group is given on $b$ points, so [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections) permits parameter $\max(5,b)$.

2. Form disjoint copies $\Omega_C$ for the occupied parents on each side. Add one separate point for each parent. For each generator of $\Pi$ and for $f$, find the images of the parents by membership in $R$, evaluate the local elements of [local](#3_labels/2_parents::lem::local) by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) and act by them between the corresponding copies. Act on the extra points just by the parent bijection. The composition identity proves this defines an action and the required bijection between the two domains.

3. For every original row store a set of the transported tuples in its own copy and include its parent point as a separate marker. Thus each occurrence has one code, even if the tuple set is empty. Compare these multisets by [nested](../1_groups/6_records.md#1_groups/6_records::prop::nested) under $\Pi f$. The only tuples named in this comparison are ones actually used. Retain the answer on the original points, including any kernel of the induced action.

Equality of the child multisets implies equality of the parent multisets by replacing every child by its unique parent and summing multiplicities. The current restriction therefore discards no child solution. Within that restriction [local](#3_labels/2_parents::lem::local) proves equivalence in both directions. There are at most as many parents and codes on a side as original rows. All copies and evaluations use a polynomial in their explicit sizes, so [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting) gives the stated bound. $\blacksquare$

---

<a id="3_labels/2_parents::rem::four"></a>`rem::four` << [def::parent](#3_labels/2_parents::def::parent), [def::mark](#3_labels/2_parents::def::mark)

**Remark (Two refinements on four points).**

Let $\Theta=\langle(1\,2)\rangle$ on four labels. A first mark $\{1,2\}$ in $S_4$ gives its setwise stabilizer $R$. An $R$-parent specifies the pair of points bearing those labels. The mark $\{3\}$ in $R$ has stabilizer $\Theta$, so the row is determined by its pair and the image of label three. The remaining point carries label four.

Use points $u,v,w,z$ and a primed copy. Consider the following two lists of rows, each written as a pair followed by a point.
$$
\begin{aligned}
 &(\{u,v\},w),\quad (\{u,v\},z),\quad (\{v,w\},z),\\
 &(\{v',w'\},z'),\quad (\{v',w'\},u'),\quad (\{u',w'\},z').
\end{aligned}
$$
All $24$ point bijections respect the single $S_4$-parent. After the first refinement the two parents have multiplicities two and one. The two source pairs meet at $v$ and their target pairs meet at $w'$, forcing $v\mapsto w'$. The other points of the two pairs force $u\mapsto v'$ and $w\mapsto u'$, leaving $z\mapsto z'$. This unique candidate exchanges the first two rows and takes the last to the last.

Now change the last target row to $(\{u',w'\},v')$. The parent multiplicities force the same candidate. The second [step](#3_labels/2_parents::prop::step) rejects it because it sends the last mark to $z'$. Thus even a unique answer on the parents must be tested on the children.
