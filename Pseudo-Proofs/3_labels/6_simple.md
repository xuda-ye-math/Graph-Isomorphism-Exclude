---
namespace: 3_labels/6_simple
imports:
  - 5_abelian.md
  - 2_parents.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/3_slots.md
---

# Descent at a product of simple groups

The intersection with a nonabelian chief factor can be small in each coordinate, or it can be large in every coordinate but force relations between them. These two phenomena require different objects on the letters.

<a id="3_labels/6_simple::def::factors"></a>`def::factors` << [3_labels/5_abelian::def::quotient](5_abelian.md#3_labels/5_abelian::def::quotient), [1_groups/3_slots::def::slots](../1_groups/3_slots.md#1_groups/3_slots::def::slots), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (The actions of the simple factors).**

Suppose $M=\prod_{j\in I} T_j$ is nonabelian. Its factors are isomorphic nonabelian simple groups. Use the letter domains $\Omega_j$ of [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) and put $\Omega_0=\coprod_{j\in I}\Omega_j$. Conjugation by $K$ permutes the factors and acts between the corresponding domains by the bijections in that lemma. Composites agree, giving an action of $K$ on $\Omega_0$. Write $L_j$ for the projection of $L_0$ onto $T_j$.

Every $T_j$ acts faithfully on its own letters and fixes the other domains pointwise. This holds on an element domain because a nonabelian simple group has trivial center and on a natural alternating domain by faithfulness of the natural action.

---

<a id="3_labels/6_simple::lem::projection"></a>`lem::projection` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/5_abelian::def::quotient](5_abelian.md#3_labels/5_abelian::def::quotient), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (The three possibilities).**

The group $P_0$ is transitive on the factors. All $L_j$ are trivial, all are full, or all are proper nontrivial subgroups. The domains, actions and one- and two-factor projections are computable in $(\mathfrak q_b N)^{O(1)}$ time.

**Proof.**

A proper nonempty orbit of $K$ on $I$ would give a proper nontrivial normal subgroup inside $M$. Hence $K$ is transitive. The action of $M$ on $I$ is trivial, and $K=P_0M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). Normality of $L_0$ in $P_0$ carries its projections to one another.

Use [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) on the chief factor. The projection onto a chosen subproduct can be computed by quotienting $M$ by the product of the omitted factors. Equivalently, express a generator of $L_0$ in the direct product generators and discard the generators from the omitted factors. The prescribed conjugation arrows give the generator actions by [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). There are at most $\log(b!)$ factors, each with at most $\mathfrak q_b^{O(1)}$ letters. All computations retain the original permutation presentation or its sections. $\blacksquare$

---

<a id="3_labels/6_simple::lem::trivial"></a>`lem::trivial` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Two actions on the same letters).**

If all projections are trivial, two copies of the letters suffice for a certificate.

**Proof.**

Now $L_0=1$, so $P_0\to K/M$ is an isomorphism. On the first copy of $\Omega_0$ use the actual action of $K$. On the second use the action through $K\to K/M\simeq P_0$, computed on generators from $P_0$ and $M$. Mark the set of ordered pairs $(a_1,a_2)$ corresponding to the same letter in the two copies. The two actions agree on $P_0$, so it preserves the mark. Every nonidentity element of $M$ moves a letter in the first copy and acts trivially in the second. Apply [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). $\blacksquare$

---

<a id="3_labels/6_simple::lem::links"></a>`lem::links` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Detecting a diagonal).**

If all projections are full, a set of ordered pairs of letters gives a certificate.

**Proof.**

1. **Some coordinates are linked.** A subgroup surjecting onto every simple factor is a product of diagonal copies of simple groups on disjoint parts of the index set, with isomorphisms between the factors of each part. To see this, project to the first $a$ factors and adjoin factor $a+1$. The kernel of the projection back onto the first $a$ factors is a normal subgroup of $T_{a+1}$ by surjectivity to this factor. If it is full the new subgroup is a direct product. Otherwise the new coordinate is the graph of a surjection from the preceding product of diagonal copies to $T_{a+1}$.

   Images of those copies commute and are normal in the target. Exactly one is nontrivial since the target is simple and nonabelian. That one maps isomorphically and the new coordinate joins its part. The induction starts with a single factor. Since $L_0<M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement), there is at least one part with two different indices.

2. **Mark every link.** For each ordered pair of distinct linked indices $j,i$ the two-factor projection is the graph of an isomorphism $\phi_{ji}:T_j\to T_i$. In the block $\Omega_j\times\Omega_i$ mark the graph of the corresponding letter bijection. Take the union over all such pairs. Normality of $L_0$ in $P_0$ transports links and their isomorphisms by conjugation. Compatibility of the letter maps with composition makes the union $P_0$-invariant.

   A nonidentity element of $T_i$ alone changes the graph in the block of a link ending at $i$, since on that block it fixes the first coordinate and acts faithfully on the second. No other block can compensate for that change. Thus the union is moved by $M$.

3. **Construct the links.** A two-factor projection has order $|T_j|$ in the linked case and $|T_j|^2$ otherwise. Compute this order by [projection](#3_labels/6_simple::lem::projection) and [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). In a linked projection the paired generators specify the isomorphism. Use [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) to get the graph without enumerating a large alternating group. Its size is at most the size of one letter domain. This gives the certificate by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). $\blacksquare$

---

<a id="3_labels/6_simple::lem::proper"></a>`lem::proper` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Local marks for proper projections).**

If every $L_j$ is nontrivial and proper, a subset of letters or a set of ordered tuples gives a certificate with total description length $(\mathfrak q_b N)^{O(1)}$.

**Proof.**

On element domains use the union of the subsets $L_j\subset T_j$. Construct it by membership on the enumerated elements. It is preserved by $P_0$, but a nontrivial proper subgroup of a simple group is not normal. Conjugation by some element of one factor therefore moves the mark. This includes $A_5$ and $A_6$.

On natural domains let $T_j\simeq A_a$ with $a\ge7$. Fix one index $j$. Compute the image $D\le S_a$ of its stabilizer $(P_0)_j$ on $\Omega_j$. This group normalizes the permutation image of $L_j$ on its letters, so it cannot contain $A_a$. Otherwise $L_j$ would be normal in $T_j$. We construct a set of tuples $Z_j$ preserved by $D$ and moved by $A_a$.

1. If $D$ is not doubly transitive, choose an orbit on ordered pairs of distinct letters. It is a nonempty proper subset of these pairs and is moved by $A_a$.

2. If $D$ is doubly transitive, it is primitive. The primitive-order alternative of [YCLGroups](../references.md#references::ref::YCLGroups) gives
   $$
                           \log |D|\le512\log^2 a .
   $$
   Indeed the alternative product action with at least two coordinates preserves Hamming distance, and an action on $k$-subsets with $2\le k\le v/2$ preserves the intersection size of two different subsets. Each gives at least two orbits on ordered pairs of different points. The remaining natural action would contain $A_a$.

   Choose an ordering of the $a$ letters and list its $D$-orbit. The stabilizer of this set of tuples in $S_a$ is exactly $D$, since only the identity fixes the ordered tuple entrywise. Thus some element of $A_a$ moves the set. The enumeration costs a polynomial in $a|D|$ and the generator data.

For each $i$ choose a member of $P_0$ taking $j$ to $i$ by [projection](#3_labels/6_simple::lem::projection). Transport $Z_j$ by it. Any two choices differ on the left by an element of $(P_0)_j$, so they give the same $Z_i$. Under every member of $P_0$ the transported sets move to one another. Their union on the disjoint letter domains is fixed by $P_0$ and moved in the $j$-block by some element of $T_j$. The number of domains is polynomial in $b$ and $a\le b$. This gives [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement) with the stated size. $\blacksquare$

---

<a id="3_labels/6_simple::prop::nonabelian"></a>`prop::nonabelian` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Descent at a nonabelian layer).**

A strict certificate can be computed in $(\mathfrak q_b N)^{O(1)}$ time in every nonabelian case.

**Proof.**

Use [projection](#3_labels/6_simple::lem::projection), then [trivial](#3_labels/6_simple::lem::trivial), [links](#3_labels/6_simple::lem::links) or [proper](#3_labels/6_simple::lem::proper). The first two store at most a square of the total letter count in ordered pairs. The last stores only the tuples actually listed. The resulting action always pulls back to $R\le S_b$. Its stabilizer may contain more than the inverse image of $P_0$, but each construction excludes a member of $M$, which guarantees strict descent. $\blacksquare$
