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

Suppose $M=\prod_{i\in I} T_i$ with $I=\{1,\ldots,r\}$ is nonabelian. Its factors are isomorphic nonabelian simple groups. Use the letter domains $\Omega_i=\Delta(T_i)$ of [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) and put $\Omega=\coprod_{i\in I}\Omega_i$. Conjugation by $K$ permutes the factors and acts between the corresponding domains by the bijections in that lemma. Composites agree, giving an action of $K$ on $\Omega$. Write $L_i$ for the projection of $L_0$ onto $T_i$.

Every $T_i$ acts faithfully on its own letters and fixes the other domains pointwise. This holds on an element domain because a nonabelian simple group has trivial center and on a natural alternating domain by faithfulness of the natural action.

---

<a id="3_labels/6_simple::lem::projection"></a>`lem::projection` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/5_abelian::def::quotient](5_abelian.md#3_labels/5_abelian::def::quotient), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (The three possibilities).**

The group $P_0$ is transitive on the factors. All $L_i$ are trivial, all are full, or all are proper nontrivial subgroups. The domains, actions and one- and two-factor projections are computable in $(\mathfrak q_b N)^{O(1)}$ time.

**Proof.**

The $T_i$ are exactly the minimal normal subgroups of $M$. Indeed, if a normal subgroup projects nontrivially to $T_i$, its commutator with $T_i$ is nontrivial since $T_i$ is centerless. The intersection with $T_i$ is then nontrivial and normal in $T_i$, hence contains $T_i$. Thus $K$ permutes these factors.

A proper nonempty orbit of $K$ on $I$ would give a proper nontrivial normal subgroup inside $M$. Hence $K$ is transitive. The action of $M$ on $I$ is trivial, and $K=P_0M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). Normality of $L_0$ in $P_0$ carries its projections to one another.

Use [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) on the chief factor. Since the solvable radical of $M$ is trivial, compute its minimal normal subgroups. For a projection, express each generator of $L_0$ in the combined generators of the factors and evaluate the expression with the omitted generators set to the identity. The prescribed conjugation arrows give the generator actions by [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). There are at most $\log(b!)$ factors, each with at most $\mathfrak q_b^{O(1)}$ letters. All computations retain the original permutation presentation or its sections. $\blacksquare$

---

<a id="3_labels/6_simple::lem::trivial"></a>`lem::trivial` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Two actions on the same letters).**

If all projections are trivial, two copies of the letters suffice for a certificate.

**Proof.**

Now $L_0=1$, so $P_0\to K/M$ is an isomorphism. On the first copy of $\Omega$ use the actual action of $K$. On the second use the action through $K\to K/M\simeq P_0$, computed on generators from $P_0$ and $M$. Mark the set of ordered pairs $(a_1,a_2)$ corresponding to the same letter in the two copies. The two actions agree on $P_0$, so it preserves the mark. Every nonidentity element of $M$ moves a letter in the first copy and acts trivially in the second. Apply [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). $\blacksquare$

---

<a id="3_labels/6_simple::lem::links"></a>`lem::links` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Detecting a diagonal).**

If all projections are full, a set of ordered pairs of letters gives a certificate.

**Proof.**

1. **Some coordinates are linked.** Put $N_i=\ker(\pi_i:L_0\to T_i)$. Call distinct indices $i,j$ linked if $N_i=N_j$. Then both projections identify $L_0/N_i$ with their targets, and $\phi_{ij}(\pi_i(x))=\pi_j(x)$ defines an isomorphism. Otherwise $N_j$ is not contained in $N_i$, since both are maximal normal subgroups. Thus $\pi_i(N_j)$ is nontrivial and normal in $T_i$, hence equals $T_i$. Together with surjectivity onto $T_j$ this gives the full two-factor product.

   Suppose there were no links. Fix $i$ and start with $U=L_0$. Intersect $U$ successively with every $N_j$ for $j\ne i$. Both subgroups are normal in $L_0$. If $\pi_i(U)=T_i$, then
   $$
          \pi_i(U\cap N_j)\supseteq\pi_i([U,N_j])=[T_i,T_i]=T_i
   $$
   by perfectness. The final intersection is supported only at $i$ and still projects onto $T_i$, so it is the entire factor. This puts every $T_i$ in $L_0$, contrary to $L_0<M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement).

2. **Mark every link.** For each ordered pair of distinct linked indices $i,j$ the two-factor projection is the graph of an isomorphism $\phi_{ij}:T_i\to T_j$. In the block $\Omega_i\times\Omega_j$ mark the graph of the corresponding letter bijection $\bar\phi_{ij}$. Take both orders in the union
   $$
         Z=\bigcup_{i,j\ \mathrm{linked}}\{(x,x^{\bar\phi_{ij}}):x\in\Omega_i\}.
   $$
   Normality of $L_0$ in $P_0$ transports links and their isomorphisms by conjugation. Compatibility of the letter maps with composition makes the union $P_0$-invariant.

   A nonidentity element of $T_j$ alone changes the graph in the block of a link ending at $j$, since on that block it fixes the first coordinate and acts faithfully on the second. No other block can compensate for that change. Thus the union is moved by $M$.

3. **Construct the links.** A two-factor projection has order $|T_i|$ in the linked case and $|T_i|^2$ otherwise. Compute this order by [projection](#3_labels/6_simple::lem::projection) and [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). In a linked projection the paired generators specify the isomorphism. Use [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) to get the graph without enumerating a large alternating group. The union uses at most $|\Omega|^2$ ordered pairs. This gives the certificate by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). $\blacksquare$

---

<a id="3_labels/6_simple::lem::proper"></a>`lem::proper` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Local marks for proper projections).**

If every $L_i$ is nontrivial and proper, a subset of letters or a set of ordered tuples gives a certificate with total description length $(\mathfrak q_b N)^{O(1)}$.

**Proof.**

On element domains use the union of the subsets $L_i\subset T_i$. Construct it by membership on the enumerated elements. It is preserved by $P_0$, but a nontrivial proper subgroup of a simple group is not normal. Conjugation by some element of one factor therefore moves the mark. This includes $A_5$ and $A_6$.

On natural domains let $T_i\simeq A_a$ with $a\ge7$. Fix one index $i$. Compute the image $D\le S_a$ of its stabilizer $(P_0)_i$ on $\Omega_i$. This group normalizes the permutation image of $L_i$ on its letters, so it cannot contain $A_a$. Otherwise $L_i$ would be normal in $T_i$. We construct a set of tuples $Z_i$ preserved by $D$ and moved by $A_a$.

1. If $D$ is not doubly transitive, choose an orbit on ordered pairs of distinct letters. It is a nonempty proper subset of these pairs and is moved by $A_a$.

2. If $D$ is doubly transitive, it is primitive. The primitive-order alternative of [YCLGroups](../references.md#references::ref::YCLGroups) gives
   $$
                           \log |D|\le512\log^2 a .
   $$
   The exceptional Mathieu actions satisfy this bound even using $24!$. A product action with $\ell\ge2$ coordinates preserves Hamming distance, and an action on $k$-subsets with $2\le k\le v/2$ preserves the intersection size of two different subsets. Each gives at least two orbits on ordered pairs of different points. The remaining natural action would contain $A_a$.

   Choose an ordering of the $a$ letters and list its $D$-orbit. The stabilizer of this set of tuples in $S_a$ is exactly $D$, since only the identity fixes the ordered tuple entrywise. Thus some element of $A_a$ moves the set. The enumeration costs a polynomial in $a|D|$ and the generator data.

For each $j$ choose $p_j\in P_0$ taking $i$ to $j$ by [projection](#3_labels/6_simple::lem::projection). Put $Z_j=Z_i^{p_j}$. Any two choices differ on the left by an element of $(P_0)_i$, so they give the same $Z_j$. Under every member of $P_0$ the transported sets move to one another. Their union on the disjoint letter domains is fixed by $P_0$ and moved in the $i$-block by some element of $T_i$. The number of domains is polynomial in $b$ and $a\le b$. This gives [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement) with the stated size. $\blacksquare$

---

<a id="3_labels/6_simple::prop::nonabelian"></a>`prop::nonabelian` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Descent at a nonabelian layer).**

A strict certificate can be computed in $(\mathfrak q_b N)^{O(1)}$ time in every nonabelian case.

**Proof.**

Use [projection](#3_labels/6_simple::lem::projection), then [trivial](#3_labels/6_simple::lem::trivial), [links](#3_labels/6_simple::lem::links) or [proper](#3_labels/6_simple::lem::proper). The first two store at most a square of the total letter count in ordered pairs. The last stores only the tuples actually listed. The resulting action always pulls back to $R\le S_b$. Its stabilizer may contain more than the inverse image of $P_0$, but each construction excludes a member of $M$, which guarantees strict descent. $\blacksquare$
