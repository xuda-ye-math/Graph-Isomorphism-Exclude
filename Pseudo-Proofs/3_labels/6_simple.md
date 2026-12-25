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

We look for an orbit of $P_0$ that some element of $M$ moves. Pairs of letters usually suffice. A bounded search on one ordering and an action on two copies of the letters cover the remaining cases. Projections of $L_0$ explain why the search works, so the algorithm never needs their generators.

<a id="3_labels/6_simple::def::factors"></a>`def::factors` << [3_labels/5_abelian::def::quotient](5_abelian.md#3_labels/5_abelian::def::quotient), [1_groups/3_slots::def::slots](../1_groups/3_slots.md#1_groups/3_slots::def::slots), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (The actions of the simple factors).**

Suppose $M=\prod_{i\in I} T_i$ with $I=\{1,\ldots,r\}$ is nonabelian. Its factors are isomorphic nonabelian simple groups. Use the letter domains $\Omega_i=\Delta(T_i)$ of [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) and put $\Omega=\coprod_{i\in I}\Omega_i$. Conjugation by $K$ permutes the factors and acts between the corresponding domains by the bijections in that lemma. Composites agree, giving an action of $K$ on $\Omega$. Write $L_i$ for the projection of $L_0$ onto $T_i$.

Every $T_i$ acts faithfully on its own letters and fixes the other domains pointwise. This holds on an element domain because a nonabelian simple group has trivial center and on a natural alternating domain by faithfulness of the natural action.

---

<a id="3_labels/6_simple::lem::projection"></a>`lem::projection` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/5_abelian::def::quotient](5_abelian.md#3_labels/5_abelian::def::quotient), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (The three possibilities).**

The group $P_0$ is transitive on the factors. All $L_i$ are trivial, all are full, or all are proper nontrivial subgroups. The letter domains and the generator actions are computable in $(\mathfrak q_b N)^{O(1)}$ time.

**Proof.**

The $T_i$ are exactly the minimal normal subgroups of $M$. Indeed, if a normal subgroup projects nontrivially to $T_i$, its commutator with $T_i$ is nontrivial since $T_i$ is centerless. The intersection with $T_i$ is then nontrivial and normal in $T_i$, hence contains $T_i$. Thus $K$ permutes these factors.

A proper nonempty orbit of $K$ on $I$ would give a proper nontrivial normal subgroup inside $M$. Hence $K$ is transitive. The action of $M$ on $I$ is trivial, and $K=P_0M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). Normality of $L_0$ in $P_0$ carries its projections to one another.

Use [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) to obtain the factors as minimal normal subgroups of the chief factor. The prescribed conjugation arrows give the generator actions by [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). There are at most $\log(b!)$ factors, each with at most $\mathfrak q_b^{O(1)}$ letters. All computations retain the original permutation presentation or its sections. $\blacksquare$

---

<a id="3_labels/6_simple::lem::trivial"></a>`lem::trivial` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Two actions on the same letters).**

If all projections are trivial, two copies of the letters suffice for a certificate.

**Proof.**

Now $L_0=1$, so $P_0\to K/M$ is an isomorphism. On the first copy of $\Omega$ use the actual action of $K$. On the second use the action through $K\to K/M\simeq P_0$, computed by retaining the action of the generators from $P_0$ and killing those from $M$. These prescriptions determine generator images on $R$ by constructive membership in [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). Mark the set of ordered pairs $(a_1,a_2)$ corresponding to the same letter in the two copies. The two actions agree on $P_0$, so it preserves the mark. Every nonidentity element of $M$ moves a letter in the first copy and acts trivially in the second. Apply [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). $\blacksquare$

---

<a id="3_labels/6_simple::lem::links"></a>`lem::links` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark)

**Lemma (Detecting a diagonal).**

If all projections are full, some $P_0$-orbit on ordered pairs of letters is moved by $M$.

**Proof.**

1. **Some coordinates are linked.** Put $N_i=\ker(\pi_i:L_0\to T_i)$. Call distinct indices $i,j$ linked if $N_i=N_j$. Then both projections identify $L_0/N_i$ with their targets, and $\phi_{ij}(\pi_i(x))=\pi_j(x)$ defines an isomorphism. For distinct kernels, maximal normality gives $N_j\not\subseteq N_i$ and hence $\pi_i(N_j)=T_i$ by simplicity.

   Suppose there were no links. Fix $i$ and start with $U=L_0$. Intersect $U$ successively with every $N_j$ for $j\ne i$. Both subgroups are normal in $L_0$. If $\pi_i(U)=T_i$, then
   $$
          \pi_i(U\cap N_j)\supseteq\pi_i([U,N_j])=[T_i,T_i]=T_i
   $$
   by perfectness. The final intersection is supported only at $i$ and still projects onto $T_i$, so it is the entire factor. This puts every $T_i$ in $L_0$, contrary to $L_0<M$ by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement).

2. **A pair that detects a link.** For one linked pair $i,j$ let $\bar\phi_{ij}$ be the letter bijection induced by $\phi_{ij}$ in [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). Take $x\in\Omega_i$ and $y=x^{\bar\phi_{ij}}\in\Omega_j$ moved by some $m\in T_j$. Such a pair exists by faithfulness.

   If $(x,y)^m=(x,y)^p$ for $p\in P_0$, then $p$ preserves both blocks and fixes $x$. As $p$ normalizes $L_0$, it preserves the graph of $\phi_{ij}$ on the two factors. Compatibility with composition makes its letter actions intertwine $\bar\phi_{ij}$. Thus $p$ fixes $y$, a contradiction. The orbit of $(x,y)$ is moved by $m$. $\blacksquare$

---

<a id="3_labels/6_simple::lem::proper"></a>`lem::proper` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Pairs and one ordering).**

Suppose the projections are proper and nontrivial and $M$ preserves every $P_0$-orbit on $\Omega^2$. Then the domains are natural alternating domains. Under these hypotheses any ordering of the letters of one block has a $P_0$-orbit of size at most $r\mathfrak q_b^{512}$, and $M$ moves this orbit.

**Proof.**

Preservation means that on each ordered pair the effect of any $m\in M$ can be reproduced by some $p\in P_0$. On an element domain take $(x,x)$ for $x\in L_i$. Every conjugate by $T_i$ then lies in $L_i$, since the reproducing $p$ must preserve the block and hence normalize $L_i$. This contradicts simplicity. It also treats $A_5$ and $A_6$.

On a natural domain fix a block $i$ of size $a\ge7$ and let $D\le S_a$ be the action of its stabilizer in $P_0$. It normalizes the permutation image of $L_i$, so $A_a\not\le D$. Every pair of distinct letters of this block can be sent to every other such pair by $T_i$. The reproducing element must preserve the block. Thus $D$ is doubly transitive and in particular primitive.

The primitive-order alternative of [YCLGroups](../references.md#references::ref::YCLGroups) gives $\log |D|\le512\log^2 a$. Indeed a product action with at least two coordinates preserves Hamming distance and an action on $k$-subsets with $2\le k\le v/2$ preserves intersection sizes. Both contradict double transitivity. The natural alternative would contain $A_a$, and the Mathieu exceptions satisfy the bound even using $24!$.

An ordering has $|D|$ images inside this block and the same number in each of the $r$ blocks by [projection](#3_labels/6_simple::lem::projection). Its orbit therefore has size $r|D|\le r\mathfrak q_b^{512}$, since $a\le b$. An even permutation outside $D$ sends the ordering outside that orbit. Reproducing all its entries would force agreement on the entire block. $\blacksquare$

---

<a id="3_labels/6_simple::prop::nonabelian"></a>`prop::nonabelian` << [def::factors](#3_labels/6_simple::def::factors), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Descent at a nonabelian layer).**

A strict certificate can be computed in $(\mathfrak q_b N)^{O(1)}$ time without computing the projections of $L_0$.

**Proof.**

Use [projection](#3_labels/6_simple::lem::projection) to form the letter action. Test a completed $P_0$-orbit by asking whether some generator of $M$ moves it. If so, the orbit itself is a mark by [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement).

1. Enumerate and test all $P_0$-orbits on $\Omega^2$, including the repeated pairs. Together they contain $|\Omega|^2$ pairs.
2. On natural alternating domains also start with one ordering of one block. Traverse its $P_0$-orbit by generators. If the number of distinct tuples exceeds $r\mathfrak q_b^{512}$, discard the entire search on this ordering. Test the orbit only if the traversal completes within the bound.
3. If neither search produced a mark, [links](#3_labels/6_simple::lem::links) rules out full projections and [proper](#3_labels/6_simple::lem::proper) rules out proper nontrivial projections, including when the bound was exceeded. All projections are therefore trivial. Use [trivial](#3_labels/6_simple::lem::trivial).

The ordering has length at most $b$. The traversal stores at most one tuple beyond its limit and never lists all possible orderings in advance. The last case uses at most $|\Omega|$ pairs on two copies. Pulling the generator actions back to $R$ gives the stated cost. $\blacksquare$
