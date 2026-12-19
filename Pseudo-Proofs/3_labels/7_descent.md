---
namespace: 3_labels/7_descent
imports:
  - 1_rows.md
  - 2_parents.md
  - 5_abelian.md
  - 6_simple.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
---

# Comparing an arbitrary number of rows

The labels supply the small parameter. The number of rows determines how many copies of a local object we write down, but need not be included in the parameter of the group algorithm.

<a id="3_labels/7_descent::thm::descent"></a>`thm::descent` << [3_labels/1_rows::def::row](1_rows.md#3_labels/1_rows::def::row), [3_labels/2_parents::def::parent](2_parents.md#3_labels/2_parents::def::parent), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Theorem (Multiple labeling cosets).**

On a $b$-point set, the complete transporter of two explicit colored multisets of labeling cosets can be computed in
$$
                       2^{O(\log^2(b+2))}N^{O(1)}
$$
deterministic bit operations. The rows may have different groups given on the common label set. No bound on the number of rows or the ranks of the groups is assumed. Both self groups can be found within the same bound, even on a negative pair.

**Proof.**

Apply [batches](1_rows.md#3_labels/1_rows::lem::batches). In one nonempty batch of equal size start with $R=S_b$ and all bijections. Suppose the current answer is exact at $R$. If $\Theta<R$, compute the quotient of [supplement](5_abelian.md#3_labels/5_abelian::lem::supplement). A minimal normal subgroup is a direct product of isomorphic simple groups. For an elementary abelian layer construct the certificate of [affine](5_abelian.md#3_labels/5_abelian::prop::affine). In every remaining case use [nonabelian](6_simple.md#3_labels/6_simple::prop::nonabelian). Compute $J$ and the new answer by [step](2_parents.md#3_labels/2_parents::prop::step). A rejection is permanent because any solution for $\Theta$ induces a solution for $J$. Otherwise replace $R$ by $J$.

Each proper inclusion has index at least two. There are at most $\log(b!)$ steps, and at termination $R=\Theta$. By induction the answer at termination is exactly the answer for the original batch. Intersect the batch answers in $S_b$. Two self-comparisons give both automorphism groups even if no match exists.

Let $m_0$ count the input rows before batching. Adding binary multiplicities increases their bit length by at most $\lceil\log(m_0+1)\rceil$. Retain only the new overgroup and the answer, both compressed on $b$ points. Rebuild the parents from the original rows of the batch. There are at most $m_0$ records and at most $m_0$ copies of the mark domain, one per occupied parent.

Each copy and its action have length $(\mathfrak q_b N)^{O(1)}$ in the original $N$. A subgroup of $S_b$ acts on the copies, so the parameter stays $\max(5,b)$ regardless of their number or the tuple lengths. By [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting), one absolute exponent $C$ suffices for every step and every batch intersection. With at most $m_0$ batches the total cost is bounded by
$$
        (m_0+1)(1+\log(b!))(\mathfrak q_b N)^C
        =2^{O(\log^2(b+2))}N^{O(1)}.\qquad\blacksquare
$$
