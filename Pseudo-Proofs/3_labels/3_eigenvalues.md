---
namespace: 3_labels/3_eigenvalues
imports:
  - ../1_groups/1_actions.md
  - ../1_groups/3_slots.md
---

# Orders of scalars on permutation sections

A short orbit of lines can conceal a large orbit of vectors. In the application the vector space is a section of a permutation group. This extra information bounds the scalars in a way the order of an arbitrary permutation cannot.

<a id="3_labels/3_eigenvalues::def::section"></a>`def::section` << [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action), [1_groups/3_slots::def::source](../1_groups/3_slots.md#1_groups/3_slots::def::source)

**Definition (Conjugation over the prime field).**

Let $B\trianglelefteq A\le S_b$ with $A/B$ elementary abelian of exponent $p$, and let $g\in S_b$ normalize both $A$ and $B$. Use the linear action on $V=A/B$ induced by $x^g=g^{-1}xg$. We allow $p$ to divide the order of $g$. A zero-dimensional section has no eigenvalues.

---

<a id="3_labels/3_eigenvalues::lem::eigen"></a>`lem::eigen` << [def::section](#3_labels/3_eigenvalues::def::section)

**Lemma (Orders on the conjugation section).**

Every eigenvalue on $V$ over $\overline{\mathbb F}_p$ has multiplicative order at most $b^2$. The same holds for the dual and after field extension.

**Proof.**

1. **A lift preserving a Sylow subgroup.** Choose $U\in\operatorname{Syl}_p(A)$. The index $[A:UB]$ divides $[A:U]$ and is a power of $p$, so $UB=A$. By Sylow conjugacy choose $a\in A$ with $U^a=U^{g^{-1}}$. Then $s=ag$ normalizes $U$. Inner conjugation by $A$ acts trivially on the abelian quotient, so $s$ and $g$ agree on $V$.

2. **Layers in a matrix algebra.** Regard permutations as matrices on $W=\mathbb F_p^b$. In the algebra spanned by $U$ let $I$ be the span of the differences $u-1$ for $u\in U$. It is an ideal stable under conjugation by $s$. A $p$-group acting on a nonzero finite vector space in characteristic $p$ has a nonzero fixed vector. Indeed the fixed vectors have cardinality divisible by $p$ by orbit counting, and include zero. Iterating on quotients gives a common unitriangular basis. Thus $I^b=0$.

   Put $U_i=U\cap(1+I^i)$ for $i\ge1$. These are subgroups, since multiplication preserves $1+I^i$ and inverses are given by a finite geometric sum. We have $U_1=U$, $U_b=1$. The map
   $$
              U_i\longrightarrow I^i/I^{i+1},
              \qquad u\longmapsto u-1+I^{i+1}
   $$
   is additive on products because $(u-1)(v-1)\in I^{2i}\subseteq I^{i+1}$. Its kernel is $U_{i+1}$ and it is equivariant for $s$.

3. **Passing to the quotient.** The images $U_iB/B$ filter $V$. Each successive factor is a quotient of $U_i/U_{i+1}$ and hence a subquotient of the conjugation action on $\operatorname{End}(W)$. Indeed the injection in the previous paragraph is into an elementary abelian group, where additive subgroups are $\mathbb F_p$-subspaces. Characteristic polynomials multiply along an invariant filtration. Every eigenvalue on $V$ therefore occurs on the matrix space.

4. **Using the two matrix indices.** On the matrix space conjugation is a tensor product of the permutation action and its dual. Triangularize over the algebraic closure. Its diagonal entries are ratios of eigenvalues of $s$ on $W$, even if $s$ is not semisimple. An eigenvalue contributed by a cycle of length $l$ satisfies $\alpha^l=1$. Each ratio has order dividing the least common multiple of two lengths and hence at most $b^2$. Inverting the eigenvalues or extending scalars does not increase their orders. $\blacksquare$

---

<a id="3_labels/3_eigenvalues::cor::scalar"></a>`cor::scalar` << [def::section](#3_labels/3_eigenvalues::def::section), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Corollary (From a line to a form).**

Let $R\le S_b$ normalize $A$ and $B$. For a finite extension $E/\mathbb F_p$ take a nonzero $f\in\operatorname{Hom}_{\mathbb F_p}(V,E)$, with $(f^g)(v)=f(v^{g^{-1}})$. If the $E$-line $Ef$ has $s$ images under $R$, one can obtain a nonzero $\mathbb F_p$-valued linear form having at most $b^2s$ images.

**Proof.**

The line stabilizer acts through a finite subgroup of $E^\times$. A generator of this cyclic image is an eigenvalue of a single element acting on $E\otimes_{\mathbb F_p}V^*$. By [eigen](#3_labels/3_eigenvalues::lem::eigen) the image has order at most $b^2$. The orbit of the vector $f$ thus has at most $b^2s$ elements. Choose one basis vector of $V$ on which $f$ is nonzero and an $\mathbb F_p$-coordinate of $E$ nonzero on that value. Composing $f$ with this coordinate commutes with the action on arguments. The resulting orbit is an image of the orbit of $f$. $\blacksquare$
