---
namespace: 3_labels/4_orbits
imports:
  - 3_eigenvalues.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/3_slots.md
---

# A short spanning orbit of linear forms

One form will supply all the hyperplanes used to record a translation. We first find its direction over an extension field, then bound the extra cost of specifying an actual form over the prime field.

<a id="3_labels/4_orbits::def::chief"></a>`def::chief` << [3_labels/3_eigenvalues::def::section](3_eigenvalues.md#3_labels/3_eigenvalues::def::section), [1_groups/3_slots::def::source](../1_groups/3_slots.md#1_groups/3_slots::def::source), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (Elementary abelian chief factor).**

Let $R\le S_b$ with $B<A$ both normal in $R$, and let $V=A/B$ be a nonzero elementary abelian minimal normal subgroup of $R/B$. Write $u=\dim_{\mathbb F_p} V$. A subspace invariant under conjugation by $R$ lifts to a normal subgroup between $B$ and $A$. Thus $V$ is simple as an $\mathbb F_p R$-module.

Also $p\le b$ and $u\le\log(b!)$, since $p^u$ divides $|R|$.

---

<a id="3_labels/4_orbits::lem::line"></a>`lem::line` << [def::chief](#3_labels/4_orbits::def::chief), [1_groups/3_slots::def::leaf](../1_groups/3_slots.md#1_groups/3_slots::def::leaf), [1_groups/3_slots::def::slots](../1_groups/3_slots.md#1_groups/3_slots::def::slots), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (One tensor line).**

Follow one path of [split](../1_groups/3_slots.md#1_groups/3_slots::lem::split) from $V$ to a homogeneous leaf $X$ of dimension $\delta$ over $E$ for $Y\le R$. In $(\mathfrak q_b N)^{O(1)}$ time one can find an $E$-line in $X^*$ whose $Y$-orbit has size $\mathfrak q_b^{O(1)}$.

**Proof.**

If $\delta=1$ take the whole dual. Otherwise use [tensor](../1_groups/3_slots.md#1_groups/3_slots::prop::tensor) and fix all the nonabelian slot names. The cost in index is at most $\lfloor\log \delta\rfloor!$ since each slot has dimension at least two. The resulting subgroup acts projectively on the separate factors. Each choice of one line in each dual factor gives a line of pure tensors. We bound the number of possible images of the separate choices.

1. **An elementary abelian layer.** Its projective image has order at most
   $$
                   |\operatorname{Aut}(M_\ell)|\,|M_\ell| .
   $$
   In fact the kernel of the conjugation action on $M_\ell$ scales each basis matrix $b_x$ by a scalar $c_x$. The relation $b_xb_y\in E^\times b_{xy}$ gives $c_xc_y=c_{xy}$. There are at most $|M_\ell|$ such characters, and a trivial character centralizes the entire matrix algebra, leaving only a scalar matrix. Now $|M_\ell|=d_\ell^2$ and a basis of $M_\ell$ has at most $\log |M_\ell|$ members. The logarithm of the displayed bound is $O(\log^2 d_\ell)$. Choose any dual line.

2. **A simple slot.** Its projective normalizer injects into $\operatorname{Aut}(T_\nu)$. Indeed a centralizing projective element gives a character on the lifts by the calculation above. Perfectness makes the character trivial, and the lifts span the full matrix algebra. Outside $T_\nu\simeq A_j$ with $j\ge7$, [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters) bounds the logarithm of the orbit of any dual line by $O(\log^2\mu(T_\nu))$.

3. **A large alternating slot.** For $T_\nu\simeq A_j$, $j\ge7$, use the constructive alternating-line proposition of [YCLSlots](../references.md#references::ref::YCLSlots). Choose a dual line fixed by the alternating group off a set of $s_\nu\le32\log e_\nu$ letters. Among the sizes $s$ for which the complement is empty or has at least five letters and such a line exists, minimize $2^s\binom{j}{s}$. The cited proposition bounds the minimum by $e_\nu^{32}$.

   Its orbit under the inner alternating action has size at most $j^{s_\nu}$. The projective normalizer injects into $S_j$ and contains this inner action, so the orbit under the normalizer has size at most $2j^{s_\nu}$. The current slot image need only be a subgroup of the normalizer. This argument does not assume that the whole inner action occurs in that subgroup.

A subgroup fixing all the selected lines fixes their tensor line. Hence the index for the slot names times the product of the orbit bounds suffices. The tensor dimensions multiply to $\delta$, and $j\le b$ by [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). The logarithm of the resulting bound is at most
$$
             O\big((\log \delta)^2+\Sigma^2+\log(b+2)\log \delta\big).
$$
Here [sourced](../1_groups/3_slots.md#1_groups/3_slots::prop::sourced) gives $\Sigma=O(\log(b+2))$ on the original leaf, and $\delta\le u$. This proves the claim. The construction uses the given permutation source $A/B$ and applies in modular characteristic. Only a single path of explicit matrix computations and the stated alternating-line constructions are needed. $\blacksquare$

---

<a id="3_labels/4_orbits::thm::orbit"></a>`thm::orbit` << [def::chief](#3_labels/4_orbits::def::chief), [3_labels/3_eigenvalues::def::section](3_eigenvalues.md#3_labels/3_eigenvalues::def::section), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Theorem (A short orbit spanning the dual).**

One can find and list an $R$-orbit $\mathcal L\subseteq V^*\setminus\{0\}$ in $(\mathfrak q_b N)^{O(1)}$ bit operations with
$$
                   |\mathcal L|\le\mathfrak q_b^{O(1)},\qquad
                   \operatorname{span}_{\mathbb F_p}\mathcal L=V^* .
$$

**Proof.**

1. **Pull the line back.** Let $E_0$ be the endomorphism field at the start of [split](../1_groups/3_slots.md#1_groups/3_slots::lem::split). Regard $V$ over $E_0$. Extend the successive projections along the chosen path to the final field $E$ and compose them. Each is surjective onto the chosen summand and equivariant for the final subgroup $Y$. They give a $Y$-equivariant surjection
   $$
                          E\otimes_{E_0}V\longrightarrow X .
   $$
   The image of $1\otimes V$ spans $X$ over $E$. Pull back a nonzero form on the line of [line](#3_labels/4_orbits::lem::line) and restrict it to $1\otimes V$. The result is a nonzero $\mathbb F_p$-linear map $f:V\to E$.

2. **Count the actual forms.** Pullback and restriction commute with $Y$ and preserve scalar multiples. The orbit of $Ef$ under $Y$ has size at most the leaf bound. For a set $D$ of right coset representatives of $Y$ in $R$ we have $(Ef)^R=\bigcup_{g\in D}((Ef)^Y)^g$. Thus [scalar](3_eigenvalues.md#3_labels/3_eigenvalues::cor::scalar) gives a nonzero prime-field form whose orbit $\mathcal L$ satisfies
   $$
           |\mathcal L|\le b^2[R:Y]\,|(Ef)^Y|
                \le b^2u\,\mathfrak q_b^{O(1)}
                =\mathfrak q_b^{O(1)}.
   $$
   Here $u\le\log(b!)$. The factor $b^2$ bounds the order of the cyclic scalar image of the line stabilizer. We need only a prime-field coordinate nonzero on one value of $f$ to start the traversal.

3. **List the orbit.** Use the generator matrices from [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) to traverse the orbit of this last form. Each step uses only prime-field linear algebra. Its nonzero invariant span must be $V^*$, since the annihilator of a proper nonzero invariant span would be a proper nonzero invariant subspace of $V$. The field degree and subgroup index throughout are bounded by $u$. This gives the claimed deterministic cost. $\blacksquare$
