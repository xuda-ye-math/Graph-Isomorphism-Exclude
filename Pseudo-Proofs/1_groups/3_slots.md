---
namespace: 1_groups/3_slots
imports:
  - 1_actions.md
  - 2_algorithms.md
---

# Simple modules and their tensor factors

To distinguish two groups of labelings we will construct an explicit orbit of linear forms on an elementary abelian section. One nonzero form suffices. We may therefore follow a single summand at each split, provided we account for the index of its stabilizer and the degree of its field of definition. The permutation origin of this section will control the sizes of its simple factors even in modular characteristic.

<a id="1_groups/3_slots::def::leaf"></a>`def::leaf` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Definition (Homogeneous leaf).**

Start with a nonzero simple $\mathbb F_p \Gamma$-module $V$ of dimension $u$ given by generator matrices. A genuine representation respects all relations, although distinct elements may give the same matrix. A projective representation respects multiplication up to a nonzero scalar.

Over a finite extension $E$ let $X$ be absolutely simple for the current subgroup $Y$, with representation $\rho$ and $\delta=\dim_E X$. Choose a chief series
$$
       1=Y_0\triangleleft Y_1\triangleleft\cdots\triangleleft Y_c=Y,
       \qquad M_{\ell}=Y_{\ell}/Y_{\ell-1},\qquad \mathscr A_{\ell}=\operatorname{span}_E\rho(Y_{\ell}).
$$
Every term is normal in $Y$. Call this a homogeneous leaf if every $\mathscr A_{\ell}$ has center $E$.

---

<a id="1_groups/3_slots::lem::split"></a>`lem::split` << [def::leaf](#1_groups/3_slots::def::leaf), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Lemma (Descent to summands).**

Starting with $V$, one reaches homogeneous leaves by passing to the endomorphism field $E_0$, extending scalars and selecting summands. Each split has $z\ge2$ summands of equal dimension permuted transitively. Along a path to a leaf,
$$
                 E\otimes_{E_0}V\longrightarrow X,\qquad [\Gamma:Y]\le u,\qquad \delta[E:\mathbb F_p]\le u .
$$
The arrow is a $Y$-equivariant surjection. A split can be implemented with polynomial work in the original data, given a presentation of the current subgroup on the original points.

**Proof.**

Use the endomorphism field and chief algebra construction of [YCLSlots](../references.md#references::ref::YCLSlots). For a simple module the commuting division ring is a finite field. Over that field the action algebra is the full matrix algebra, so the module is absolutely simple. Each restriction to $Y_{\ell}$ is semisimple, since the sum of the translates of a simple submodule is the whole absolutely simple module. Compute $\mathscr A_{\ell}$ by linear closure under the generators. If the center has dimension $z>1$, the group permutes its primitive idempotents transitively. Indeed, a sum over any nonempty proper orbit would give a nonzero idempotent projecting onto a proper submodule.

The simple center factors are isomorphic fields of a common degree $e$, and $e$ divides $z$. Over one such extension the center splits into $z$ copies of the field. Their projections decompose the space. Absolute simplicity again implies transitivity, also over the algebraic closure. A proper nonzero invariant subspace of one summand for its stabilizer would give one in every summand by transport. Their direct sum is impossible. Each summand is therefore absolutely simple for its stabilizer.

The subgroup index is $z$, the dimension falls by $z$ and the field degree rises by at most $z$. Composing the summand projections after scalar extension gives the surjection. Multiplying along a path proves both bounds. The field arithmetic and the projections are computed by the algorithms of [YCLSlots](../references.md#references::ref::YCLSlots). The restricted permutation generators are computed and compressed by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus). The matrices on a summand are computed from the actual generating permutations and changes of basis. $\blacksquare$

---

<a id="1_groups/3_slots::def::slots"></a>`def::slots` << [def::leaf](#1_groups/3_slots::def::leaf)

**Definition (Slots and minimum indices).**

At a homogeneous leaf, an active layer is one for which the tensor factor from $C_{\mathscr A_{\ell}}(\mathscr A_{\ell-1})$ has dimension $d_{\ell}>1$ on its natural module. An active nonabelian layer is a direct product of isomorphic nonabelian simple groups. Each occurrence of such a simple group gives a **slot** $\nu$, with group $T_\nu$ and factor dimension $e_\nu$. Put
$$
      \mu(T)=\min_{J<T}[T:J],\qquad \Sigma=\sum_\nu\log\mu(T_\nu).
$$
The sum counts each slot once in the original leaf, before any tensor power. An empty product is one and an empty sum is zero.

---

<a id="1_groups/3_slots::prop::tensor"></a>`prop::tensor` << [def::leaf](#1_groups/3_slots::def::leaf), [def::slots](#1_groups/3_slots::def::slots), [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action)

**Proposition (Projective factors of a homogeneous leaf).**

The leaf admits computable tensor coordinates with
$$
        X\simeq\bigotimes_{\ell\in I} X_{\ell}
                 \ \otimes\ \bigotimes_\nu X_\nu,\qquad
        \prod_{\ell\in I} d_{\ell}\prod_\nu e_\nu=\delta,
$$
where $I$ indexes the active elementary abelian layers and $d_{\ell}=\dim_E X_{\ell}$. In the second product every $e_\nu=\dim_E X_\nu\ge2$. The action is a tensor product up to scalar, with permutations of the nonabelian slots within each layer.

1. On $X_{\ell}$ the elementary abelian layer $M_{\ell}$ has $d_{\ell}^2$ projective lifts forming a basis of the matrix algebra. The induced projective group normalizes the projective image of $M_{\ell}$.
2. On $X_\nu$ the projective action of $T_\nu$ is faithful and absolutely simple. Lifts span the matrix algebra. The slot stabilizer acts projectively through the normalizer of this copy of $T_\nu$.

**Proof.**

We give the tensor construction of [YCLSlots](../references.md#references::ref::YCLSlots) in the coordinates of [leaf](#1_groups/3_slots::def::leaf). Each $\mathscr A_{\ell}$ is semisimple by the restriction argument in [split](#1_groups/3_slots::lem::split). Its center is $E$, so over the finite field $E$ it is a split full matrix algebra. Put $\mathscr B_{\ell}=C_{\mathscr A_{\ell}}(\mathscr A_{\ell-1})$. A simple $\mathscr A_{\ell}$-module restricts to copies of the natural $\mathscr A_{\ell-1}$-module. Evaluation identifies it with the tensor product of that natural module and its multiplicity space. The algebra $\mathscr B_{\ell}$ acts as the full matrix algebra on the second space. Thus
$$
          \mathscr A_{\ell}=\mathscr A_{\ell-1}\otimes_E \mathscr B_{\ell},\qquad \mathscr A_0=E,\qquad
          \mathscr A_c=\operatorname{End}_E(X).
$$
The last equality uses absolute simplicity. Conjugation by $Y$ preserves each algebra. On $\mathscr B_{\ell}$ it is implemented by an invertible matrix unique up to scalar. Since $Y_{\ell-1}$ centralizes $\mathscr B_{\ell}$, the projective action of $Y_{\ell}$ factors through $M_{\ell}$.

For $x\in M_{\ell}$ choose one implementing matrix $b_x\in \mathscr B_{\ell}^\times$. Products $b_x b_y$ are scalar multiples of $b_{xy}$. If $g\in Y_{\ell}$ represents $x$, then $\rho(g)$ and $b_x$ induce the same conjugation on $\mathscr B_{\ell}$. Their quotient lies in the centralizer $\mathscr A_{\ell-1}$ in $\mathscr A_{\ell}$. Consequently
$$
         \mathscr A_{\ell}=\operatorname{span}_E\rho(Y_{\ell})
         \subseteq \mathscr A_{\ell-1}\otimes_E
                   \operatorname{span}_E\{b_x:x\in M_{\ell}\}.
$$
Hence the lifts span $\mathscr B_{\ell}$. Discard the one-dimensional factors. For each remaining layer the projective kernel in $M_{\ell}$ is invariant under $Y$ because $Y$ normalizes both algebras. Minimal normality leaves two possibilities. The entire layer cannot be the kernel, since scalar lifts would span only $E$. The projective action is therefore faithful.

1. **Elementary layers.** Conjugation by $b_y$ multiplies each $b_x$ by a scalar. For fixed $x$ the scalar is a character in $y$ since scalar changes of the conjugating matrices cancel. If two characters agree, the quotient of the corresponding lifts commutes with their whole span, hence is scalar. Faithfulness forces equal indices.

   The distinct characters imply independence. In a shortest nonzero linear dependence choose two terms and a conjugating matrix that distinguishes their characters. Conjugate and subtract the first eigenvalue times the original relation. One term disappears and the other survives, contradicting minimality. The spanning lifts thus form a basis, giving $|M_{\ell}|=\dim_E \mathscr B_{\ell}=d_{\ell}^2$.

2. **Simple factors.** For $M_{\ell}=\prod_\nu T_\nu$ let $D_\nu$ be the span of the lifts of $T_\nu$. This is a unital algebra. Lifts from two distinct factors commute up to scalar. For fixed lift in one factor these scalar commutators give a character of the other, trivial by perfectness. Thus the $D_\nu$ commute and together generate $\mathscr B_{\ell}$.

   The center of $D_\nu$ centralizes all of $\mathscr B_{\ell}$ and is $E$. If $D_\nu$ had a nonzero radical, its product with the algebra generated by the other factors would be a nonzero nilpotent two-sided ideal in $\mathscr B_{\ell}$. Indeed those factors commute with the radical, and the product contains the radical since all factors contain the identity. This is impossible. Over $E$ each $D_\nu$ is therefore a split full matrix algebra. Multiplication maps their tensor product onto $\mathscr B_{\ell}$ and is injective because the source is simple.

   Each natural module $X_\nu$ has dimension at least two by projective faithfulness. The spanning assertion persists under scalar extension, giving absolute simplicity. Conjugation permutes the $T_\nu$ and the corresponding $D_\nu$ within the layer.

Tensoring the implementing matrices and permuting the indicated factors gives the same conjugation as $\rho$ on every factor algebra. They generate $\operatorname{End}_E(X)$, so the two actions agree up to a scalar. An element stabilizing a factor normalizes the corresponding projective image. Taking dimensions gives the claimed product.

For the computation use [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus) to find each $T_\nu$ and its preimage in $Y_{\ell}$. For $g$ in this preimage representing $x\in T_\nu$ we have $\rho(g)=a_g b_x$ with $a_g\in \mathscr A_{\ell-1}^{\times}$. The action algebra of the preimage contains $\mathscr A_{\ell-1}$ and $\rho(g)$, so it contains $b_x$ as well. Thus it is exactly $\mathscr A_{\ell-1}\otimes_E D_\nu$. Taking the centralizer of $\mathscr A_{\ell-1}$ inside this algebra isolates $D_\nu$.

Linear closure on generators, the module calculations of [split](#1_groups/3_slots::lem::split) and linear equations for intertwiners suffice. No large simple group is enumerated. $\blacksquare$

---

<a id="1_groups/3_slots::def::source"></a>`def::source` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [def::leaf](#1_groups/3_slots::def::leaf)

**Definition (Permutation source).**

A permutation source on $b\ge1$ points starts from an elementary abelian section $A/B$ with $A,B$ normal in a permutation group $R\le S_b$. The action is conjugation. Allowed operations are subgroup restriction, passage to an image of the acting group, invariant subspaces, quotients, finite sums of copies and extension or restriction of scalars. All copies come from the same section. After passage to an image, lift each further subgroup to its full inverse image on the original $b$ points. A permutation presentation of $\Gamma$ alone gives no such promise on the module.

---

<a id="1_groups/3_slots::prop::sourced"></a>`prop::sourced` << [def::source](#1_groups/3_slots::def::source), [def::slots](#1_groups/3_slots::def::slots)

**Proposition (Cost of a permutation source).**

For a simple module with a permutation source on $b$ points, every leaf in [split](#1_groups/3_slots::lem::split) satisfies
$$
                               \Sigma=O(\log(b+2)).
$$
This conclusion allows $p$ to divide the group order.

**Proof.**

The endomorphism field $E_0$ acts on the same additive space. Explicitly, multiplication gives an equivariant surjection $E_0\otimes_{\mathbb F_p}V\to V$ with the new scalar action on the target. Each subsequent projection is equivariant for the chosen summand stabilizer, so restriction, extension and projection preserve the source. The leaf still has a source on $b$ points.

Apply the first estimate of [YCLSlots](../references.md#references::ref::YCLSlots) for a module from a normal section once to the whole leaf. Each active nonabelian layer $M_\ell\simeq T_\ell^{m_\ell}$ contributes $m_\ell$ slots in [tensor](#1_groups/3_slots::prop::tensor). Thus
$$
           \Sigma=\sum_{\ell}m_\ell\log\mu(T_\ell)=O(\log(b+2)),
$$
where the sum runs over these layers before forming any tensor power. $\blacksquare$

---

<a id="1_groups/3_slots::lem::letters"></a>`lem::letters` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [def::slots](#1_groups/3_slots::def::slots), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Lemma (Short domains for a simple group).**

Let $T$ be a nonabelian simple section of a group in $\widehat\Gamma_t$. Write $\Delta(T)$ for its letter domain. For $T\simeq A_j$ with $j\ge7$ one can use its $j\le t$ natural letters. In all other cases
$$
        \log|\operatorname{Aut}(T)|=O(\log^2\mu(T)),\qquad
        |T|\le\mathfrak q_t^{O(1)} .
$$
Use the elements of $T$ as letters in these cases. On a permutation presentation all these domains and the bijections associated with specified isomorphisms can be computed in $(\mathfrak q_t N)^{O(1)}$ time. Identity maps and composites induce the corresponding identity maps and composites of bijections.

**Proof.**

By [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections) the simple section embeds in $S_t$. A nontrivial orbit gives $\mu(T)\le t$. In the alternating case $\mu(A_j)=j$. Apply the simple-order and automorphism bounds of [YCLGroups](../references.md#references::ref::YCLGroups) in the other cases, including $A_5$ and $A_6$. The automorphism bound also follows from two-generation once the order is bounded.

Use the effective letter construction in [YCLGroups](../references.md#references::ref::YCLGroups). On an element domain enumerate by the generators and evaluate maps on the list. On natural letters every automorphism of $A_j$ comes from $S_j$ and the centralizer on these letters is trivial. To implement a given isomorphism try the images of one letter and propagate using the paired generators. The unique successful bijection is independent of the propagation order. Uniqueness proves compatibility with composition, while for element domains this follows directly by evaluation. $\blacksquare$
