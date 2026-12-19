---
namespace: 3_labels/5_abelian
imports:
  - 2_parents.md
  - 4_orbits.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
---

# Chief factors and affine hyperplanes

To refine an overgroup $R$, it suffices to distinguish one proper subgroup containing $\Theta$. A suitable chief factor isolates the first place where $\Theta$ needs help to generate $R$.

<a id="3_labels/5_abelian::def::quotient"></a>`def::quotient` << [3_labels/2_parents::def::parent](2_parents.md#3_labels/2_parents::def::parent), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (The first supplemented layer).**

Suppose $\Theta<R\le S_b$. Take a chief series $1=R_0<\cdots<R_c=R$ with all terms normal in $R$. Let $i$ be least with $\Theta R_i=R$. Define
$$
    K=R/R_{i-1},\qquad M=R_i/R_{i-1},\qquad
    P_0=\Theta R_{i-1}/R_{i-1},\qquad L_0=M\cap P_0.
$$
Write $\pi:R\to K$ for this quotient. Here $M$ denotes the chief factor, while $N$ continues to measure input size.

---

<a id="3_labels/5_abelian::lem::supplement"></a>`lem::supplement` << [def::quotient](#3_labels/5_abelian::def::quotient), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (A sufficient mark).**

We have $P_0<K$, $K=P_0M$, $L_0<M$ and $L_0\trianglelefteq P_0$. The groups and quotient maps are computable in $(\mathfrak q_b N)^{O(1)}$ bit operations. A small explicit $K$-object fixed by $P_0$ and moved by some element of $M$ gives a certificate of strict descent.

**Proof.**

Minimality of $i$ gives $P_0<K$. The choice of $i$ gives $K=P_0M$. If $M\le P_0$ then $P_0=K$, so $L_0<M$. Since $M$ is normal in $K$, $P_0$ normalizes $L_0$.

Find the series by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus), testing $\Theta R_i=R$ by generating the product and comparing orders. Restrict the quotient homomorphism $R\to R/R_i$ to $\Theta R_{i-1}$. Its kernel is $R_i\cap\Theta R_{i-1}$ and contains $R_{i-1}$. Modulo $R_{i-1}$ it gives $L_0$. The groups and maps therefore require only polynomial time in the original degree and generator data. For the mark use
$$
                   J=\pi^{-1}(\operatorname{Stab}_K(Z)).
$$
This contains $\Theta$ and misses a lift of the specified element of $M$. The generator actions pull back along $\pi$. $\blacksquare$

---

<a id="3_labels/5_abelian::prop::affine"></a>`prop::affine` << [def::quotient](#3_labels/5_abelian::def::quotient), [3_labels/2_parents::def::mark](2_parents.md#3_labels/2_parents::def::mark), [3_labels/4_orbits::def::chief](4_orbits.md#3_labels/4_orbits::def::chief), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Proposition (Descent at an elementary abelian layer).**

If $M$ is elementary abelian, a certificate of strict descent with $J=\pi^{-1}(P_0)$ can be constructed in $(\mathfrak q_b N)^{O(1)}$ deterministic bit operations.

**Proof.**

1. **Coordinates.** Since $M$ centralizes $L_0$ and $P_0$ normalizes it, [supplement](#3_labels/5_abelian::lem::supplement) gives $L_0\trianglelefteq K$. As $M$ is minimal normal and $L_0<M$, we have $L_0=1$. Thus $P_0$ itself is a complement.

   $M$ has exponent $p$ for a prime $p$. Write it as an additive row space $V$ over $\mathbb F_p$, with $n_x\in M$ corresponding to $x\in V$. Each $g\in K$ has a unique expression $g=y n_{a_g}$ with $y\in P_0$. Put $n_{xD_g}=y^{-1}n_x y$. Then
   $$
       P_0 n_xg=P_0 n_{xD_g+a_g},\qquad
       D_{gh}=D_gD_h,\qquad a_{gh}=a_gD_h+a_h .
   $$
   Use the generators from $\Theta$ for the linear action and from $R_i$ for translations. They generate $R$, and the prescriptions agree on overlaps since $L_0=1$. The denominator acts trivially. Constructive membership and [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) therefore compute these maps on the original generators without searching for a complement.

2. **A set of equations.** Use [orbit](4_orbits.md#3_labels/4_orbits::thm::orbit) for this chief factor with its conjugation action. Write each $\lambda\in\mathcal L$ as a column, so evaluation is $x\lambda$ and the dual action sends $\lambda$ to $D_g^{-1}\lambda$. On $\Omega=\mathcal L\times\mathbb F_p$ put
   $$
          (\lambda,c)^g=
          \big(D_g^{-1}\lambda,\ c+a_gD_g^{-1}\lambda\big).
   $$
   This is the action carrying the equation $x\lambda=c$ to the equation satisfied by $xD_g+a_g$. For two successive elements the increment of the second coordinate is
   $$
           a_gD_g^{-1}\lambda+a_hD_h^{-1}D_g^{-1}\lambda
                  =(a_gD_h+a_h)D_{gh}^{-1}\lambda.
   $$
   This proves the right action law on every pair in $\Omega$.

3. **The mark.** Put $Z(x)=\{(\lambda,x\lambda):\lambda\in\mathcal L\}$. The displayed formulas give $Z(x)^g=Z(xD_g+a_g)$. Equality $Z(x)=Z(y)$ implies $(x-y)\lambda=0$ for every $\lambda$, hence $x=y$ by the spanning assertion. It follows that the stabilizer of $Z(0)$ is precisely $P_0$. Use [supplement](#3_labels/5_abelian::lem::supplement). The domain size is $p|\mathcal L|\le\mathfrak q_b^{O(1)}$ since $p\le b$. The prime here records a section of $R$. A later comparison of these subsets chooses its own auxiliary prime. $\blacksquare$

---

<a id="3_labels/5_abelian::rem::index"></a>`rem::index` << [def::quotient](#3_labels/5_abelian::def::quotient)

**Remark (A large index with a small description).**

For odd $r\ge3$, let $S_r$ permute $r$ pairs and let $V\le\mathbb F_2^r$ consist of the even-weight flips. The action of $S_r$ on $V$ is simple. Every nonzero vector is nonconstant, and adding a copy with two unequal coordinates transposed gives a vector of weight two. These vectors span $V$. In $K=V\rtimes S_r$ the complement has index $2^{r-1}$. Nevertheless the coordinate forms on $V$ are a spanning orbit of size $r$, so [affine](#3_labels/5_abelian::prop::affine) uses just $2r$ points for this choice of orbit.

For $r=5$ there are $16$ vectors but only ten equation names $(\lambda_i,c)$ with $\lambda_i(x)=x_i$ and $c\in\mathbb F_2$. Mark one name per coordinate, initially $(\lambda_i,0)$. Translation by $(1,1,0,0,0)$ changes exactly the first two right sides. In general the changed positions recover the entire translation vector. A coordinate permutation preserves the initial mark and any nonzero translation moves it, so the stabilizer is precisely the complement.
