---
namespace: 1_groups/1_actions
imports: []
---

# Right actions and the cost of an answer

An isomorphism of a graph induces maps on the color classes of a refinement, on the boundaries of its pieces and on the possible labelings of each boundary. To combine these maps we keep every admissible bijection of the original points until all constraints have been imposed.

<a id="1_groups/1_actions::def::size"></a>`def::size`

**Definition (Explicit input and parameter scales).**

All sets are finite, logarithms are to base two and $[v]=\{0,\ldots,v-1\}$, including $[0]=\varnothing$. For an integer $s\ge0$ put
$$
       r_s=\lceil\log(s+2)\rceil,\qquad \mathfrak q_s=2^{r_s^2}.
$$
Write $S_v=\operatorname{Sym}(\{1,\ldots,v\})$. On the vertex set $[v]$ identify vertex $i$ with letter $i+1$. We count deterministic bit operations. Let $B$ be the total bit length of the explicit input, including generators, their images, objects and multiplicities. Let $v$ be the degree of the permutation cover including fixed points and $a$ the largest auxiliary permutation degree, action domain size or explicit dimension. Use zero for an absent domain or dimension. Let $t\ge5$ bound the composition factors as below. In a field calculation use the characteristic $p$ by value and otherwise set $p=1$. Put
$$
                    N=\max\{16,B,v,a,t,p\}.
$$
An extension field is specified by a basis and arithmetic over the prime field. Colors are finite strings, compared by equality. Counts of explicitly repeated objects and weights supplied in binary will be treated separately.

For an action given on $v$ faithful points we may cap $t$ at $\max(5,v)$ when a larger bound is supplied. The estimates use absolute exponents. In particular
$$
         (\mathfrak q_t N)^{O(1)}
             =2^{O(\log^2(t+2))}N^{O(1)}.
$$
In graph bounds the input consists of ordinary simple undirected graphs on at most $n$ vertices per side. Any additional colors there have total bit length bounded by a fixed polynomial in $n+2$.

---

<a id="1_groups/1_actions::def::action"></a>`def::action` << [def::size](#1_groups/1_actions::def::size)

**Definition (Groups and actions).**

Write $\Gamma\in\widehat\Gamma_t$ when every composition factor of $\Gamma$, including each cyclic factor of prime order, embeds in $S_t$. A presentation is a permutation group $L\le\operatorname{Sym}(\Omega)$ and $K\trianglelefteq L$, both given by generators, with $\pi:L\to \Gamma=L/K$. The composition bound applies to $\Gamma$ and allows an arbitrary denominator $K$. Unless a quotient is specified, the original group is given faithfully by permutations.

Products act from left to right. For maps $f:X\to Y$ and $g:Y\to Z$, the composite $fg$ has $x^{fg}=(x^f)^g$. Linear maps act on row vectors. An action given by images of generators respects all relations and kills the denominator. An action can have a kernel even when $K=1$. In a permutation action on $\Lambda$, a string $c$ is carried to $c'$ by $g$ if $c_i=c'_{i^g}$ at each position. Color names stay fixed unless an action on their names is explicitly supplied.

---

<a id="1_groups/1_actions::def::answer"></a>`def::answer` << [def::action](#1_groups/1_actions::def::action)

**Definition (Complete transport).**

For objects $x,y$ in a right action of $\Gamma$, let $\Gamma_x$ be the stabilizer of $x$. If $x^z=y$, then
$$
       \{g\in \Gamma:x^g=y\}=\Gamma_x z.
$$
A complete answer is an empty flag or a representative lift of $z$ and compressed generators for $\pi^{-1}(\Gamma_x)$ on the input cover. For a general nonempty coset $Ju$ we return a lift of $u$ and compressed generators of $\pi^{-1}(J)$. In degree $v$ we use at most $(v+1)^2$ generators. On two different ground sets a candidate family $\Pi z$ consists of maps $hz$ with $\Pi$ acting on the source and $z$ one specified bijection to the target. All induced maps on the relevant data must be given or computable. In the absence of a prescribed bijection one may choose initial coordinates on both sets.

---

<a id="1_groups/1_actions::def::table"></a>`def::table` << [def::action](#1_groups/1_actions::def::action), [def::answer](#1_groups/1_actions::def::answer)

**Definition (Compatible constraints).**

Let $\Gamma$ act on $\Lambda$. A table has an entry $T_{ij}$ for each ordered pair. An entry is empty or a right coset in $\Gamma$ satisfying
$$
     g\in T_{ij}\ \Longrightarrow\ i^g=j,\qquad
     T_{ij}T_{i'j}^{-1}T_{i'j'}\subseteq T_{ij'}.
$$
A solution is one $g$ with $g\in T_{i,i^g}$ for all $i\in\Lambda$. An empty set of rows imposes no conditions. For two sets of row names first pull the target back along the representative of the candidate family. An internal coset intersection is the computation of $Au\cap Bv$ inside the given $\Gamma$.

---

<a id="1_groups/1_actions::lem::translate"></a>`lem::translate` << [def::answer](#1_groups/1_actions::def::answer)

**Lemma (Restricting an answer).**

A second transport condition $u^g=v$ on $g\in \Pi z$ can be imposed on $\Pi$. If transport from $u$ to $v^{z^{-1}}$ in $\Pi$ gives $Kk$, the new answer is $Kkz$.

**Proof.**

For $g=hz$ the equation is $u^h=v^{z^{-1}}$. Thus one transports $u$ to the pulled-back target in $\Pi$ and restores $z$ on the right. If $h_0$ is any successful element of $\Pi$, all the others differ from it on the left by the full stabilizer of $u$ in $\Pi$. This also proves the formula for transport in [answer](#1_groups/1_actions::def::answer). $\blacksquare$

---

<a id="1_groups/1_actions::lem::merge"></a>`lem::merge` << [def::answer](#1_groups/1_actions::def::answer)

**Lemma (Merging complete families).**

Suppose $S$ is known to be a single coset when nonempty, and $S=\bigcup_i K_i z_i$ is an explicit list of nonempty cosets between the same two sets. With $z$ any one representative,
$$
        S=\langle K_i,\ z_i z^{-1}\ \text{for all }i\rangle z .
$$
For a list with no terms return the empty flag.

**Proof.**

The subgroup $Sz^{-1}$ contains every $z_i z^{-1}$. It also contains every $k\in K_i$ by dividing $kz_i z^{-1}$ by $z_i z^{-1}$ on the right. Conversely each element of $Sz^{-1}$ is some $kz_i z^{-1}$. This proves equality. The assertion that $S$ is a coset must be proved before applying the formula. An arbitrary union of candidates may grow when one generates a subgroup. $\blacksquare$
