---
namespace: 1_groups/2_algorithms
imports:
  - 1_actions.md
---

# Computing with the original permutation group

The group acting on the names of the objects can be much smaller than a symmetric group on those names. We use the action given by the input even after passing to a new set of objects.

<a id="1_groups/2_algorithms::lem::sections"></a>`lem::sections` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action)

**Lemma (Composition factors of a section).**

The class $\widehat\Gamma_t$ is closed under subgroups, quotients and extensions. In particular every section of a subgroup of $S_b$ belongs to $\widehat\Gamma_{\max(5,b)}$.

**Proof.**

If a simple group $T$ is a section of $S_t$, choose a smallest subgroup $J\le S_t$ admitting a surjection $\phi$ onto $T$. For a moved point $i$ the image of $J_i$ is proper by minimality. Its index is at most $[J:J_i]\le t$. The action of $T$ on those cosets is faithful by simplicity. This proves the assertion for simple sections of $S_t$.

Intersect a composition series with a subgroup. Each resulting factor embeds in the corresponding old factor, so its simple sections embed in $S_t$ by the preceding argument. Refine the series. Quotients and extensions follow by adjoining a composition series of the normal subgroup to the inverse image of a composition series of the quotient. $\blacksquare$

---

<a id="1_groups/2_algorithms::prop::calculus"></a>`prop::calculus` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Proposition (Permutation calculations).**

We may perform the following operations in $N^{O(1)}$ bit operations. These bounds use explicit degree and generator data.

1. Compute orbits, point transporters, pointwise stabilizers, orders, constructive membership, generator compression, and images, kernels and lifts for specified homomorphisms of permutation quotients.
2. Construct a chief series normal in the given group. In an elementary abelian factor compute coordinates, bases and conjugation matrices. In a nonabelian chief factor identify its simple direct factors, compute the induced permutations of the factors and the maps between them on generators.

**Proof.**

1. **Images and kernels.** Use the stabilizer-chain and map algorithms in [YCLGroups](../references.md#references::ref::YCLGroups). A membership expression is a straight-line program. When a quotient map is involved, pair the lift of each generator with a lift of its image and add the denominators. This records the graph of the map.

   Generators of the target subgroup inside the image can be lifted and supplemented by the entire kernel. For a point action, adjoin its explicit domain to the cover. After lifting, compress again on the original points. Each retained generator can be required to double the subgroup order, so at most $\log(v!)$ suffice on $v$ points. None of these operations requires the intersection of two arbitrary subgroups.

2. **Sections.** Use the chief series and quotient operations of [YCLGroups](../references.md#references::ref::YCLGroups). For an elementary abelian section, add a generator whenever it is outside the accumulated subgroup modulo the denominator. The successive indices are $p$ and membership gives coordinates. Here $p$ divides the order of the cover, so $p\le v$ for a cover of degree $v$.

   For a nonabelian chief factor, work on that section as a group in its own right. Its solvable radical is trivial and its minimal normal subgroups are the simple direct factors. The same algorithms give these subgroups. Conjugate their generators in the cover, identify each resulting subgroup by membership and express the images on the chosen generators. $\blacksquare$

---

<a id="1_groups/2_algorithms::prop::explicit"></a>`prop::explicit` << [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::table](1_actions.md#1_groups/1_actions::def::table)

**Proposition (Transport on a given finite action).**

Let $\Gamma=L/K\in\widehat\Gamma_t$. Internal coset intersection in $\Gamma$, compatible-table matching and transport of strings with fixed colors in any explicit action of $\Gamma$ have deterministic bit cost $(\mathfrak q_t N)^{O(1)}$. Each returns the complete answer on $L$.

**Proof.**

Apply the explicit-action corollary of [YCL](../references.md#references::ref::YCL) to $L/K$, with $d=t$ in its cost scales. Take $\Lambda=\varnothing$ for intersection. In an explicit action include the generator images and all entries in $B$. Then $\max\{16,t,v,|\Lambda|,B\}\le N$ by [size](1_actions.md#1_groups/1_actions::def::size). No composition bound is required on $K$.

For the linear parts of the internal affine comparisons, [YCL](../references.md#references::ref::YCL) supplies permutation sources for nonempty sets of moving rows and for the action of pairs on an elementary abelian chief factor. Short domains use the string algorithm of [HJ](../references.md#references::ref::HJ). The caller supplies only the quotient and the explicit comparison data.

For strings, keeping the full point transporter exactly when the colors agree gives [table](1_actions.md#1_groups/1_actions::def::table). Three successive matches, with the middle one reversed, imply the fourth color equality. If $\Lambda=\varnothing$, every element of $\Gamma$ is a solution.

If a table has solution set $S$ and $z\in S$, the rectangle law gives $gh^{-1}k\in S$ for $g,h,k\in S$, by following the images of each row. Hence $Sz^{-1}$ is a subgroup. On the original cover return a lift of $z$ and at most $(v+1)^2$ generators of $\pi^{-1}(Sz^{-1})$, including the denominator in the subgroup. For strings the source subgroup also contains the entire kernel on the positions. In a general table an entry can impose a condition on that kernel. $\blacksquare$

---

<a id="1_groups/2_algorithms::lem::restriction"></a>`lem::restriction` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Lemma (A constraint in a second permutation domain).**

Suppose a current family is $\Pi z$ and on a subdomain $U$ the elements of $\Pi$ induce a homomorphism $\rho:\Pi\to\operatorname{Sym}(U)$. The map $z$ induces a given bijection $z_U:U\to U'$. Requiring the induced map to lie in a coset $K\sigma$ from $U$ to $U'$ takes $(\mathfrak q_b N)^{O(1)}$ bit operations for $b=|U|$. No restriction on the composition factors of $\Pi$ is needed here.

**Proof.**

Compute $\rho(\Pi)$ by [calculus](#1_groups/2_algorithms::prop::calculus). Intersect
$$
                  \rho(\Pi)\ \cap\ K\sigma z_U^{-1}
$$
inside $\operatorname{Sym}(U)$ by [explicit](#1_groups/2_algorithms::prop::explicit) and [sections](#1_groups/2_algorithms::lem::sections). Use $t=\max(5,b)$, so $\mathfrak q_t$ differs from $\mathfrak q_b$ by at most an absolute factor. The intersection is empty or $Jw$ with $J\le\rho(\Pi)$. Lift $w$ to $\widetilde w$ and $J$ to its full preimage, retaining $\ker\rho$. The required answer is $\rho^{-1}(J)\widetilde w z$. If $U$ is empty the only restriction map is the empty bijection. $\blacksquare$

---

<a id="1_groups/2_algorithms::lem::accounting"></a>`lem::accounting` << [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Lemma (Repeated calls and fresh records).**

Suppose there are at most $(\mathfrak q_t N)^c$ calls, each of size at most $(\mathfrak q_t N)^c$ and each with time $(\mathfrak q_t N_{\rm call})^{O(1)}$. If $c$ and the exponents are absolute, their sum is $(\mathfrak q_t N)^{O(1)}$. The same holds when the call parameters are at most $(t+2)^c$.

**Proof.**

For $s\le(t+2)^c$ we have $r_s=O_c(r_t)$, hence $\mathfrak q_s\le\mathfrak q_t^{O_c(1)}$. Substitute the common size bound and multiply by the call count. This argument requires bounds in terms of the original $N$ at every iteration. We keep permutations on their original domain, compress them by [calculus](#1_groups/2_algorithms::prop::calculus) and reconstruct induced actions from the current generators. Word histories used in a call need not be passed to the next one. $\blacksquare$
