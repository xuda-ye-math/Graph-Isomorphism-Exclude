---
namespace: 1_groups/4_nonmodular
imports:
  - 1_actions.md
  - 2_algorithms.md
  - 3_slots.md
---

# Transport in coprime characteristic

A permutation of the entries of a row also acts on linear combinations of rows. After restricting that action to an invariant span the matrices can be quite arbitrary. We will be free to choose a characteristic prime to the group order. This makes the dimension of the representation itself sufficient to pay for every simple factor in the tensor construction.

<a id="1_groups/4_nonmodular::def::linear"></a>`def::linear` << [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Definition (Nonmodular vector transport).**

The group $\Gamma\le S_v$ is given by generators and belongs to $\widehat\Gamma_t$. A prime $p$ is charged by value, and $p\nmid |\Gamma|$. The input includes the generator matrices of a genuine right action $\rho$ on a finite-dimensional row space over $\mathbb F_p$ and two vectors $x,y$. Return the complete answer in $\Gamma$ for $x\rho(g)=y$, including the action kernel in the source stabilizer when the answer is nonempty. For a nonabelian simple group $T$ write $D_0(T)$ for the smallest dimension of a nontrivial complex irreducible representation.

---

<a id="1_groups/4_nonmodular::lem::index"></a>`lem::index` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/3_slots::def::slots](3_slots.md#1_groups/3_slots::def::slots)

**Lemma (The minimum index in characteristic zero).**

For every nonabelian finite simple group $T$ one has $\mu(T)\le D_0(T)^C$ for an absolute constant $C$.

**Proof.**

A nontrivial representation of $T$ is faithful. For $T=A_j$, disjoint three-cycles generate an elementary abelian subgroup of rank $\lfloor j/3\rfloor$. The characters appearing on restriction must separate its elements. Thus $D_0(T)\ge\lfloor j/3\rfloor$, whereas $\mu(T)\le j$.

For a classical simple group of natural dimension $l\ge16$ and field parameter $q$, the action on projective points has a nontrivial orbit. The matrix field has size at most $q^2$, so $\mu(T)\le q^{2l}$. Use the subgroup in [YCLCoordinates](../references.md#references::ref::YCLCoordinates) coming from $\operatorname{SL}_j(q)$, with $j=l$ in the linear case and $j\ge(l-2)/2$ hyperbolic pairs otherwise. In the latter models use a matrix and its inverse transpose on the two sides of the pairs, fixing the remainder. In the unitary case its entries are in the fixed field. In the orthogonal case perfection places its image in the derived group.

The first-row unipotent subgroup with entries above the diagonal free embeds after taking scalar classes. Its additive group $\mathbb F_q^{j-1}$ is normalized by $\operatorname{SL}_{j-1}(q)$ on the remaining coordinates. For any nontrivial additive character $\psi$ of $\mathbb F_q$ the characters are $a\mapsto\psi(az)$ for columns $z\in\mathbb F_q^{j-1}$. Distinct columns give distinct characters by surjectivity of every nonzero linear form. The normalizer is transitive on the nonzero columns. Faithfulness forces a nontrivial character to occur and hence all of them occur. Since $j-1\ge l/4$,
$$
                  D_0(T)\ge q^{j-1}-1,\qquad
                  \mu(T)\le\big(D_0(T)+1\big)^8.
$$

The other classical groups and the exceptional Lie families have bounded rank. Apply [GPS](../references.md#references::ref::GPS) and $\mu(T)\le|T|$. The sporadic groups and finitely many exceptional small cases can be absorbed by increasing $C$, since $D_0(T)\ge2$. This uses the simple group families as in [YCLGroups](../references.md#references::ref::YCLGroups). $\blacksquare$

---

<a id="1_groups/4_nonmodular::lem::weight"></a>`lem::weight` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/3_slots::def::leaf](3_slots.md#1_groups/3_slots::def::leaf), [1_groups/3_slots::def::slots](3_slots.md#1_groups/3_slots::def::slots)

**Lemma (Total cost of the original simple factors).**

For a homogeneous leaf $X$ over $E$ reached from a simple summand in coprime characteristic, with $\delta=\dim_E X$, one has
$$
                         \Sigma=\sum_\nu\log\mu(T_\nu)\le 2C\log \delta.
$$
Here $\nu$ counts every original simple factor once, before taking the fourth tensor power, and $C$ is the constant in [index](#1_groups/4_nonmodular::lem::index).

**Proof.**

First let $p\nmid|T|$. Localize the ring of integers of the cyclotomic field of $|T|$-th roots of unity at a prime over $p$. In this local ring $\mathcal O$ all ordinary character values are present and $|T|$ is invertible. The ordinary irreducible characters give orthogonal central idempotents summing to one,
$$
           e_\chi=\frac{\chi(1)}{|T|}\sum_{g\in T}\chi(g^{-1})g.
$$
Each direct summand $\mathcal O[T]e_\chi$ is finite projective and hence free. Its rank is $\chi(1)^2$ by extension to the complex regular representation.

All these dimensions survive reduction and extension of the residue field to $\overline{\mathbb F}_p$. The resulting group algebra is semisimple by averaging. Its center has the class sums as a basis, so the number of simple matrix blocks equals the number of ordinary irreducible characters. Each nonzero reduced summand must therefore be exactly one block. The trivial idempotent is still the averaging operator. The least nontrivial simple dimension is thus $D_0(T)$ also in this characteristic.

Each $T_\nu$ is a section of a subgroup of $\Gamma$, so its order is prime to $p$. By [tensor](3_slots.md#1_groups/3_slots::prop::tensor) its projective action on the factor of dimension $e_\nu$ is faithful. Conjugation $B\mapsto A^{-1}BA$ by any matrix lift $A$ is independent of scalars and faithful on the full endomorphism algebra. After extending scalars it has a nontrivial simple constituent, so $D_0(T_\nu)\le e_\nu^2$. Now [index](#1_groups/4_nonmodular::lem::index) gives
$$
               \Sigma\le 2C\sum_\nu\log e_\nu\le 2C\log \delta.
$$
Only dimensions were used. No change-of-characteristic calculation is required by the algorithm. $\blacksquare$

---

<a id="1_groups/4_nonmodular::lem::coordinate"></a>`lem::coordinate` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/3_slots::def::leaf](3_slots.md#1_groups/3_slots::def::leaf), [1_groups/3_slots::def::slots](3_slots.md#1_groups/3_slots::def::slots), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Lemma (Line transport at one projection).**

Consider a homogeneous leaf reached by splitting a simple summand of [linear](#1_groups/4_nonmodular::def::linear). Write $Y$ for its group and $N$ for the original size. In particular $p\nmid|Y|$. Write $\rho$ for the action on $X$ and its scalar extension. After extension to an explicit finite field $F$ there is a family of surjections
$$
         \pi_\alpha:(F\otimes_E X)^{\otimes4}\longrightarrow W_\alpha
$$
with zero intersection of the kernels. The group acts on the labels, of which there are $(\delta+2)^{O(1)}$, with genuine transitions $D_{\alpha,g}:W_\alpha\to W_{\alpha^g}$ satisfying
$$
      \pi_\alpha D_{\alpha,g}=\rho(g)^{\otimes4}\pi_{\alpha^g},\qquad
      D_{\alpha,g}D_{\alpha^g,h}=D_{\alpha,gh}.
$$
The construction and the complete transport of any two lines of $W_\alpha$ under $Y_\alpha$ cost $(\mathfrak q_t N)^{O(1)}$ bit operations.

**Proof.**

Use the fourth-power projections and the coordinate cover of [YCLCoordinates](../references.md#references::ref::YCLCoordinates) with $d=t$ and $m=\delta$. We give the details of the substitution because the final vector theorem there assumes a permutation source. Here we need only the construction before its source estimate.

1. **Coordinates.** The leaf is absolutely simple by [split](3_slots.md#1_groups/3_slots::lem::split). The required projective factors come from [tensor](3_slots.md#1_groups/3_slots::prop::tensor), and their simple groups are sections of $\Gamma$ by [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections). Thus the refined projection lemma applies. It gives polynomially many labels, polynomial total dimension, jointly zero kernel and equivariance of the individual kernels. Retain every label, including those where the vector vanishes. For a section $s_\alpha$ of $\pi_\alpha$ evaluate
   $$
                     D_{\alpha,g}=s_\alpha\rho(g)^{\otimes4}\pi_{\alpha^g}.
   $$
   The moving kernels make this independent of the section. Surjectivity gives both displayed identities, including the exact scalars in the composition law.

2. **The cost before a source estimate.** On lines the stabilizer $Y_\alpha$ acts through its image $A_\alpha$ in the formal group $P_\alpha$ of local actions and permutations of like slots. The coordinate cover supplies $P_\alpha^1\le P_\alpha$, a surjection $\theta:\widehat P\to P_\alpha^1$, and
   $$
          A_\alpha^1=A_\alpha\cap P_\alpha^1,\qquad
          \widetilde A_\alpha=\theta^{-1}(A_\alpha^1).
   $$
   With $u_\star=\max\{64,129\lceil\log(\delta+2)\rceil\}$ there are at most $u_\star$ positions. Write $W$ for their total weight. The cover gives
   $$
               \log[A_\alpha:A_\alpha^1]+W+u_\star
                 =O(\log(\delta+2)+\Sigma)=O(\log(\delta+2)).
   $$
   The last step is [weight](#1_groups/4_nonmodular::lem::weight), counting all original simple slots, even those subsequently projected onto lines. The construction, including right coset representatives in $A_\alpha$, costs $2^{O(\log(\delta+2)+\Sigma)}(\mathfrak q_t N)^{O(1)}$.

3. **All positions are light.** In that cover only a large classical slot in defining characteristic $p$ can have weight at least $\lceil\log(u_\star+2)\rceil$. Such a group has a nontrivial $p$-subgroup by the construction in [index](#1_groups/4_nonmodular::lem::index). This is impossible since $p\nmid|\Gamma|$. Use the light-position lemma of [YCLCoordinates](../references.md#references::ref::YCLCoordinates) with the scalar algebra on $W_\alpha$.

   For each right coset $A_\alpha^1 a$ move the target line back by $a^{-1}$. Compare in the full preimage $\widetilde A_\alpha$ inside $\widehat P$, retaining the relations of the actual subgroup. The kernel of $\theta$ fixes all lines. Project the entire answer by $\theta$, restore $a$ on the right, [merge](1_actions.md#1_groups/1_actions::lem::merge) the successful parts and take the full preimage in $Y_\alpha$ by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus). The comparisons together cost
   $$
           [A_\alpha:A_\alpha^1]\,2^{O(W+u_\star)}(\mathfrak q_t N)^{O(1)}
                 =(\mathfrak q_t N)^{O(1)}
   $$
   since $\delta\le N$. This gives the line transporter including its kernel. $\blacksquare$

---

<a id="1_groups/4_nonmodular::lem::leaf"></a>`lem::leaf` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/3_slots::def::leaf](3_slots.md#1_groups/3_slots::def::leaf), [1_groups/1_actions::def::table](1_actions.md#1_groups/1_actions::def::table), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Lemma (Exact vectors at a homogeneous leaf).**

At a homogeneous leaf $X$ reached from a simple summand of [linear](#1_groups/4_nonmodular::def::linear), the complete answer can be computed with at most one compatible table of polynomially many labels and $(\mathfrak q_t N)^{O(1)}$ bit operations. The characteristic is prime to the group order and $N$ is the original input size.

**Proof.**

First suppose a coset $Lf$ carries one line to another in a genuine action $g\mapsto D_g$, and let $w,w'$ be nonzero vectors spanning them. Read the following scalars at any nonzero coordinate of $w$.
$$
                 w'D_f^{-1}=\lambda w,\qquad wD_l=\chi(l)w\quad(l\in L).
$$
The second rule is a homomorphism. The elements taking $w$ to $w'$ are exactly the fiber $\chi^{-1}(\lambda)$ followed by $f$. The scalar preimage algorithm of [YCLSlots](../references.md#references::ref::YCLSlots) computes the full fiber in polynomial time from the original permutation presentation and the true generator matrices. It applies also to a subcoset of the line transporter.

Handle two zero vectors by returning the entire group and a single zero by rejection. For nonzero $x,y$ use [coordinate](#1_groups/4_nonmodular::lem::coordinate). Put $a_\alpha=x^{\otimes4}\pi_\alpha$ and $b_\alpha=y^{\otimes4}\pi_\alpha$. For a label pair $\alpha,\beta$ choose $h$ carrying $\alpha$ to $\beta$ by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus), or leave the entry empty. Seek $g=lh$ with $l\in Y_\alpha$ satisfying
$$
                 a_\alpha D_{\alpha,l}=b_\beta D_{\alpha,h}^{-1}.
$$
For two zeros the full entry is $Y_\alpha h$ and exactly one zero gives an empty entry. Otherwise solve on the lines, impose the scalar test in $Y_\alpha$ with the true transitions, and restore $h$.

Each nonempty entry is a coset since it is the stabilizer of a label and its vector followed by one match. A product of a forward, a reverse and a forward match on successive labels carries the first vector to the last by the transition law. This proves the rectangle condition. Apply [explicit](2_algorithms.md#1_groups/2_algorithms::prop::explicit) in $Y$. Joint injectivity shows that the solutions are exactly the elements with $(x\rho(g))^{\otimes4}=y^{\otimes4}$.

Choose an $E$-linear functional $\ell$ with $\ell(y)=1$ and extend it to $F$. Contract the last three factors to obtain $w\ell(w)^3=y$ for $w=x\rho(g)$. Thus all solutions carry the original line to the required line. Apply the scalar test a second time in the original action to the entire table answer. This removes any residual fourth root of unity and keeps precisely the required elements. The number of entries is polynomial in $\delta+2$ and [accounting](2_algorithms.md#1_groups/2_algorithms::lem::accounting) gives the bound. $\blacksquare$

---

<a id="1_groups/4_nonmodular::prop::vectors"></a>`prop::vectors` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Proposition (Complete transport in coprime characteristic).**

Nonmodular vector transport takes $(\mathfrak q_t N)^{O(1)}$ deterministic bit operations. There is no restriction on the origin of the module.

**Proof.**

In dimension zero return $\Gamma$. Since $p\nmid |\Gamma|$, the module is completely reducible. Compute a decomposition into simple submodules by [YCLSlots](../references.md#references::ref::YCLSlots). One can take one simple submodule at a time and solve linear equations for an equivariant retraction, which exists by averaging. The kernel is the next complement. Each summand is invariant even if several are isomorphic. Intersect their complete answers inside $\Gamma$ by [explicit](2_algorithms.md#1_groups/2_algorithms::prop::explicit).

Fix one simple summand $V$ of prime-field dimension $u$ and write $x,y$ for its two vectors.

1. **One leaf.** Follow one path in [split](3_slots.md#1_groups/3_slots::lem::split) to a homogeneous leaf $X$ for $Y\le\Gamma$ over $E$. Restrict the $Y$-equivariant surjection $E\otimes_{E_0}V\to X$ to $1\otimes V$ to get $\pi:V\to X$. This prime-field map is nonzero because $1\otimes V$ spans the domain over $E$. We need no surjectivity on $V$ itself.

2. **Separate by translates.** Enumerate the right cosets $Yr_i$, $1\le i\le k=[\Gamma:Y]\le u$, by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus). Write $wg$ for the action of $g$ on a vector $w$. Set $\Phi_i(w)=\pi(wr_i^{-1})$. For $i^g=j$ the element $r_i g r_j^{-1}$ lies in $Y$ and
   $$
              \Phi_j(wg)=\pi\big((wr_i^{-1})(r_i g r_j^{-1})\big)
                         =\Phi_i(w)(r_i g r_j^{-1}).
   $$
   The common kernel of the $\Phi_i$ is therefore a $\Gamma$-submodule. It is proper since $\pi\ne0$, hence zero by simplicity.

3. **One table on the cosets.** For each $i,j$ use [leaf](#1_groups/4_nonmodular::lem::leaf) to compute
   $$
          T_{ij}=r_i^{-1}\{a\in Y:\Phi_i(x)a=\Phi_j(y)\}r_j .
   $$
   Each nonempty entry is a right coset in $\Gamma$ by conjugating its source subgroup by $r_i$. It contains only elements taking $i$ to $j$. In a product $T_{ij}T_{i'j}^{-1}T_{i'j'}$ the inner representatives cancel and the three leaf arrows take $\Phi_i(x)$ through $\Phi_j(y)$ and $\Phi_{i'}(x)$ to $\Phi_{j'}(y)$. This proves [table](1_actions.md#1_groups/1_actions::def::table). Solve by [explicit](2_algorithms.md#1_groups/2_algorithms::prop::explicit) in $\Gamma$ itself so elements acting trivially on the cosets are still tested. The conditions say $\Phi_j(xg)=\Phi_j(y)$ for every $j$, equivalent to $xg=y$ by the zero common kernel.

There are at most $u^2$ leaf calls. Along the path the dimension drops at each split and $\delta[E:\mathbb F_p]\le u$. The subgroup $Y$ still has parameter $t$ by [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections) and order prime to $p$. Keep its generators and all table answers compressed on the original $v$ points. The path data and this table have polynomial size in $N$. Summing over the simple summands uses at most the square of the original dimension in leaf calls. The cost follows by [accounting](2_algorithms.md#1_groups/2_algorithms::lem::accounting). $\blacksquare$
