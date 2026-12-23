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

The leaf is absolutely simple. Every simple section of $Y$ embeds in $S_t$ by [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections), and the needed projective factors and their lifts come from [tensor](3_slots.md#1_groups/3_slots::prop::tensor). Use the letter construction of [YCLGroups](../references.md#references::ref::YCLGroups) with parameter $t$. The permutation degree $v$ enters only the polynomial factor of the running time.

For each simple slot its stabilizer induces a group between the inner and full automorphisms. Indeed conjugation by its own factor supplies the inner group. An element centralizing the projective factor changes the lifts by a character, trivial on a perfect group. Its slot matrix then centralizes their span and is scalar.

Use the refined fourth-power projections of [YCLCoordinates](../references.md#references::ref::YCLCoordinates) with $d=t$ and $m=\delta$. The ordinary transport theorem there requires a permutation source. We use the coordinate construction before its source estimate and substitute [weight](#1_groups/4_nonmodular::lem::weight). On each active elementary factor of exponent $r$ use the permuted joint eigenlines of the commuting tensor operators. They are defined over an extension of degree $r$, which divides $d_\ell$ for the layer. The common extension of degree the least common multiple of these exponents therefore has degree at most $\delta$ over $E$.

For $T_\nu\simeq A_j$ with $j\ge7$ we need to count the possible distinguished sets of letters. Among the successful sizes in the dual line construction of [YCLSlots](../references.md#references::ref::YCLSlots), choose $s_\nu$ minimizing $2^s\binom{j}{s}$. The full bound there gives
$$
       2^{s_\nu}\binom{j}{s_\nu}\le e_\nu^{32},\qquad
       \binom{j}{s_\nu}^{4}\le e_\nu^{128}.
$$
Use the same family of subsets on all four copies, transporting it to like factors by the chosen identifications. The second bound counts the ordered quadruples of subsets. Since the product of the alternating factor dimensions is at most $\delta$, their combined contribution is at most $\delta^{128}$. The elementary abelian layers contribute at most $\prod_\ell d_\ell^4\le \delta^4$ labels. Using the identity on all remaining factors gives at most $\delta^{132}$ labels in total.

On each remaining type the refinement either keeps the fourth power or replaces it by a separating family of one-dimensional quotients. For an absolute constant $C'$ the extra factor in the label count is at most
$$
       \prod_{\nu\ \mathrm{refined}}(e_\nu+2)^{C'}
       \le \prod_{\nu\ \mathrm{refined}}e_\nu^{2C'}\le \delta^{2C'},
$$
since $e_\nu\ge2$. Each target has dimension at most $\delta^4$, so the total dimension and the number of ordered label pairs are polynomial in $\delta$.

Keep even the labels whose output is zero. The kernels move equivariantly. Each local injection into a direct sum has a retraction. Tensoring the retractions and distributing over the sums proves joint injectivity. For a section $s_\alpha$ of $\pi_\alpha$ put
$$
            D_{\alpha,g}=s_\alpha\rho(g)^{\otimes4}\pi_{\alpha^g}.
$$
The moving kernel makes this independent of the section, and surjectivity gives the composition law. This records the exact scalars of the fourth-power action. The scalar on an original vector will be checked separately.

Here are the precise cost and subgroup data used from the coordinate cover in [YCLCoordinates](../references.md#references::ref::YCLCoordinates). On lines the action of $Y_\alpha$ factors through its image $A_\alpha$ in the formal group $P_\alpha$. This group allows independent local actions and permutations within each type. Types separate chief layers. For $A_j$ with $j\ge7$ they also distinguish orbits of the ordered quadruple of subsets under the induced automorphism group. The local action retains their union and the complementary sign when present. Factors projected onto lines can be omitted.

One obtains $P_\alpha^1\le P_\alpha$ and a surjection $\theta:\widehat P\to P_\alpha^1$. Put
$$
       A_\alpha^1=A_\alpha\cap P_\alpha^1,\qquad
       \widetilde A_\alpha=\theta^{-1}(A_\alpha^1).
$$
Use the given generator maps to these permutation presentations. For $a,b\in A_\alpha$ the right cosets $A_\alpha^1 a,A_\alpha^1 b$ agree exactly when $ab^{-1}\in P_\alpha^1$. The cover supplies this membership test, so orbit traversal in the actual image gives all representatives and Schreier generators of $A_\alpha^1$. Lift those generators and include the full kernel of $\theta$. This does not require an arbitrary subgroup intersection in the ambient group.

Pull the projective action back along $\theta$. The ambient group is $\widehat P$ and the subgroup for the comparison is $\widetilde A_\alpha$. The full preimage retains all relations imposed by the actual group. The local data have length $(\mathfrak q_t N)^{O(1)}$ and the construction takes $2^{O(\log(\delta+2)+\Sigma)}(\mathfrak q_t N)^{O(1)}$ bit operations.

Every original simple factor $T_\nu$ is a section of $\Gamma$. Its order is prime to $p$. A large classical group in defining characteristic $p$ contains the nontrivial elementary abelian $p$-subgroup in the proof of [index](#1_groups/4_nonmodular::lem::index). Hence the large classical case in characteristic $p$ cannot occur in the refinement of [YCLCoordinates](../references.md#references::ref::YCLCoordinates).

For a position of dimension $n_i$ over $E_i$ write $w_i=n_i\lceil\log |E_i|\rceil$. Use weight one for an individual letter and let $W=\sum_i w_i$. A position is light when $w_i<\lambda_\star$, with
$$
         u_\star=\max\{64,129\lceil\log(\delta+2)\rceil\},\qquad
         \lambda_\star=\lceil\log(u_\star+2)\rceil.
$$
Let $c_\nu$ count the letters in the union of the four distinguished sets at an alternating factor. Then
$$
          \sum_\nu c_\nu\le4\sum_\nu s_\nu\le128\log \delta,
$$
where both sums run over these factors. The cover fixes individually the names of the $l$ factors with $c_\nu+2\ge\lambda_\star$. Since $l\le\log \delta$, for $l>0$ this costs at most
$$
      \log(l!)\le l\log l\le l\lambda_\star
         \le128\log \delta+2l
$$
in log index. For $l=0$ there is no cost. At each fixed factor the further restriction has bounded index by [YCLCoordinates](../references.md#references::ref::YCLCoordinates) and the retained letters have weight one. Each other alternating factor with $j\ge7$ contributes one position of weight $c_\nu+2<\lambda_\star$.

Every other simple factor retained with its whole fourth power now satisfies $\log|T_\nu|=O(\log\mu(T_\nu))$. The cover restricts its local group to the identity at index at most $|\operatorname{Aut}(T_\nu)|\le |T_\nu|^2$. A position of weight one still records permutations of like factors. There are at most $128\log \delta$ individual letters and at most $\log \delta$ other positions. Thus at most $u_\star$ positions occur, all light.

The bounds of [YCLCoordinates](../references.md#references::ref::YCLCoordinates) for their total weight $W$ and the index give
$$
           \log[A_\alpha:A_\alpha^1]+W+u_\star
           =O(\log(\delta+2)+\Sigma)=O(\log(\delta+2)).
$$
The last equality uses [weight](#1_groups/4_nonmodular::lem::weight) on the original factors with multiplicity before taking the fourth power. It includes factors projected onto lines.

For a coset $A_\alpha^1 a$ move the target line back by $a^{-1}$. Apply the light position algorithm of [YCLCoordinates](../references.md#references::ref::YCLCoordinates) with the scalar algebra on $W_\alpha$ and actual subgroup $\widetilde A_\alpha$. All lifts of one image agree on lines since $\ker\theta$ fixes every line. Project the full result by $\theta$ and restore $a$ on the right. The successful parts form the entire line transporter in $A_\alpha$. Use [merge](1_actions.md#1_groups/1_actions::lem::merge) and take the full preimage in $Y_\alpha$ by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus).

The total cost of the comparisons is bounded by
$$
        [A_\alpha:A_\alpha^1]\,2^{O(W+u_\star)}(\mathfrak q_t N)^{O(1)}
        =(\delta+2)^{O(1)}(\mathfrak q_t N)^{O(1)}.
$$
Since $\delta\le N$, this and the construction cost give the claim without assuming a permutation source for the module. $\blacksquare$

---

<a id="1_groups/4_nonmodular::lem::leaf"></a>`lem::leaf` << [def::linear](#1_groups/4_nonmodular::def::linear), [1_groups/3_slots::def::leaf](3_slots.md#1_groups/3_slots::def::leaf), [1_groups/1_actions::def::table](1_actions.md#1_groups/1_actions::def::table), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer)

**Lemma (Exact vectors at a homogeneous leaf).**

At a homogeneous leaf $X$ reached from a simple summand of [linear](#1_groups/4_nonmodular::def::linear), the complete answer can be computed with at most one compatible table of polynomially many labels and $(\mathfrak q_t N)^{O(1)}$ bit operations. The characteristic is prime to the group order and $N$ is the original input size.

**Proof.**

First suppose a coset $Lf$ carries one line to another in a genuine action $g\mapsto D_g$, and let $w,w'$ be nonzero vectors spanning them. Read the following scalars at any nonzero coordinate of $w$.
$$
                 w'D_f^{-1}=\lambda w,\qquad wD_l=\chi(l)w\quad(l\in L).
$$
The second rule is a homomorphism. The elements taking $w$ to $w'$ are exactly the fiber $\chi^{-1}(\lambda)$ followed by $f$. This is the scalar preimage problem of [YCLSlots](../references.md#references::ref::YCLSlots).

Let $\Lambda_v=\operatorname{lcm}(1,\ldots,v)$, with empty value one. All permutations on $v$ points have order dividing $\Lambda_v$. Reject if $\lambda^{\Lambda_v}\ne1$.

For every exact prime power $q^a$ in $\Lambda_v$, raise both sides of $\chi(l)=\lambda$ to $\Lambda_v/q^a$. The image now acts by multiplication on an orbit of $1$ of size at most $q^a\le v$. Compute the complete answer for each such equation on this orbit, rejecting a target outside the orbit, and impose them successively. The exponents together with $\Lambda_v$ have greatest common divisor one, so the combined test is exact, including $\Lambda_v=1$. All powers have polynomial bit length and the field need not be enumerated.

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

Take a simple summand of prime-field dimension $u$. Pass to its endomorphism field and split as in [split](3_slots.md#1_groups/3_slots::lem::split). We use only simplicity here and charge the characteristic by value. At a homogeneous leaf use [leaf](#1_groups/4_nonmodular::lem::leaf).

At a split keep all $z$ summands $X_i$ over the extended field. Write $Y$ for the current group, $x_i,y_i$ for the components of the two vectors and $F_{i,g}:X_i\to X_{i^g}$ for the restriction of $g\in Y$.

For each ordered pair $i,j$ choose $h\in Y$ with $i^h=j$, possible by transitivity. Every element carrying $i$ to $j$ has the form $lh$ with $l\in Y_i$. Recurse in the stabilizer $Y_i$ and restore $h$ on the right to obtain the entry
$$
            T_{ij}=\{lh:l\in Y_i,\ x_i F_{i,l}=y_j F_{i,h}^{-1}\}.
$$
Each entry is empty or a coset since the recursive answer is complete. For $g\in T_{ij}$, $k\in T_{i'j}$ and $w\in T_{i'j'}$, the product $gk^{-1}w$ carries $x_i$ through $y_j$ and $x_{i'}$ to $y_{j'}$. This proves the rectangle condition of [table](1_actions.md#1_groups/1_actions::def::table). Apply [explicit](2_algorithms.md#1_groups/2_algorithms::prop::explicit) in $Y$ itself, since elements fixing all summand names may still move the vectors. The table imposes all component equalities on one element. Extension of scalars reflects equality.

Count nodes using the dimension $a$ over the current field $E$. There are at most $z^2$ children of dimension $a/z$ over the new field $E'$. Hence
$$
         \sum_{\mathrm{children}} a_{\mathrm{child}}^3
             \le z^2(a/z)^3=a^3/z\le a^3/2.
$$
At depth $d$ the sum of cubed dimensions is at most $u^3/2^d$. Each node contributes at least one, so the geometric series gives at most $2u^3$ nodes for this summand. If the original space has dimension $n_0$ and its simple summands have dimensions $u_i$, the entire calculation uses at most $2\sum_i u_i^3\le2n_0^3$ nodes.

For storage we count dimensions over the prime field. At a split $e=[E':E]$ divides $z$, so
$$
          (a/z)[E':\mathbb F_p]=(e/z)\,a[E:\mathbb F_p]\le a[E:\mathbb F_p]\le u.
$$
At a leaf the common field of [coordinate](#1_groups/4_nonmodular::lem::coordinate) thus satisfies $[F:\mathbb F_p]\le \delta[E:\mathbb F_p]\le u$. We store arithmetic in a prime-field basis. A generator matrix before the fourth power uses $a^2[E:\mathbb F_p]\le u^2$ prime-field entries.

The groups at the nodes of the splitting recursion are subgroups of $\Gamma$. Their orders remain prime to $p$, and [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections) preserves $t$. Compress generators on the original $v$ points, evaluate their straight-line programs on the current matrices and store the restrictions in the new basis. Only compressed cosets pass back to the parent.

A split gives $z^2\le u^2$ entries. A leaf uses the ordered pairs of labels in [coordinate](#1_groups/4_nonmodular::lem::coordinate), hence $(\delta+2)^{O(1)}\le(u+2)^{O(1)}$ entries. Each nonempty entry needs only a representative and at most $(v+1)^2$ generators on the original points. Thus each table has length polynomial in the original $N$.

The work at a node apart from its recursive calls is at most $(\mathfrak q_t N)^C$ for an absolute $C$. Summing over the nodes and intersecting the answers for the simple summands gives the stated bound by [accounting](2_algorithms.md#1_groups/2_algorithms::lem::accounting). $\blacksquare$
