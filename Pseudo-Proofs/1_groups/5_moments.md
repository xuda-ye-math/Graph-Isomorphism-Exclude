---
namespace: 1_groups/5_moments
imports:
  - 1_actions.md
  - 2_algorithms.md
  - 4_nonmodular.md
---

# Transport of a set of subsets

At the start of a comparison the permitted group acts on the points, but may send a listed subset to one that has no name. A moment is a sum over the list, so a permutation acts on its coordinates without having to send any individual summand to a listed one. The preceding moment will identify a small space in which to compare the next sum.

<a id="1_groups/5_moments::def::moments"></a>`def::moments` << [1_groups/1_actions::def::action](1_actions.md#1_groups/1_actions::def::action), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Definition (Augmented indicators and moments).**

Let $J\le\operatorname{Sym}(I)$ be given by generators with $J\in\widehat\Gamma_t$. The two sets $\mathcal A,\mathcal B$ consist of distinct subsets of $I$ on each side, possibly including the empty subset. For $A\subseteq I$ put $u_A=(1,\mathbf 1_A)$ with one extra fixed coordinate. Write $Q_g$ for the permutation matrix satisfying $u_A Q_g=u_{A^g}$. For either list $\mathcal C$ put
$$
           M_j(\mathcal C)=\sum_{A\in\mathcal C}u_A^{\otimes j},\qquad
           U_s(\mathcal C)=\operatorname{span}\{u_A^{\otimes s}:A\in\mathcal C\}.
$$
These are formal tensors and spaces. The ground field is specified when used. Write $A_s(\mathcal C)$ for the integer matrix with the listed powers $u_A^{\otimes s}$ as its rows, in any order.

---

<a id="1_groups/5_moments::lem::detect"></a>`lem::detect` << [def::moments](#1_groups/5_moments::def::moments)

**Lemma (Separation by one moment).**

For equal positive list sizes $r$, every field and every $j\ge1$ with $j\ge\min\{|I|,\lfloor\log(2r)\rfloor\}$,
$$
    M_j(\mathcal A)Q_g^{\otimes j}=M_j(\mathcal B)
         \quad\Longleftrightarrow\quad \mathcal A^g=\mathcal B.
$$

**Proof.**

A match permutes the summands. Conversely equality of tensors gives equal sums for all monomials of degree at most $j$ in the indicator coordinates by padding with the fixed coordinate. Hence it gives equal sums for all polynomials of that degree.

If the lists differ after transport, start with their nonempty symmetric difference. While two or more points of this Boolean cube remain, split the remaining points on a differing coordinate and keep a smaller nonempty side. Multiply by the coordinate for side one or by one minus the coordinate for side zero. No coordinate is used twice and every choice at least halves the number remaining. At most $\min\{|I|,\lfloor\log(2r)\rfloor\}$ choices isolate one point. The product, initially one, has sums differing by $1$ or $-1$ because common rows cancel. This is nonzero even in characteristic two. $\blacksquare$

---

<a id="1_groups/5_moments::lem::prime"></a>`lem::prime` << [def::moments](#1_groups/5_moments::def::moments), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Lemma (A common characteristic for the spans).**

For equal positive list sizes $r$ take the stages $s=1,2,4,\ldots$ through the first with $2s\ge\min\{|I|,\lfloor\log(2r)\rfloor\}$. In $N^{O(1)}$ bit operations one can find a prime $|I|<p\le N^{O(1)}$ such that on both sides at every stage
$$
          \operatorname{rowspan}_{\mathbb F_p}(A_s^{\mathsf T}A_s)
             =\operatorname{rowspan}_{\mathbb F_p}(A_s)=U_s(\mathcal C).
$$
Consequently a map matching $M_{2s}$ carries the corresponding source span onto the target span over this field.

**Proof.**

Choose a basis of actual columns of $A_s$ over $\mathbb Q$, written as a matrix $C_s$. At $s=1$ use the constant and indicator columns. For the next stage use all entrywise products of two columns of $C_s$, allowing repetitions. These are columns of $A_{2s}$. Every column of $A_{2s}$ is a product of columns of $A_s$ and expands in their span by bilinearity. Retain independent columns among the at most $r^2$ candidates. Every retained column is binary and has length $r$.

For each side and stage take the integer $\det(C_s^{\mathsf T}C_s)$. It is positive by independence over the reals and at most $r^r$ by the Gram determinant inequality. There are $O(1+\log\log(r+2))$ stages. The product $\Delta$ of all these integers has polynomial bit length. Fraction-free elimination is polynomial here since all minors have polynomial bit length by the same norm bounds. We never construct the full $A_s$ after the first step.

Take $p>|I|$ avoiding the prime divisors of $\Delta$. If $C_s$ has $k$ columns, its Gram matrix is a principal submatrix of $A_s^{\mathsf T}A_s$. All larger minors of $A_s$ vanish over the integers. Reduction gives
$$
        k\le\operatorname{rank}_p(A_s^{\mathsf T}A_s)
            \le\operatorname{rank}_p A_s\le k.
$$
This proves equality by inclusion. Group the first and last $s$ indices of $M_{2s}$ as rows and columns. The resulting matrix is $A_s^{\mathsf T}A_s$. Under $g$ it becomes $D^{\mathsf T}A_s^{\mathsf T}A_sD$ for $D=Q_g^{\otimes s}$. The invertible left multiplier preserves the row space and the right one carries it to $U_s(\mathcal C)D$. This proves the transport assertion.

For existence with small value, let $L$ be $|I|$ plus the bit length of $\Delta$. At most $L$ primes are forbidden. Put $a=8(L+1)^2$. Each prime $q$ contributes at most $\lfloor\log_q(2a)\rfloor$ to the valuation of $\binom{2a}a$, by subtracting the factorial valuations one power at a time. Hence
$$
           2^a\le \frac{2^{2a}}{2a+1}
              \le\binom{2a}a\le(2a)^{\pi(2a)}.
$$
Here $\pi$ counts primes. Since $a/\log(2a)>L$, a sieve through $2a$ and divisibility tests suffice. Finally $|J|$ divides $|I|!$, so all its subgroups have order prime to $p$. $\blacksquare$

---

<a id="1_groups/5_moments::rem::seven"></a>`rem::seven` << [def::moments](#1_groups/5_moments::def::moments)

**Remark (A prime larger than both input counts).**

On four points take the empty set, the four singletons and the whole set. The augmented rows for the first five sets give a basis over every field. Over $\mathbb F_7$ the Gram matrix $A_1^{\mathsf T}A_1$ has the nonzero all-ones column in its kernel. Indeed the row sums of this matrix are $14,7,7,7,7$. Thus the rank test in [prime](#1_groups/5_moments::lem::prime) matters even for a prime exceeding the number of points and the number of listed sets.

---

<a id="1_groups/5_moments::prop::subsets"></a>`prop::subsets` << [def::moments](#1_groups/5_moments::def::moments), [1_groups/1_actions::def::answer](1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::size](1_actions.md#1_groups/1_actions::def::size)

**Proposition (Complete transport of a set of subsets).**

The set $\{g\in J:\mathcal A^g=\mathcal B\}$ can be computed in $(\mathfrak q_t N)^{O(1)}$ deterministic bit operations as an empty answer or one representative and generators of the full source stabilizer. There is no bound on the subset sizes.

**Proof.**

Reject unequal cardinalities and return $J$ for two empty lists. Use the stages and common field of [prime](#1_groups/5_moments::lem::prime). At stage $s$ retain exactly the elements matching all moments tested through $M_{2s}$ in a coset $\Pi_sw_s$, stopping on an empty answer. Along with the coset store the coordinates of every listed $s$-th power in a basis of its span. Write the restricted matrices as
$$
    D_s(g):U_s(\mathcal A)\longrightarrow U_s(\mathcal A)
               \quad(g\in \Pi_s),\qquad
    P_s:U_s(\mathcal A)\longrightarrow U_s(\mathcal B)
$$
for $Q_g^{\otimes s}$ and $Q_{w_s}^{\otimes s}$, respectively. Store $P_s$ and the matrices $D_s(g)$ on generators. These maps exist by the span assertion since $\Pi_s$ stabilizes the tested source moments. They are invertible.

At $s=1$ compare $M_2$ as a string of field entries on ordered pairs of the augmented domain by [explicit](2_algorithms.md#1_groups/2_algorithms::prop::explicit). Compute the initial bases and restrictions by elimination on the original augmented indicators.

For the next comparison square the stored rows twice by tensor product. If $u_{A,s}$ denotes the stored row for $A$, put
$$
        X_s=\sum_{A\in\mathcal A}u_{A,s}^{\otimes4},\qquad
        Y_s=\sum_{B\in\mathcal B}u_{B,s}^{\otimes4}.
$$
For each basis inclusion $\iota$ take a retraction $\tau$ with $\iota\tau=1$. Then $\iota^{\otimes4}\tau^{\otimes4}=1$. The tensor powers of the inclusions are therefore injective. These maps into and out of the full tensor space are used only in the proof. They take the displayed vectors to the original moments of order $4s$. Thus $gw_s$ passes the next test exactly when
$$
                       X_sD_s(g)^{\otimes4}=Y_s(P_s^{-1})^{\otimes4}.
$$
Apply [vectors](4_nonmodular.md#1_groups/4_nonmodular::prop::vectors) to this genuine representation of $\Pi_s$ in coprime characteristic. This group belongs to $\widehat\Gamma_t$ by [sections](2_algorithms.md#1_groups/2_algorithms::lem::sections). A nonempty answer $Kk$ gives $\Pi_{2s}=K$ and $w_{2s}=kw_s$.

To advance, form a basis of the squared rows $u_{A,s}^{\otimes2}$ on each side and express every squared row in it. Restrict $D_s(l)^{\otimes2}$ for $l$ in a generating list of $K$ and $(D_s(k)P_s)^{\otimes2}$ for the new representative. The restriction is valid by [prime](#1_groups/5_moments::lem::prime) at $2s$. For $l,k$ use membership in $\Pi_s$ and evaluate the resulting straight-line programs on the stored matrices by [calculus](2_algorithms.md#1_groups/2_algorithms::prop::calculus). This proves the invariant without assuming that a successful intermediate map permutes individual listed rows.

Every genuine match passes each comparison. At the last stage [detect](#1_groups/5_moments::lem::detect) gives the converse. Each stored span has dimension at most $r$. The doubled rows have at most $r^2$ entries and the comparison uses dimension at most $r^4$, hence at most $r^8$ entries per generator matrix. At a leaf of this vector comparison the local fourth tensor power has dimension at most $(r^4)^4=r^{16}$.

The next stage starts again with at most $r$ basis rows. Compress the group on $I$ after every comparison and retain fresh matrices over the same field. The number of stages is polynomial and the size bound refers throughout to the original input. Now use [accounting](2_algorithms.md#1_groups/2_algorithms::lem::accounting). $\blacksquare$
