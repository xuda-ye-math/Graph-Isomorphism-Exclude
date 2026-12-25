---
namespace: 5_graphs/2_exclusion
imports:
  - 1_cores.md
  - ../1_groups/1_actions.md
  - ../2_closure/1_refinement.md
  - ../3_labels/1_rows.md
  - ../3_labels/7_descent.md
  - ../4_pieces/1_boundaries.md
  - ../4_pieces/2_pasting.md
  - ../4_pieces/3_trees.md
---

# Graphs excluding a subdivision of a clique

The two structural inputs play different roles. One puts a small boundary around every remaining component of an ordinary closure. The other supplies a set of new seeds that can be controlled by individualizing just one vertex in a pair-colored graph.

<a id="5_graphs/2_exclusion::def::exclusion"></a>`def::exclusion` << [4_pieces/1_boundaries::def::piece](../4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (The excluded subdivision).**

A subdivision of $K_h$ consists of $h$ distinct branch vertices and a path for each pair of branch vertices. The paths have pairwise disjoint interiors avoiding all branch vertices. The subgraph need not be induced. We assume both input graphs exclude such a subgraph, always testing exclusion on the underlying uncolored graph. This promise passes to every subgraph.

We use $h\ge3$ as an analysis parameter. If $h'\ge h$, any subdivision of $K_{h'}$ contains a subdivision of $K_h$ obtained by retaining $h$ branches and the paths joining them. Every graph on at most $n$ vertices satisfies the promise at $h=\max(3,n+1)$. The algorithm receives no excluded order.

---

<a id="5_graphs/2_exclusion::prop::structure"></a>`prop::structure` << [def::exclusion](#5_graphs/2_exclusion::def::exclusion), [5_graphs/1_cores::def::diagonal](1_cores.md#5_graphs/1_cores::def::diagonal), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure), [2_closure/1_refinement::def::pairs](../2_closure/1_refinement.md#2_closure/1_refinement::def::pairs)

**Proposition (The two structural inputs).**

For graphs satisfying the exclusion promise the following assertions hold.

1. If $t\ge3h^3$, $D=\operatorname{cl}_t(G,A)$ in the ordinary graph and $Z$ is a component of $G-D$, then $|N_G(Z)|<h$.
2. There is an absolute $c_*$ such that for $t\ge c_* h^5$ and every nonempty connected interior $W$, some diagonal class $X$ satisfies
   $$
              X\subseteq\operatorname{cl}_t(W,\chi_W,\{v\})
                          \qquad\text{for every }v\in X .
   $$
   The first qualifying class in the invariant order is computable in polynomial time.

**Proof.**

1. **Ordinary closure.** Apply the boundary theorem in [Neuen](../references.md#references::ref::Neuen) to the underlying graph. The seed set is arbitrary. One may use $D$ itself as seed set. By [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable) the final singleton set from these seeds is still $D$. Even a run stopped at an earlier unchanged round from this seed set has all of $D$ individualized and no singleton outside $D$. Thus the boundary statement applies to the stated stopping rule.
2. **Pair closure.** Apply the three-dimensional refinement theorem and its corollary in [Neuen](../references.md#references::ref::Neuen). Their threshold is bounded by an absolute constant times $h^5$. The coloring is exactly [diagonal](1_cores.md#5_graphs/1_cores::def::diagonal), interpreted as in [pairs](../2_closure/1_refinement.md#2_closure/1_refinement::def::pairs). Continuing the refinement to common stability only enlarges a set of singletons already obtained. Test the inclusion by computing each required closure, and select the first qualifying diagonal class. The order and the test are invariant under isomorphisms. Each computation has polynomial cost by [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable). $\blacksquare$

---

<a id="5_graphs/2_exclusion::lem::uniform"></a>`lem::uniform` << [def::exclusion](#5_graphs/2_exclusion::def::exclusion), [5_graphs/1_cores::def::rule](1_cores.md#5_graphs/1_cores::def::rule), [4_pieces/3_trees::def::decomposition](../4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (A common successful threshold).**

Use $\kappa=1$ in [rule](1_cores.md#5_graphs/1_cores::def::rule). For every input pair a polynomial-time search returns a common successful choice of $b,t$ without receiving any excluded order. For each common excluded order $h\ge3$ the choice satisfies
$$
               b=O(h),\qquad t=b^5=O(h^5),\qquad t\le32(n+1).
$$
The resulting decompositions are admissible with $\alpha=0$.

**Proof.**

On each connected interior try the diagonal classes in color order. Choose the first class for which every member satisfies the single-vertex requirement in [structure](#5_graphs/2_exclusion::prop::structure). Any one of its members may serve as a witness. The class itself is invariant. If no class passes, abandon this attempt. The final closure on the whole piece is always an ordinary closure, even when the seeds were found by a pair-colored calculation.

Starting with $b=2$, put $t=b^5$ and test both trees before doing any group computations. If either tree fails, discard both trees, double $b$ and try again. For $t\ge n$ every nonsingleton class can be split, so every pair-colored closure is full. The first diagonal class qualifies at each root and the ordinary closure is full as well. The empty graph has no roots. There are $O(\log(n+2))$ attempts. The first threshold is $32$ and after a failure we have $t<n$, so the next threshold $32t$ is also at most $32(n+1)$.

At each piece the diagonal classes partition $V(W)$, so testing them all requires at most $|V(W)|$ single-seed closures. One ordinary closure and the boundary checks complete the expansion. Even if a later check fails, the disjoint-interior argument of [count](../4_pieces/3_trees.md#4_pieces/3_trees::lem::count) bounds the work on the partial trees. This proves the polynomial search bound.

For the cost fix any common excluded order $h\ge3$. Choose $C_0\ge1$ with $C_0^5\ge\max(3,c_*)$ for the constant in [structure](#5_graphs/2_exclusion::prop::structure). The first power of two $b\ge C_0h$ satisfies
$$
                b<2C_0h,\qquad b^5\ge\max(3h^3,c_*h^5).
$$
At this value every connected interior admits the required class. The ordinary closure on the whole piece gives $|U_Z|<h\le b$ for every child. By [invariant](1_cores.md#5_graphs/1_cores::lem::invariant) both trees therefore succeed. Earlier success suffices and only decreases the bounds on $b,t$. The proof needs no monotonicity of success and the algorithm needs no value for $C_0$.

Use only the first common successful value for the comparisons. By [trials](1_cores.md#5_graphs/1_cores::prop::trials) there are at most $n$ trials per pair, and their cost is $2^{O(r_t^2)}(n+2)^{O(1)}$. This is admissibility with $\alpha=0$, since the count is polynomial. $\blacksquare$

---

<a id="5_graphs/2_exclusion::thm::exclusion"></a>`thm::exclusion` << [def::exclusion](#5_graphs/2_exclusion::def::exclusion), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Theorem (Complete isomorphism for excluded subdivisions).**

Given just two graphs $G,H$ on at most $n$ vertices each, compute generators of $\operatorname{Aut}(G)$ and $\operatorname{Aut}(H)$ and report nonisomorphism or give one witness $\sigma$. In the positive case this describes
$$
        \operatorname{Iso}(G,H)=\operatorname{Aut}(G)\sigma
                                  =\sigma\operatorname{Aut}(H),\qquad \operatorname{Aut}(H)=\sigma^{-1}\operatorname{Aut}(G)\sigma.
$$
Let $T(n,h)$ denote the worst bit cost on input pairs both excluding a subdivision of $K_h$. For every $h\ge3$ the following bounds hold for two deterministic choices of the list algorithm.

1. With the preliminary list comparison the bound is $2^{O(h+1)}(n+2)^{O(1)}$.
2. With strict descent there are absolute positive constants $C,a,c$ such that
   $$
            T(n,h)\le C\,2^{a\lceil\log(h+2)\rceil^2}(n+2)^c.
   $$
   Equivalently the bound is $h^{O(\log h)}n^{O(1)}$ for $n\ge2$.

The exponents of $n+2$ are absolute. Original vertex and arc colors may be retained as in the graph input convention.

**Proof.**

1. **The preliminary bound.** Use [uniform](#5_graphs/2_exclusion::lem::uniform) and the preliminary choice of $F(b)$ in [pasting](../4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting). We have $b=O(h)$, $r_t=O(r_h)$ and $\min\{b,r_m^2\}\le b$. Hence the parameter exponent is $O(h+1)$. This argument can use [baseline](../3_labels/1_rows.md#3_labels/1_rows::prop::baseline) for every boundary, so it makes no use of the short dual orbit or strict descent.
2. **The square of the logarithm.** Keep the same decomposition. By [descent](../3_labels/7_descent.md#3_labels/7_descent::thm::descent) each boundary has local exponent at most $O(r_b^2)$ regardless of $m$. Take $F(b)=\mathfrak q_b^{O(1)}$ in [pasting](../4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting). Now $r_b^2+r_t^2=O(r_h^2)$. Absorbing the fixed work and absolute polynomial exponents into $C,a,c$ gives the stated inequality. For $h\ge3$ we have $r_h=O(\log h)$. For $n\ge2$ fixed factors and the shift in $n+2$ can be absorbed into $n^{O(1)}$. The entire saving is in the calculation of the boundary constraints. The number of children over a single boundary is unrestricted.

For graphs of different orders we still perform both self-comparisons. A graph with no vertices has the trivial group, and two such graphs have the unique empty isomorphism. The construction ignores optional colors when selecting the cores. Every genuine colored isomorphism still preserves the selection, and the actual color constraints are imposed by [align](../4_pieces/2_pasting.md#4_pieces/2_pasting::lem::align) in all pieces. The promise is used for the cost estimate. A failed structural test discards only the current pair of trees. $\blacksquare$

---

<a id="5_graphs/2_exclusion::rem::costs"></a>`rem::costs` << [def::exclusion](#5_graphs/2_exclusion::def::exclusion), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [3_labels/1_rows::def::row](../3_labels/1_rows.md#3_labels/1_rows::def::row)

**Remark (Where the two bounds differ).**

Take $n=2^{j^2}$ and $h=2^j$ for integers $j\ge2$. By [uniform](#5_graphs/2_exclusion::lem::uniform), $b=O(2^j)$ and $r_t=O(j)$. Both proofs in [exclusion](#5_graphs/2_exclusion::thm::exclusion) spend at most $2^{O(j^2)}$ on the cores, including the polynomial in $n$.

For a list, the largest label orbit has size $k_0\le b$, allowing a factor $2^{O(2^j)}$ in the orbit estimate alone. Each row comes from a child and the child interiors in a piece are nonempty and disjoint. Thus a batch has at most $m\le n$ distinct rows. Substituting $r_m^2=O(j^4)$ in [list](../3_labels/1_rows.md#3_labels/1_rows::cor::list) gives $2^{O(j^4)}$, which still does not imply polynomial time. The [descent](../3_labels/7_descent.md#3_labels/7_descent::thm::descent) estimate uses only $r_b^2=O(j^2)$ in the parameter exponent. This gives $2^{O(j^2)}=n^{O(1)}$ for the lists as well.
