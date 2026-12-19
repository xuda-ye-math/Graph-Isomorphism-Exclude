---
namespace: 5_graphs/5_paths
imports:
  - ../1_groups/1_actions.md
  - ../2_closure/1_refinement.md
  - ../2_closure/2_action.md
  - 2_exclusion.md
---

# Small seed sets from bounded path multiplicity

A few individual vertices can expose many others. We use random choices only to prove the existence of a short tuple. The algorithm checks tuples deterministically by ordinary color refinement and small splits.

<a id="5_graphs/5_paths::def::multiplicity"></a>`def::multiplicity`

**Definition (Bounded path multiplicity at a fixed length).**

Fix integers $r\ge2$, $\mu\ge1$ and a real $c>0$. Let $G$ be a simple graph with $n$ vertices. Require
$$
 \delta(G)\ge c n^{1/r}
 \qquad\text{and}\qquad
 \#\{\text{simple paths of length exactly }r\text{ from }x\text{ to }y\}\le\mu
 \quad(x\ne y).
$$
Put $\nu=n^{1/r}$ and $D=\nu^{r-1}$, so $n=\nu D$. Write $B(x)$ for the vertices at distance $r-1$ from $x$. Set $Q_{xy}=1/D$ for $y\in B(x)$ and zero otherwise. All distances and powers of $Q$ refer to the original graph, even when selecting a subset of vertices.

We work for sufficiently large $n$ with constants depending only on $r,c,\mu$. For powers of fixed length, constants may also depend on that length.

---

<a id="5_graphs/5_paths::lem::spheres"></a>`lem::spheres` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity)

**Lemma (Sphere intersections and walk counts).**

The maximum degree is $O(\nu)$. The path bound holds at each positive length at most $r$. Every nonempty subgraph of minimum degree $\Omega(\nu)$ has $\Omega(n)$ vertices. We have $|B(x)|=\Theta(D)$ and
$$
 |B(x)\cap B(y)|=O(D/\nu)\quad(x\ne y),\qquad
 Q^2\le C\left(\frac{\mathbf 1\mathbf 1^\top}{n}+\frac{I}{D}\right),\qquad
 (Q^i)_{xy}=O_i(1/n)\quad(i\ge3)
$$
entrywise for a constant $C$ and fixed $i$.

**Proof.**

From $v$ take a first edge and then extend without revisiting vertices. This gives
$$
 \deg(v)(c\nu-r)^{r-1}\le\mu n.
$$
For any fixed $\alpha>0$, the same count in a subgraph of minimum degree at least $\alpha\nu$ gives at least $(\alpha\nu-r)^r/\mu$ different ends. Here the implied constant also depends on $\alpha$. If $\mu+1$ shorter simple paths of the same length joined two distinct vertices, extend them at their common end by the same tail, avoiding their union apart from that end. Only a bounded number of vertices need be avoided, and the longer paths would violate the hypothesis.

There are $\Omega(D)$ distinct ends of simple paths of length $r-1$ from each vertex. At most $O(\nu^{r-2})$ are closer. This gives the lower bound on $|B(x)|$. The degree estimate gives the upper bound.

For $1\le j<r$, the distance-$j$ spheres of distinct $x,y$ intersect in $O(\nu^{j-1})$ points. For $j=1$ use the two-path bound. For $j>1$ choose shortest paths from $x,y$ to each common end $z$. Let $w$ precede $z$ on the path from $y$.

- If $w$ is off the first path, append $zw$ to it. For each of the $O(\nu^{j-1})$ choices of $w$ there are at most $\mu$ possible paths and hence at most $\mu$ choices of $z$.
- Otherwise $w$ is in both distance-$(j-1)$ spheres or within distance $j-2$ of $x$. By induction and the degree bound there are $O(\nu^{j-2})$ choices for $w$ and then $O(\nu)$ choices of $z$.

Take $j=r-1$ and divide the sphere intersection sizes by $D^2$ to bound $Q^2$. On the diagonal use $|B(x)|=\Theta(D)$. Multiplication by $Q$ gives $O(1/n+1/D^2)$ per entry since its column sums are bounded. Now $D^2\ge n$, and further fixed powers preserve the bound. $\blacksquare$

---

<a id="5_graphs/5_paths::lem::selection"></a>`lem::selection` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure)

**Lemma (Two sets with many walks).**

Call a vertex exposed when it belongs to the ordinary $t$-closure, with $t\ge\max(5,\mu)$. Let $W$ be the set still unexposed. If $W$ is nonempty, it contains sets $J_0,J_1$ on two copies of $W$, each of order $\Omega(n)$, such that every vertex has at least $\rho\nu$ original neighbors on the opposite selected side and
$$
 (Q^{16})_{xu}\ge c_1/n\qquad(x,u\in J_i,\ i=0,1)
$$
for positive constants $\rho,c_1$. The two sets may overlap on the original graph.

**Proof.**

In the stable partition, every ball about a singleton is a union of classes. Induct on the radius, using that the count of neighbors in any union of classes is constant on a class. Taking differences gives spheres. If an intersection of spheres about exposed vertices has size at most $t$, all its vertices are exposed by the small split rule.

By [spheres](#5_graphs/5_paths::lem::spheres) an unexposed vertex cannot have two exposed neighbors, since their common neighborhood would expose it. Consequently $G[W]$ has minimum degree at least $c\nu-1$ and $|W|=\Omega(n)$.

For each $x$ put $U_x=\{z:(Q^4)_{xz}\ge \alpha/n\}$ for a sufficiently small constant $\alpha>0$. Every row sum of $Q^4$ has a positive lower bound by four applications of the lower bound on the row sums of $Q$. Each entry is $O(1/n)$, so $|U_x|=\Omega(n)$.

Draw one uniform vertex from $G$ independently on each side. Retain $x\in W$ there if its $U_x$ contains that draw. Every cross edge survives with probability bounded below, so the expected number retained is at least $\beta n\nu$ for some fixed $\beta>0$.

Call a same-side pair bad if $|U_x\cap U_y|<\eta n$. The probability that both vertices survive is then at most $\eta$. Delete vertices with more than $\lambda n$ retained bad partners. The expected number of deleted vertices is $O(\eta n/\lambda)$, costing $O(\eta n\nu/\lambda)$ edges. Choose $\lambda$ small compared with $\beta$ and the upper degree constant, and then $\eta$ small compared with $\lambda\beta$. Some outcome retains at least $\beta n\nu/2$ edges.

Each side now has more than $3\lambda n$ vertices, so every two survivors on it have at least $\lambda n$ common good partners. For a good pair,
$$
 (Q^8)_{xy}\ge |U_x\cap U_y|\alpha^2/n^2\ge\eta\alpha^2/n
$$
by symmetry. Sum the product of two such bounds through the common partners. This gives the claimed lower bound on $Q^{16}$, including its diagonal. Prune vertices of cross degree below $\beta\nu/8$ until stable. The loss is at most $\beta n\nu/4$ edges, so both remaining sets have linear size. The powers of $Q$ are unchanged. $\blacksquare$

<a id="5_graphs/5_paths::lem::exposure"></a>`lem::exposure` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure)

**Lemma (One round of exposure).**

Fix the sets from [selection](#5_graphs/5_paths::lem::selection) at the start of the stage. Keep them fixed as the seed set grows. In the current closure on one side let $S$ consist of $s$ exposed vertices with $1\le s\le\epsilon\nu$ for a sufficiently small constant $\epsilon>0$. Let $u$ be an unexposed vertex on that side adjacent to an exposed vertex $v$ on the opposite side. For a sufficiently large constant threshold $t$, adding $15(r-1)$ independent uniform vertices as seeds exposes $u$ with probability $\Omega(s/\nu)$. One draw can be used for all eligible pairs.

**Proof.**

Consider walks from $x_0\in S$ to $x_{16}=u$ with $x_j\in B(x_{j-1})$ at each step. Require
$$
 |B(x_1)\cap S|=1,\qquad \operatorname{dist}_G(x_{15},v)\ge r-1.
$$
Before these restrictions the count is $\Theta(sD^{16}/n)$ by the lower bound in [selection](#5_graphs/5_paths::lem::selection) and the upper bound in [spheres](#5_graphs/5_paths::lem::spheres). For each start, at most $O(sD/\nu)$ first steps fail by the intersection estimate. At most $O(D/\nu)$ last steps fail by the ball bound. For each forbidden step and fixed start, the remaining fifteen steps have $O(D^{15}/n)$ possibilities. The fraction lost is $O((s+1)/\nu)$, leaving $\Theta(sD^{16}/n)$ walks for small enough $\epsilon$.

Use disjoint groups of $r-1$ seed draws at positions $1$ through $15$. Let $M_j$ be the intersection of the distance-$(r-1)$ spheres about the seeds in group $j$. By symmetry, for distinct $z,z'$,
$$
 \Pr(z\in M_j)=(|B(z)|/n)^{r-1}=\Theta(D^{-1}),
 \qquad
 \Pr(z,z'\in M_j)=(|B(z)\cap B(z')|/n)^{r-1}=O(D^{-2}).
$$

A walk passes when each internal position satisfies $x_j\in M_j$ and $|M_j\cap B(x_{j-1})|\le t$. Conditional on $x_j\in M_j$ the expected size of this last intersection is at most $1+O(D)O(1/D)=O(1)$. Markov's inequality gives conditional probability at least $1/2$ of meeting the cap for a fixed sufficiently large $t$. All estimates used to choose $t$ are uniform in the exposed set. By independence the walk passes with probability $\Theta(D^{-15})$.

Every internal vertex on a passing walk becomes exposed in order by the sphere rule in [selection](#5_graphs/5_paths::lem::selection). The last intersection $B(x_{15})\cap N_G(v)$ has at most $\mu$ elements. Indeed append the edge to $v$ to a shortest path from $x_{15}$ to each such neighbor. The distance restriction keeps $v$ off the shortest path, and the penultimate vertex distinguishes the resulting simple $r$-paths. This exposes $u$.

Let $Z$ count passing walks for this pair. Then $\mathbb E Z=\Theta(sD/n)=\Theta(s/\nu)$. Condition on a fixed walk passing. The seed groups stay independent because the conditioning event is a product of one event per position. At each internal position a vertex different from the prescribed one belongs to $M_j$ with conditional probability $O(1/D)$, by dividing the two-point estimate by the one-step pass probability.

Group all walks by the internal positions where they agree with the fixed walk. There are only $2^{15}$ patterns. For a fixed pattern charge $O(1/D)$ at each differing position, even for repeated vertices at different positions. In counting walks after assigning these factors one can drop all restrictions except the prescribed agreements.

- With no agreements the conditional contribution is $O(sD^{16}D^{-15}/n)=O(s/\nu)$.
- If the first agreement is at vertex $y$ in position $j$, the prefix contributes at most a constant times
  $$
     D^{-(j-1)}\sum_{x\in S} D^j(Q^j)_{xy}
       = D\sum_{x\in S}(Q^j)_{xy}.
  $$
  For $j=1$ this is one by the first-step restriction on the fixed walk. For $j=2$ it is $O(1+s/\nu)$, including a possible diagonal term. For $j\ge3$ it is $O(s/\nu)$.
- Every remaining segment, including the one ending at $u$, has fixed endpoints $a,b$ and length $l\ge1$. Its contribution is at most a constant times $D(Q^l)_{ab}=O(1)$, by the entry bounds and $Q_{ab}\le1/D$.

The conditional expected count is therefore bounded. Summing over prescribed walks $P$ gives
$$
 \mathbb E Z^2=\sum_P\Pr(P\text{ passes})\,\mathbb E[Z\mid P\text{ passes}]=O(\mathbb E Z).
$$
Cauchy–Schwarz yields $\Pr(Z>0)\ge(\mathbb E Z)^2/\mathbb E Z^2=\Omega(s/\nu)$. $\blacksquare$

---

<a id="5_graphs/5_paths::lem::growth"></a>`lem::growth` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure)

**Lemma (Exposing a positive fraction in one stage).**

Fix $t\ge t_0(r,c,\mu)$ large enough for [exposure](#5_graphs/5_paths::lem::exposure) and [selection](#5_graphs/5_paths::lem::selection). Whenever vertices remain unexposed, $O(\log\log(n+4))$ more seeds suffice to expose $\Omega(n)$ new vertices of the original graph.

**Proof.**

Fix the two sets from [selection](#5_graphs/5_paths::lem::selection) for the entire stage. Add a large constant number of seeds on each side. Recompute closure after each round. By [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable) exposed vertices stay exposed. Count occurrences in the two copies separately, writing $a\le b$ for the current counts and using either order in a tie.

If at least half of the exposed vertices on the larger side have fewer than $\rho\nu/2$ unexposed neighbors on the smaller side, there are at least $\rho b\nu/4$ edges between exposed sets. Projecting to the original graph loses at most a factor two and leaves at most $2b$ vertices. Prune vertices of degree below $\rho\nu/32$. This discards at most $\rho b\nu/16$ edges. The remaining nonempty subgraph has $\Omega(n)$ vertices by [spheres](#5_graphs/5_paths::lem::spheres), all unexposed at the start of the stage.

Otherwise at least $\rho b\nu/4$ edges run from exposed vertices on the larger side to unexposed vertices on the smaller side. Their unexposed ends are distinct by the common neighbor argument in [selection](#5_graphs/5_paths::lem::selection). Take $s=\min(a,\lfloor\epsilon\nu\rfloor)$ exposed vertices on the smaller side. By [exposure](#5_graphs/5_paths::lem::exposure) and linearity of expectation, a single choice of the additional seeds gives at least
$$
                 \gamma b\min(a,\nu)
$$
new exposed vertices on that side for a constant $\gamma>0$. No independence between ends is required.

Start with more than $2/\gamma$ seeds per side and take $\nu>2/\gamma$. After a growth round the larger count is at least the displayed gain. In a second growth round the smaller side gains at least twice this new larger count while the other count cannot decrease. Thus after two growth rounds the new smaller count is at least $\gamma a\min(a,\nu)$.

Until $a$ reaches $\nu$, this squares $\gamma a$ at least once per two rounds. Starting above two, this takes $O(\log\log(n+4))$ rounds. Thereafter each two rounds multiply the smaller count by at least $\gamma\nu$. Since $n=\nu^r$, only $O_r(1)$ such pairs are possible. The stage must therefore end in the first case. $\blacksquare$

---

<a id="5_graphs/5_paths::thm::seeds"></a>`thm::seeds` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [2_closure/1_refinement::def::closure](../2_closure/1_refinement.md#2_closure/1_refinement::def::closure)

**Theorem (A small set of seeds).**

Under the path hypothesis, some integer $t=t(r,c,\mu)\ge5$ and some set $A$ satisfy
$$
 |A|=O_{r,c,\mu}(\log\log(n+4)),\qquad \operatorname{cl}_t(G,A)=V(G).
$$

**Proof.**

Take $t$ at least $\max(5,\mu)$ and large enough for [exposure](#5_graphs/5_paths::lem::exposure). Starting with no seeds, apply [growth](#5_graphs/5_paths::lem::growth) whenever the closure is incomplete. Each stage adds a fixed positive fraction of the original order, so constantly many stages suffice. Take the union of their seeds. Repeated draws need only one seed name. For bounded orders increase $t$ so that all classes split even with no seeds. $\blacksquare$

---

<a id="5_graphs/5_paths::cor::paths"></a>`cor::paths` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion)

**Corollary (One algorithm with both guarantees).**

On two graphs satisfying the path hypothesis, each of order at most $n$, one deterministic algorithm returns the full answer in $(n+2)^{O_{r,c,\mu}(\log\log(n+4))}$ bit operations. On arbitrary pairs it retains the excluded-order bound for every common excluded order.

**Proof.**

Run [exclusion](2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) and the following trials in round-robin order, returning the first complete answer. For each $5\le t\le\max(5,n)$ and $0\le\kappa\le n$, search both inputs for tuples of at most $\kappa$ seeds giving full closure. Discard a failed trial. For each successful trial use [anchors](../2_closure/2_action.md#2_closure/2_action::cor::anchors) for both self groups with the respective tuple lengths. If the orders differ the cross answer is empty. Otherwise enumerate every image tuple of the source length for the cross comparison. The separately found target witness may have a different length. A negative cross answer still comes with both groups.

Padding tuples by a blank symbol gives at most $(n+1)^\kappa$ tuples on each input. Search and comparison cost
$$
 2^{O(\log^2(t+2)+\kappa\log(n+2))}(n+2)^{O(1)}.
$$
By [seeds](#5_graphs/5_paths::thm::seeds) one trial suffices with constant $t$ and $\kappa=O_{r,c,\mu}(\log\log(n+4))$. If the constant threshold exceeds $n$, the largest tried threshold splits every class. Interleaving polynomially many trials increases the time of either successful method by at most a polynomial factor. The algorithm needs no numerical promise. $\blacksquare$

---

<a id="5_graphs/5_paths::rem::affine"></a>`rem::affine` << [def::multiplicity](#5_graphs/5_paths::def::multiplicity), [5_graphs/2_exclusion::def::exclusion](2_exclusion.md#5_graphs/2_exclusion::def::exclusion)

**Remark (A large clique subdivision in an incidence graph).**

Take the $q^2$ points of $\mathbb F_q^2$ and the $q^2$ lines $y=ax+b$ with the incidence edges. The graph has degree $q$ and at most one common neighbor per distinct pair. Thus [paths](#5_graphs/5_paths::cor::paths) applies with $r=2$, $\mu=1$ and $c=1/\sqrt2$.

Consider the points $(x,x^2)$. Any two with distinct first coordinates determine a unique nonvertical line. No such line contains three of the points, by the quadratic equation. The distinct joining lines give a subdivision of $K_q$. The degree prevents a subdivision of $K_{q+2}$. The least excluded order is therefore $q+1$ or $q+2$, for which [exclusion](2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) alone gives the larger exponent $O(\log n)$ on $n$.
