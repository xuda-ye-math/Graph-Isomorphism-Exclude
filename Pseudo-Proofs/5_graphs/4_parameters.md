---
namespace: 5_graphs/4_parameters
imports:
  - 1_cores.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/3_slots.md
  - ../2_closure/1_refinement.md
  - ../3_labels/7_descent.md
  - ../4_pieces/2_pasting.md
  - ../4_pieces/3_trees.md
---

# Bounds measured on the input

The construction can be used when no structural class has been specified. Here the parameter is certified by the success of explicit tests on both trees. The running time is a bound in terms of those successful tests.

<a id="5_graphs/4_parameters::def::success"></a>`def::success` << [5_graphs/1_cores::def::rule](1_cores.md#5_graphs/1_cores::def::rule), [5_graphs/1_cores::def::diagonal](1_cores.md#5_graphs/1_cores::def::diagonal), [4_pieces/3_trees::def::decomposition](../4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Definition (A successful triple).**

Fix $5\le t\le\max(5,n)$, $1\le b\le t$ and $1\le \kappa\le\max(1,n)$. Use the checked rule with the following selection on every connected remainder $W$. In the invariant order of diagonal classes, take the first class $X$ for which there exists an ordered tuple $\mathbf a$ of at most $\kappa$ distinct vertices of $W$ satisfying
$$
              X\subseteq\operatorname{cl}_t(W,\chi_W,\{\mathbf a\}).
$$
Here $\{\mathbf a\}$ denotes the set of entries. The tuple need not be contained in $X$. Even when $\kappa=1$, existence of one witness differs from requiring every vertex of $X$ to work. Test existence by enumeration before selecting the class. If none qualifies, this attempt fails. Call $(t,b,\kappa)$ successful if the rule succeeds on every piece of both inputs. The successful triple and its recorded witnesses are data that can be checked by repeating the selection and boundary tests.

---

<a id="5_graphs/4_parameters::thm::adaptive"></a>`thm::adaptive` << [def::success](#5_graphs/4_parameters::def::success), [5_graphs/1_cores::def::rule](1_cores.md#5_graphs/1_cores::def::rule), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer)

**Theorem (A bound for every successful triple).**

For each successful triple the complete comparison, with both automorphism groups, takes
$$
                2^{O(\log^2(t+2)+\kappa\log(n+2))}(n+2)^{O(1)}
$$
deterministic bit operations. Without strict descent an additional $O(\min\{b,r_m^2\})$ in the exponent suffices, with $m$ the largest batch size of [decomposition](../4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition).

**Proof.**

The set of qualifying diagonal classes is invariant by [stable](../2_closure/1_refinement.md#2_closure/1_refinement::lem::stable). The first such class is invariant even though the enumeration order of witnesses may depend on the input labels. Pad each tuple to length $\kappa$ with a symbol outside the vertex set. This gives at most $(n+1)^\kappa$ tuples per class, each tested in polynomial time. The checks and [invariant](1_cores.md#5_graphs/1_cores::lem::invariant) give the tree and its strict decreases. The same bounds apply to a failed attempt up to the point of failure.

Use [trials](1_cores.md#5_graphs/1_cores::prop::trials) with one source witness in the last expansion and all possible ordered target images. Do not require agreement with the initially stored target witness. A genuine map sends the source witness to one of the tuples tried. Require $X$ to map onto $X'$ before projecting. A tuple may contain vertices lost in the projection, so two trials may cover the same restriction. Coverage suffices.

By [count](../4_pieces/3_trees.md#4_pieces/3_trees::lem::count) there are at most $n^2$ pieces per graph, so [decomposition](../4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition) holds with $\alpha=\kappa\log(n+2)$. In [pasting](../4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting) use $F(b)=\mathfrak q_b^{O(1)}$ from [descent](../3_labels/7_descent.md#3_labels/7_descent::thm::descent) or the preliminary choice of $F(b)$ given there. In both cases $b\le t$. This adds the costs of attempts in different pieces, including their tuple searches, without multiplying choices at different depths. $\blacksquare$

---

<a id="5_graphs/4_parameters::cor::race"></a>`cor::race` << [def::success](#5_graphs/4_parameters::def::success), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (A uniform choice with a degree guarantee).**

One deterministic algorithm achieves the bound of [adaptive](#5_graphs/4_parameters::thm::adaptive) for every successful triple without receiving it. If $d$ is the larger maximum degree, the triple
$$
                        (t,b,\kappa)=(\max(5,d),1,1)
$$
is successful.

**Proof.**

Once a vertex is a singleton, every class containing one of its neighbors consists solely of neighbors of that vertex after a stable refinement. Each such class has size at most $d$. At joint stability all neighbors are therefore singletons when $t\ge d$. Iterating along paths in a connected graph gives full closure from one seed. This also holds with the complete pair coloring, since the arc color includes the adjacency bit.

At a connected root the initial ordinary closure is thus empty or full. In the former case one seed certifies any diagonal class. The chosen class is nonempty and the next ordinary closure is full. No child is needed. Isolated vertices and empty inputs satisfy the same assertion directly.

There are only polynomially many triples. Simulate their attempts in deterministic round-robin order, including the selection costs. Drop an attempt on structural failure and accept the first completed comparison from a successful attempt, including a negative answer to the isomorphism question. All such answers are correct by [adaptive](#5_graphs/4_parameters::thm::adaptive). One attempt is guaranteed to finish by the degree argument. A direct interleaving of the bit computations has at most polynomial overhead in the number of attempts and the fastest successful running time. An absolute power of that time retains the displayed form. $\blacksquare$

---

<a id="5_graphs/4_parameters::cor::saving"></a>`cor::saving` << [def::success](#5_graphs/4_parameters::def::success), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (A sufficient condition for a smaller exponent).**

Let $d$ be the larger maximum degree. On a family of inputs admitting successful triples with
$$
           \log(t+2)=O\bigl(\log^{3/4}(d+2)\bigr),\qquad
           \kappa\log(n+2)=O\bigl(\log^{3/2}(d+2)+\log(n+2)\bigr),
$$
the algorithm runs in $2^{O(\log^{3/2}(d+2))}(n+2)^{O(1)}$ bit operations.

**Proof.**

Substitute the two inequalities in [adaptive](#5_graphs/4_parameters::thm::adaptive) and absorb $2^{O(\log(n+2))}$ into the polynomial. Use [race](#5_graphs/4_parameters::cor::race) if the triple is not supplied. The existence premise is required on both inputs. $\blacksquare$

---

<a id="5_graphs/4_parameters::rem::obstruction"></a>`rem::obstruction` << [def::success](#5_graphs/4_parameters::def::success), [4_pieces/2_pasting::def::trial](../4_pieces/2_pasting.md#4_pieces/2_pasting::def::trial)

**Remark (A limitation of a single rooted group).**

In $K_{q,q}$ with a perfect matching deleted, label the two parts by the same $q$ column indices. A simultaneous permutation of the indices is an automorphism. Suppose $q-\kappa>t\ge5$. An ordered tuple of at most $\kappa$ vertices leaves at least $q-\kappa$ untouched columns. Choose any $q-\kappa$ of them. Permuting the chosen columns simultaneously on the two sides and fixing the other columns gives a copy of $S_{q-\kappa}$ fixing the tuple.

This group has a simple alternating factor of minimum permutation degree greater than $t$ by [letters](../1_groups/3_slots.md#1_groups/3_slots::lem::letters). Indeed its order $(q-\kappa)!/2$ exceeds $(q-\kappa-1)!$, ruling out an embedding into $S_t$ even for $q-\kappa=6$.

Consequently a single candidate group in $\widehat\Gamma_t$ on the entire graph cannot contain all those automorphisms, by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). This limits one method of producing a full-domain candidate with few roots. It says nothing about a lower bound on graph isomorphism, nor does it exclude smaller cores with multiple trials. We make no assertion that the hypothesis of [saving](#5_graphs/4_parameters::cor::saving) holds on all graphs.
