---
namespace: 2_closure/2_action
imports:
  - 1_refinement.md
  - ../1_groups/1_actions.md
  - ../1_groups/2_algorithms.md
  - ../1_groups/6_records.md
---

# An action on the individual vertices of a closure

A singleton color is a movable name. Declaring two arbitrary enumerations of newly split classes to be the same fixed palette can rule out the only isomorphism. We instead keep all lifts of each permitted class map.

<a id="2_closure/2_action::def::names"></a>`def::names` << [2_closure/1_refinement::def::closure](1_refinement.md#2_closure/1_refinement::def::closure), [2_closure/1_refinement::def::pairs](1_refinement.md#2_closure/1_refinement::def::pairs), [1_groups/1_actions::def::answer](../1_groups/1_actions.md#1_groups/1_actions::def::answer), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Definition (Candidate maps of classes).**

Compare two colored graphs, with seed sets $A,A'$ and an allowed family $\Pi z$ of seed bijections, $\Pi\in\widehat\Gamma_t$. A genuine map is an isomorphism of the supplied relations with seed restriction in this family. A candidate on the current classes is a coset of bijections of their occurring names, containing the class maps of all genuine maps. It preserves class sizes and, on classes descended from seeds, respects the original allowed family.

Initially intersect the seed family with the fixed vertex-color constraint by [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit). Check the multiplicities of each fixed color outside the two seed sets. If either test fails, reject. Otherwise extend the resulting coset by the unique match of the fixed names outside the seeds. The two sets of names are disjoint.

---

<a id="2_closure/2_action::lem::counts"></a>`lem::counts` << [def::names](#2_closure/2_action::def::names), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Lemma (Moving counts).**

One refinement round updates the candidate or rejects in $(\mathfrak q_t N)^{O(1)}$ bit operations. The new source group is an image of a subgroup of the old one.

**Proof.**

Use a common list of the ordered pairs of arc colors that occur on either side. For every distinct new class write a binary row with three blocks.

1. A single one in the position of its old class.
2. Counts in the refinement rule of [closure](1_refinement.md#2_closure/1_refinement::def::closure), indexed by the old class of the neighbor and by the pair of arc colors. Use one common width on the two sides, sufficient for the larger vertex count, and pad with leading zeros.
3. The new class size in fixed positions.

An old-name map permutes the first block and the class indices in the second, preserving bit positions. It fixes the third block. The rows are distinct because the first two blocks define the new classes. Apply [lists](../1_groups/6_records.md#1_groups/6_records::cor::lists) to the two sets of rows in the old candidate using [translate](../1_groups/1_actions.md#1_groups/1_actions::lem::translate). A genuine isomorphism gives precisely these equalities. Failure therefore certifies that no genuine map exists.

For a successful answer, take the induced maps on new names by finding the image of each row in the appropriate list. Do this for the representative and for the source generators. These are bijections, and on the source generators the lookup respects products by the action on rows. Sizes are preserved by the last block, and old singleton names are tracked by the first block. The source group stays in $\widehat\Gamma_t$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). $\blacksquare$

---

<a id="2_closure/2_action::lem::lifts"></a>`lem::lifts` << [def::names](#2_closure/2_action::def::names), [2_closure/1_refinement::def::closure](1_refinement.md#2_closure/1_refinement::def::closure), [1_groups/1_actions::def::action](../1_groups/1_actions.md#1_groups/1_actions::def::action)

**Lemma (All small splits).**

At a small split the entire family of lifts of the current candidate is a coset with group in $\widehat\Gamma_t$. Its generators can be computed in polynomial time on the input and the current explicit coset.

**Proof.**

Class size is preserved. Each parent is thus sent to a parent with the same number of new names. For each generator and for the representative choose arbitrary bijections between the new names over the corresponding parents. For unsplit parents there is only one choice. On the source adjoin generators of
$$
           \prod_{\substack{C\text{ split}\\2\le |C|\le t}}
                     \operatorname{Sym}(C).
$$
Projection to the parents is surjective on the old source group, since we lifted its generators. Its kernel is exactly the displayed product, because the entire product was adjoined and every kernel element acts within the fibers. Thus every lift is obtained. The extension belongs to $\widehat\Gamma_t$ by [sections](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections). In particular the result contains all lifts realized by genuine isomorphisms. $\blacksquare$

---

<a id="2_closure/2_action::thm::closure"></a>`thm::closure` << [def::names](#2_closure/2_action::def::names), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size), [2_closure/1_refinement::def::closure](1_refinement.md#2_closure/1_refinement::def::closure), [2_closure/1_refinement::def::pairs](1_refinement.md#2_closure/1_refinement::def::pairs)

**Theorem (Computing the possible action on a closure).**

For either closure, one can reject or compute a coset of maps from $D$ to $D'$ between the sets of final singletons. Its group belongs to $\widehat\Gamma_t$ and it contains every genuine restriction. Rejection excludes all genuine maps. The cost is $(\mathfrak q_t N)^{O(1)}$ deterministic bit operations.

**Proof.**

Apply [counts](#2_closure/2_action::lem::counts) and [lifts](#2_closure/2_action::lem::lifts) in the common schedule of [stable](1_refinement.md#2_closure/1_refinement::lem::stable). If a partition changes on just one side or the two sides disagree on class sizes, no genuine map exists. More precisely the size test asks for corresponding sizes under a candidate, without assigning fixed numbers to classes.

At stability the singleton classes are invariant as a collection by size. Restrict the representative and generators to them and take the image. This projection need only preserve coverage. A name map need never have come from a vertex map. The size of each name domain is at most the number of vertices. Store signatures in a dictionary indexed by the current names and compress the generators after each update by [calculus](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus). The number of rounds and the original size of each count array are polynomial, so [accounting](../1_groups/2_algorithms.md#1_groups/2_algorithms::lem::accounting) applies. $\blacksquare$

---

<a id="2_closure/2_action::cor::full"></a>`cor::full` << [def::names](#2_closure/2_action::def::names), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (When all vertices are named).**

If both closures are full, the complete transporter of genuine maps has the same time bound. In particular this holds for graphs made discrete by color refinement and splits of size at most $t$, starting with no seeds.

**Proof.**

The coset from [closure](#2_closure/2_action::thm::closure) acts on all vertices and already respects the seed family. Impose the original vertex colors on vertices and adjacency with arc colors on ordered pairs, using a separate code for nonedges. Include any supplied pair coloring. These are string constraints handled by [explicit](../1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit). Every surviving bijection is genuine, and every genuine one survived. If only one closure is full, equivariance rules out all isomorphisms respecting the prescribed seed family. $\blacksquare$

---

<a id="2_closure/2_action::cor::anchors"></a>`cor::anchors` << [def::names](#2_closure/2_action::def::names), [2_closure/1_refinement::def::closure](1_refinement.md#2_closure/1_refinement::def::closure), [1_groups/1_actions::def::size](../1_groups/1_actions.md#1_groups/1_actions::def::size)

**Corollary (A measured bound from roots).**

Suppose a graph on at most $n$ vertices admits $\kappa$ distinct roots giving full $t$-closure. Against another graph we can decide isomorphism and, on success, compute the complete coset in
$$
                  2^{O(r_t^2+\kappa\log(n+2))}(n+2)^{O(1)}
$$
bit operations. A fixed isomorphism-invariant polynomial-time coloring may be supplied.

**Proof.**

Find one ordered tuple on the source by exhaustive testing. Try every ordered image tuple, using the unique corresponding seed map. For each trial use [full](#2_closure/2_action::cor::full) or reject if the target closure is incomplete. The union comprises exactly the isomorphisms since every isomorphism transports the chosen tuple. Use [merge](../1_groups/1_actions.md#1_groups/1_actions::lem::merge). Finding the source tuple is done only once. If both inputs have such tuples, both self groups can also be computed within this bound even on a negative comparison. $\blacksquare$
