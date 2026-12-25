# Graph Isomorphism with an Excluded Topological Minor

A component outside a chosen core meets it along a boundary. Even a very small boundary can support many components. Each component may permit several labelings of the boundary, and a single map of the core must respect all these choices at once. This leads to the comparison of multisets of labeling cosets.

[Project](../README.md) · [Paper](../Paper/main.pdf) · [Offline reader](dependencies.html) · [Results](#results) · [Proof at a glance](#proof-at-a-glance) · [Notation](#notation) · [Reading order](#reading-order) · [File overview](#file-overview) · [Dependencies](#dependencies) · [References](references.md)

## Results

The [main theorem](5_graphs/2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) gives one deterministic algorithm whose only inputs are two graphs $G,H$. Let $n\ge2$ bound the order of each graph. For every $h\ge3$ such that neither graph contains a subdivision of $K_h$, the cost in bit operations is
$$
                         h^{O(\log h)}n^{O(1)}.
$$
For all $n\ge0$, including empty and singleton inputs, the bound is $C\cdot 2^{a\lceil\log(h+2)\rceil^2}(n+2)^c$ for absolute positive constants $C,a,c$. The algorithm always returns generators of **both** automorphism groups. It reports nonisomorphism or supplies a witness $\sigma$, in which case the entire isomorphism coset is $\operatorname{Iso}(G,H)=\operatorname{Aut}(G)\sigma=\sigma\operatorname{Aut}(H)$.

Any forbidden topological minor on $h$ vertices gives the same bound, since a subdivision of $K_h$ contains a subdivision of that graph. The [structural parameters](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::structural) give concrete choices of $h$. In particular [polynomial time](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::window) holds throughout $h\le 2^{O(\sqrt{\log(n+2)})}$ when $n$ is the larger input order.

The [labeling-coset theorem](3_labels/7_descent.md#3_labels/7_descent::thm::descent) is useful in its own right. On $b$ points, complete transport of two colored multisets of labeling cosets takes $2^{O(\log^2(b+2))}N^{O(1)}$ bit operations. The exponent of the explicit input length is independent of $b$.

The [transport of subset families](1_groups/5_moments.md#1_groups/5_moments::prop::subsets) is proved for a supplied permutation group in $\widehat\Gamma_t$ in $2^{O(\log^2(t+2))}N^{O(1)}$ bit operations. Applied directly to [hypergraph incidence rows](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::incidence), it gives $(n+2)^{O(\log(n+2))}(m+1)^{O(1)}$ bit operations for $n$ vertices and $m$ explicitly listed edge occurrences.

## Proof at a glance

1. [Cores and boundaries](5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform). Two results of [Neuen](references.md#references::ref::Neuen) provide different guarantees. At the guaranteed threshold, ordinary closure bounds each boundary by $h-1$ and pair-colored closure supplies new seeds using one individualized vertex. One expansion per piece gives a partition of the vertices by the new parts of the cores.
2. [Class maps](2_closure/2_action.md#2_closure/2_action::thm::closure). During refinement, retain all maps of the current classes that pass the tests. Every genuine restriction survives. The original relations still have to be tested on the core.
3. [Boundary records](4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension). Record each component by its type and its coset of admissible boundary labelings. A boundary map extends precisely when it carries the entire multiset of records to the other one.
4. [Strict descent](3_labels/2_parents.md#3_labels/2_parents::prop::step). Group the occupied rows $\Theta x$ by the larger cosets $Rx$. A certificate cuts $R$ down to a proper subgroup containing $\Theta$. Compare only the children that occur. In the abelian case this requires a short orbit of [actual linear forms](3_labels/4_orbits.md#3_labels/4_orbits::thm::orbit), where a bound for lines alone would leave a scalar ambiguity.
5. [Pasting](4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting). Compare each pair once in order of interior size. A single compatible table imposes all boundary constraints in a trial on the core. Lift the solutions and recover the kernel on the attached components.

The same decomposition gives two bounds in [5·2](5_graphs/2_exclusion.md#5_graphs/2_exclusion::thm::exclusion). Try $b=2,4,8,\ldots$ and $t=b^5$ until the checks succeed on both trees. The first common success has $b=O(h)$ and $t=O(h^5)$ for every applicable $h$. The [count](5_graphs/3_consequences.md#5_graphs/3_consequences::lem::unknown) gives at most $4n^2$ boundary list comparisons and $4n^3$ boundary table entries. The [difference](5_graphs/2_exclusion.md#5_graphs/2_exclusion::rem::costs) comes from the work per comparison.

| Comparison on a boundary | Cost per list comparison | Result on graphs |
|:--|:--|:--|
| [Common label group](3_labels/1_rows.md#3_labels/1_rows::prop::baseline) | $2^{O(b+1)}N^{O(1)}$ | $2^{O(h+1)}(n+2)^{O(1)}$ |
| [Strict descent](3_labels/7_descent.md#3_labels/7_descent::thm::descent) | $2^{O(\log^2(b+2))}N^{O(1)}$ | $2^{O(\log^2(h+2))}(n+2)^{O(1)}$ |

Both arguments use the [explicit-action algorithms](1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) of [Ye, Chu and Lin](references.md#references::ref::YCL). In the [nonmodular vector algorithm](1_groups/4_nonmodular.md#1_groups/4_nonmodular::prop::vectors), coprimality leaves only light positions in their coordinate cover. A separate estimate on representation degrees bounds the cost of the line comparisons. [Moments](1_groups/5_moments.md#1_groups/5_moments::def::moments) reduce the comparison of sets of subsets to these linear problems. [Binary rows and marked records](1_groups/6_records.md) then provide the forms needed in the graph calculation.

The [references](references.md) identify the outside mathematical inputs. No canonization bound or formal verification is claimed here.

Four examples illustrate the method. [Paths on one boundary](4_pieces/2_pasting.md#4_pieces/2_pasting::rem::paths) distinguish local matches from a simultaneous match. [Four points](3_labels/2_parents.md#3_labels/2_parents::rem::four) show how a unique candidate can still fail the next refinement. [Even-weight flips](3_labels/5_abelian.md#3_labels/5_abelian::rem::index) express a large-index stabilizer by a small set of equations. The [scope of the hypotheses](5_graphs/3_consequences.md#5_graphs/3_consequences::rem::scope) explains why a bound on degeneracy alone would be different.

## Notation

| Symbol | Meaning |
|:--|:--|
| $G,H,\sigma$ | The two graphs and an isomorphism $\sigma:V(G)\to V(H)$ when one exists. |
| $n,h,T(n,h)$ | Order bound per graph, excluded clique order and worst bit cost. A graph of order $v$ uses $[v]=\{0,\ldots,v-1\}$. |
| $b,t,\kappa$ | Boundary size bound, group parameter and maximum seed tuple length. |
| $L/K,\pi$ | Permutation quotient and projection. The letters of $S_v$ run from $1$ to $v$, with vertex $i$ corresponding to letter $i+1$. |
| $\Lambda,T_{ij}$ | Index set and entries of a compatible table. |
| $N,r_s,\mathfrak q_s$ | [Explicit size](1_groups/1_actions.md#1_groups/1_actions::def::size), $\lceil\log(s+2)\rceil$, $2^{r_s^2}$. Logarithms are binary. |
| $\Gamma,\widehat\Gamma_t$ | An acting group and its [composition-factor class](1_groups/1_actions.md#1_groups/1_actions::def::action), including cyclic factors. |
| $\Pi z,\Pi f$ | [Candidate maps](1_groups/1_actions.md#1_groups/1_actions::def::answer) with $\Pi$ acting on the source. Products act from left to right. |
| $\Theta x,Rx$ | A [row](3_labels/1_rows.md#3_labels/1_rows::def::row) from the labels to the points and its [parent](3_labels/2_parents.md#3_labels/2_parents::def::parent) for $\Theta\le R$. |
| $P_0,L_0$ | The [supplement](3_labels/5_abelian.md#3_labels/5_abelian::def::quotient) in $K$ and its intersection with the chief factor $M$. |
| $\mu(T),\Delta(T)$ | Minimum proper subgroup index and letter domain of a nonabelian simple group $T$. |
| $F(b)$ | Parameter factor for comparing two boundary lists on at most $b$ points. |
| $V,u,X,\delta$ | Simple module of dimension $u$ over $\mathbb F_p$ and a homogeneous leaf of dimension $\delta$ over $E$. |
| $M_\ell,T_\nu,\Sigma$ | Chief layer, individual nonabelian simple factor and sum $\sum_\nu\log\mu(T_\nu)$, counting occurrences. |
| $\mathcal L,\lambda$ | Orbit of nonzero linear forms and a member of that orbit. |
| $(G,S),W,X,D,U_Z$ | A [piece](4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece) with its old boundary, the interior graph, the selected class, the core and the attachment of a component outside the core. |

### Using the bounded-degree proof

The [references](references.md#references::ref::YCL) identify the results used from the bounded-degree manuscript and the matching entries in its proof outline. The parameters below are local to each call.

| Here | In the bounded-degree proof | Where the hypothesis enters |
|:--|:--|:--|
| $\Gamma=L/K$, $t$ | $G=L/D$, $d=t$ | [Explicit actions](1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) require $\Gamma\in\widehat\Gamma_t$. The answer on $L$ includes the denominator. |
| $R\le S_b$, $V=A/B$ | Source degree $a=b$ | The [conjugation section](3_labels/4_orbits.md#3_labels/4_orbits::def::chief) supplies a [permutation source](1_groups/3_slots.md#1_groups/3_slots::def::source). The [sum over slots](1_groups/3_slots.md#1_groups/3_slots::prop::sourced) is $O(\log(b+2))$ even in modular characteristic. |
| $Y$, $\delta$, $\widehat P$ | Leaf group $H$, dimension $m=\delta$, cover $\widehat G$ | For [incidence moments](1_groups/5_moments.md#1_groups/5_moments::prop::subsets) we choose $p$ prime to the group order. The [dimension bound](1_groups/4_nonmodular.md#1_groups/4_nonmodular::lem::weight) gives $\Sigma=O(\log(\delta+2))$ without a source assumption. The [line comparison](1_groups/4_nonmodular.md#1_groups/4_nonmodular::lem::coordinate) uses only light positions. |

## Reading order

1. Both bounds use Chapter 1, Chapter 2, 3·1, Chapter 4 and 5·1–5·2. For the preliminary bound one may skip the permutation-source estimate in 1·3 and all of 3·2–3·7. The tensor construction of 1·3 is needed in both bounds.
2. For the sharper bound add that estimate and 3·2–3·7. In 3·3–3·4 the characteristic of the given section may divide the group order. In 1·4–1·5 we choose the prime ourselves.
3. For hypergraphs alone, go from [binary rows in 1·6](1_groups/6_records.md#1_groups/6_records::cor::lists) directly to the [corollary in 5·3](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::incidence). All its prerequisites are in Chapter 1.
4. For the complete proof in dependency order, start with [References](references.md) and follow the numbered modules below. Module 5·3 treats [structural parameters](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::structural) and the [polynomial range](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::window). Module 5·4 studies [measured local costs](5_graphs/4_parameters.md#5_graphs/4_parameters::thm::adaptive). Taking $h=\max(3,n+1)$ alone gives the usual $(n+2)^{O(\log(n+2))}$ scale for unrestricted graphs.

## File overview

| ID | Module | Role | Key tags |
|:--|:--|:--|:--|
| Ref | [references](references.md) | Locate the external statements and distinguish their respective input conditions. | [`ref::YCL`](references.md#references::ref::YCL) · [`ref::YCLCoordinates`](references.md#references::ref::YCLCoordinates) · [`ref::GPS`](references.md#references::ref::GPS) · [`ref::Wiebking`](references.md#references::ref::Wiebking) · [`ref::Neuen`](references.md#references::ref::Neuen) |
| 1·1 | [1_groups/1_actions](1_groups/1_actions.md) | Fix the bit model, composition width, map order and the meaning of a complete answer. | [`def::size`](1_groups/1_actions.md#1_groups/1_actions::def::size) · [`def::answer`](1_groups/1_actions.md#1_groups/1_actions::def::answer) · [`def::table`](1_groups/1_actions.md#1_groups/1_actions::def::table) · [`lem::merge`](1_groups/1_actions.md#1_groups/1_actions::lem::merge) |
| 1·2 | [1_groups/2_algorithms](1_groups/2_algorithms.md) | Obtain the closed group algorithm, a diagonal test for restrictions and the rules for repeated calls. | [`lem::sections`](1_groups/2_algorithms.md#1_groups/2_algorithms::lem::sections) · [`prop::calculus`](1_groups/2_algorithms.md#1_groups/2_algorithms::prop::calculus) · [`prop::explicit`](1_groups/2_algorithms.md#1_groups/2_algorithms::prop::explicit) · [`lem::restriction`](1_groups/2_algorithms.md#1_groups/2_algorithms::lem::restriction) |
| 1·3 | [1_groups/3_slots](1_groups/3_slots.md) | Construct the tensor factors and bound their cost when a permutation source exists. | [`lem::split`](1_groups/3_slots.md#1_groups/3_slots::lem::split) · [`prop::tensor`](1_groups/3_slots.md#1_groups/3_slots::prop::tensor) · [`prop::sourced`](1_groups/3_slots.md#1_groups/3_slots::prop::sourced) · [`lem::letters`](1_groups/3_slots.md#1_groups/3_slots::lem::letters) |
| 1·4 | [1_groups/4_nonmodular](1_groups/4_nonmodular.md) | Follow one leaf and compare all its translates in a single table on cosets. | [`lem::weight`](1_groups/4_nonmodular.md#1_groups/4_nonmodular::lem::weight) · [`lem::coordinate`](1_groups/4_nonmodular.md#1_groups/4_nonmodular::lem::coordinate) · [`prop::vectors`](1_groups/4_nonmodular.md#1_groups/4_nonmodular::prop::vectors) |
| 1·5 | [1_groups/5_moments](1_groups/5_moments.md) | Choose one characteristic and transport sets of subsets by doubling on compressed spans. | [`lem::detect`](1_groups/5_moments.md#1_groups/5_moments::lem::detect) · [`lem::prime`](1_groups/5_moments.md#1_groups/5_moments::lem::prime) · [`prop::subsets`](1_groups/5_moments.md#1_groups/5_moments::prop::subsets) |
| 1·6 | [1_groups/6_records](1_groups/6_records.md) | Compare binary rows and marked sets of tuples while keeping the original group action. | [`cor::lists`](1_groups/6_records.md#1_groups/6_records::cor::lists) · [`lem::tuples`](1_groups/6_records.md#1_groups/6_records::lem::tuples) · [`prop::nested`](1_groups/6_records.md#1_groups/6_records::prop::nested) |
| 2·1 | [2_closure/1_refinement](2_closure/1_refinement.md) | Define both closures and prove monotonicity and idempotence. | [`def::closure`](2_closure/1_refinement.md#2_closure/1_refinement::def::closure) · [`def::pairs`](2_closure/1_refinement.md#2_closure/1_refinement::def::pairs) · [`lem::stable`](2_closure/1_refinement.md#2_closure/1_refinement::lem::stable) |
| 2·2 | [2_closure/2_action](2_closure/2_action.md) | Move class names and obtain a complete answer when the closure is full. | [`lem::counts`](2_closure/2_action.md#2_closure/2_action::lem::counts) · [`lem::lifts`](2_closure/2_action.md#2_closure/2_action::lem::lifts) · [`thm::closure`](2_closure/2_action.md#2_closure/2_action::thm::closure) · [`cor::full`](2_closure/2_action.md#2_closure/2_action::cor::full) · [`cor::anchors`](2_closure/2_action.md#2_closure/2_action::cor::anchors) |
| 3·1 | [3_labels/1_rows](3_labels/1_rows.md) | Separate row groups and multiplicities and obtain two preliminary bounds. | [`def::row`](3_labels/1_rows.md#3_labels/1_rows::def::row) · [`lem::batches`](3_labels/1_rows.md#3_labels/1_rows::lem::batches) · [`prop::baseline`](3_labels/1_rows.md#3_labels/1_rows::prop::baseline) · [`prop::few`](3_labels/1_rows.md#3_labels/1_rows::prop::few) · [`cor::list`](3_labels/1_rows.md#3_labels/1_rows::cor::list) |
| 3·2 | [3_labels/2_parents](3_labels/2_parents.md) | Refine the present rows by one strict step without listing unoccupied cosets. | [`def::parent`](3_labels/2_parents.md#3_labels/2_parents::def::parent) · [`def::mark`](3_labels/2_parents.md#3_labels/2_parents::def::mark) · [`lem::local`](3_labels/2_parents.md#3_labels/2_parents::lem::local) · [`prop::step`](3_labels/2_parents.md#3_labels/2_parents::prop::step) |
| 3·3 | [3_labels/3_eigenvalues](3_labels/3_eigenvalues.md) | Bound the scalar ambiguity on an elementary abelian section. | [`def::section`](3_labels/3_eigenvalues.md#3_labels/3_eigenvalues::def::section) · [`lem::eigen`](3_labels/3_eigenvalues.md#3_labels/3_eigenvalues::lem::eigen) · [`cor::scalar`](3_labels/3_eigenvalues.md#3_labels/3_eigenvalues::cor::scalar) |
| 3·4 | [3_labels/4_orbits](3_labels/4_orbits.md) | Choose a short projective orbit and recover actual prime-field forms. | [`def::chief`](3_labels/4_orbits.md#3_labels/4_orbits::def::chief) · [`lem::line`](3_labels/4_orbits.md#3_labels/4_orbits::lem::line) · [`thm::orbit`](3_labels/4_orbits.md#3_labels/4_orbits::thm::orbit) |
| 3·5 | [3_labels/5_abelian](3_labels/5_abelian.md) | Choose a chief factor and mark an affine origin by its equations. | [`def::quotient`](3_labels/5_abelian.md#3_labels/5_abelian::def::quotient) · [`lem::supplement`](3_labels/5_abelian.md#3_labels/5_abelian::lem::supplement) · [`prop::affine`](3_labels/5_abelian.md#3_labels/5_abelian::prop::affine) · [`rem::index`](3_labels/5_abelian.md#3_labels/5_abelian::rem::index) |
| 3·6 | [3_labels/6_simple](3_labels/6_simple.md) | Search pair orbits and at most one ordering, using two copies for a complement. | [`lem::projection`](3_labels/6_simple.md#3_labels/6_simple::lem::projection) · [`lem::trivial`](3_labels/6_simple.md#3_labels/6_simple::lem::trivial) · [`lem::links`](3_labels/6_simple.md#3_labels/6_simple::lem::links) · [`lem::proper`](3_labels/6_simple.md#3_labels/6_simple::lem::proper) · [`prop::nonabelian`](3_labels/6_simple.md#3_labels/6_simple::prop::nonabelian) |
| 3·7 | [3_labels/7_descent](3_labels/7_descent.md) | Iterate strict descent to obtain polynomial dependence on the number of rows. | [`thm::descent`](3_labels/7_descent.md#3_labels/7_descent::thm::descent) |
| 4·1 | [4_pieces/1_boundaries](4_pieces/1_boundaries.md) | Encode extension across a common boundary as equality of labeled multisets. | [`def::piece`](4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::piece) · [`lem::separate`](4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::separate) · [`def::type`](4_pieces/1_boundaries.md#4_pieces/1_boundaries::def::type) · [`lem::extension`](4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension) · [`prop::lists`](4_pieces/1_boundaries.md#4_pieces/1_boundaries::prop::lists) |
| 4·2 | [4_pieces/2_pasting](4_pieces/2_pasting.md) | Match the actual boundary names, impose one compatible table and lift the kernel. | [`def::trial`](4_pieces/2_pasting.md#4_pieces/2_pasting::def::trial) · [`lem::align`](4_pieces/2_pasting.md#4_pieces/2_pasting::lem::align) · [`lem::table`](4_pieces/2_pasting.md#4_pieces/2_pasting::lem::table) · [`prop::recover`](4_pieces/2_pasting.md#4_pieces/2_pasting::prop::recover) |
| 4·3 | [4_pieces/3_trees](4_pieces/3_trees.md) | Partition the interiors to bound the number of pieces by the input order. | [`def::decomposition`](4_pieces/3_trees.md#4_pieces/3_trees::def::decomposition) · [`lem::count`](4_pieces/3_trees.md#4_pieces/3_trees::lem::count) · [`thm::pasting`](4_pieces/3_trees.md#4_pieces/3_trees::thm::pasting) |
| 5·1 | [5_graphs/1_cores](5_graphs/1_cores.md) | Choose one class in the interior and take a single ordinary closure on the piece. | [`def::diagonal`](5_graphs/1_cores.md#5_graphs/1_cores::def::diagonal) · [`def::rule`](5_graphs/1_cores.md#5_graphs/1_cores::def::rule) · [`lem::invariant`](5_graphs/1_cores.md#5_graphs/1_cores::lem::invariant) · [`prop::trials`](5_graphs/1_cores.md#5_graphs/1_cores::prop::trials) |
| 5·2 | [5_graphs/2_exclusion](5_graphs/2_exclusion.md) | Find a common threshold by doubling and derive both bounds without an input parameter. | [`def::exclusion`](5_graphs/2_exclusion.md#5_graphs/2_exclusion::def::exclusion) · [`prop::structure`](5_graphs/2_exclusion.md#5_graphs/2_exclusion::prop::structure) · [`lem::uniform`](5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform) · [`thm::exclusion`](5_graphs/2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) |
| 5·3 | [5_graphs/3_consequences](5_graphs/3_consequences.md) | Count boundary comparisons and derive excluded orders and polynomial ranges. | [`lem::unknown`](5_graphs/3_consequences.md#5_graphs/3_consequences::lem::unknown) · [`cor::structural`](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::structural) · [`cor::window`](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::window) · [`cor::incidence`](5_graphs/3_consequences.md#5_graphs/3_consequences::cor::incidence) |
| 5·4 | [5_graphs/4_parameters](5_graphs/4_parameters.md) | Derive running times from the local tests passed by the actual input. | [`def::success`](5_graphs/4_parameters.md#5_graphs/4_parameters::def::success) · [`thm::adaptive`](5_graphs/4_parameters.md#5_graphs/4_parameters::thm::adaptive) · [`cor::race`](5_graphs/4_parameters.md#5_graphs/4_parameters::cor::race) · [`cor::saving`](5_graphs/4_parameters.md#5_graphs/4_parameters::cor::saving) · [`rem::obstruction`](5_graphs/4_parameters.md#5_graphs/4_parameters::rem::obstruction) |

## Dependencies

Arrows run from each input to the result that uses it. An arrow is omitted when a longer path already gives the same dependency. The preliminary bound in 5·2 uses 3·1. Only the sharper bound needs the full descent in 3·7.

```mermaid
flowchart TD
    Ref["References"]
    M11["1·1 Actions"]
    M12["1·2 Group algorithms"]
    M13["1·3 Tensor slots"]
    M14["1·4 Nonmodular vectors"]
    M15["1·5 Subset families"]
    M16["1·6 Records"]
    M21["2·1 Refinement"]
    M22["2·2 Moving names"]
    M31["3·1 Labeling cosets"]
    M32["3·2 Occupied cosets"]
    M33["3·3 Eigenvalues"]
    M34["3·4 Dual orbits"]
    M35["3·5 Affine marks"]
    M36["3·6 Simple factors"]
    M37["3·7 Strict descent"]
    M41["4·1 Boundaries"]
    M42["4·2 Pasting"]
    M43["4·3 Piece trees"]
    M51["5·1 Core trials"]
    M52["5·2 Subdivisions"]
    M53["5·3 Consequences"]
    M54["5·4 Local parameters"]

    Ref --> M12
    M11 --> M12
    M12 --> M13
    M13 --> M14
    M14 --> M15
    M15 --> M16
    Ref --> M21
    M11 --> M21
    M16 --> M22
    M21 --> M22
    M12 --> M31
    M16 --> M32
    M31 --> M32
    M13 --> M33
    M33 --> M34
    M32 --> M35
    M34 --> M35
    M35 --> M36
    M36 --> M37
    M31 --> M41
    M15 --> M42
    M41 --> M42
    M42 --> M43
    M22 --> M51
    M43 --> M51
    M37 --> M52
    M51 --> M52
    M52 --> M53
    M37 --> M54
    M51 --> M54

    classDef main fill:#e0f2ef,stroke:#14796c,color:#063c35,stroke-width:2px
    class M15,M37,M43,M52 main
```
