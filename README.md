# Graph Isomorphism with an Excluded Topological Minor

**Xuda Ye** · Purdue University, Mathematics  
**Deming Chu** · Purdue University, Computer Science  
**Zhihan Zhang** · Université de Montréal, Computer Science and Operations Research

[Project homepage](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/) · [Related paper](https://xuda-ye-math.github.io/Graph-Isomorphism/)

## English

For graphs excluding $K_h$ as a topological minor, graph isomorphism is **fixed-parameter tractable in $h$**.

[**Theorem 1**](Paper/main.pdf#page=3). Suppose two simple undirected graphs each have at most $n$ vertices and neither contains a subdivision of $K_h$. Our deterministic algorithm decides whether the graphs are isomorphic and returns one isomorphism if they are. In either case, it returns **a generating set for each graph’s full automorphism group**.

For $n\ge 2$ and $h\ge 3$, the worst-case number of bit operations satisfies

$$
T(n,h) \le h^{O(\log h)}n^{O(1)}.
$$

The two graphs are the only inputs. The exponent of $n$ is independent of $h$, so $h\le 2^{O(\sqrt{\log n})}$ suffices for [polynomial time](Paper/main.pdf#page=6). [Table 2](Paper/main.pdf#page=6) gives choices of $h$ from maximum degree, treewidth, Euler genus and deletion parameters. For example, maximum degree at most $d$ allows $h=d+2$. A graph may also exclude a subdivision of $K_4$ while having arbitrarily high degree.

If $\sigma$ is an isomorphism from $G$ to $H$, all such isomorphisms form the coset $\mathrm{Aut}(G)\sigma$ when maps are composed from left to right.

### Lean verification

**Lean 4 verifies the bit bounds and outputs for graph and hypergraph isomorphism, the closure results in Section 4 and the parameter choices in Appendix A.** The [verification page](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/verification.html) explains the machine, the encodings and the hypotheses of each result.

| Paper | What the program guarantees | Lean |
| --- | --- | --- |
| [Theorem 1](Paper/main.pdf#page=3) | The input consists of two uncolored graphs. The program returns both generating sets even when the orders differ. | [Graph theorem](Lean/GIE/Integration/Classification.lean#L18-L25) |
| [Corollary 2.4](Paper/main.pdf#page=9) | Both the vertex-list and incidence-matrix encodings allow repeated and empty hyperedges. Decoding counts toward the bit bound. | [Hypergraphs](Lean/GIE/Integration/Classification.lean#L27-L35) |
| [Proposition 4.4](Paper/main.pdf#page=16) and [Corollary 4.5](Paper/main.pdf#page=17) | The closure procedure rejects or returns a coset covering all genuine restrictions. A spanning tuple in the first graph suffices to describe every isomorphism, and the program finds one. | [Closures](Lean/GIE/Integration/Classification.lean#L37-L41) and [tuples](Lean/GIE/Integration/Classification.lean#L43-L46) |
| [Proposition A.2](Paper/main.pdf#page=45) and [Corollary A.3](Paper/main.pdf#page=46) | With a supplied triple the program pays for checking it. Given only the graphs, a single run meets the bound for every common successful triple. | [Test](Lean/GIE/Integration/Classification.lean#L48-L51) and [simultaneous bound](Lean/GIE/Integration/Race.lean#L48-L62) |

The [graph proof](Lean/GIE/Integration/Main.lean#L32-L43) states its classification hypothesis explicitly as `GI.CFSG`. The [bounded-degree library](Lean/External/Graph-Isomorphism/Equivalence/Classification.lean#L17-L24) derives it from [AxiomMath’s proof of the classification of finite simple groups](https://github.com/AxiomMath/CFSG) in the [Tau Ceti](https://github.com/TauCetiProject/TauCeti) formulation. The [final module](Lean/GIE/Integration/Classification.lean#L18-L66) supplies this proof for all the results above.

The [25 December 2026 run](Lean/Build.log#L2335-L2336) compiled **579 modules** from source. The [audit](Lean/Verification/GlobalAudit.lean) checked 944 theorem roots and 174 direct proof dependencies. The [verification guide](Lean/README.md#verification) identifies the reused GI and Mathlib libraries and the separately supplied classification artifacts.

### Why a small boundary matters

[<img src="assets/boundary.svg" alt="The same four paths have leaves split three to one in the first graph and two to two in the second." width="440">](Paper/main.pdf#page=2)

Delete the two diamonds from either graph in [Figure 1](Paper/main.pdf#page=2). Four identical paths remain. Each path can be matched to any path of the other graph by choosing a correspondence of the diamonds. But no single correspondence works for all four. Exchanging the ends changes the split $(3,1)$ to $(1,3)$ and never to $(2,2)$.

In general, a component contributes a coset of possible boundary labelings. There may be many components on the same boundary. [Proposition 8.5](Paper/main.pdf#page=41) compares two colored multisets of these cosets on $b$ points in $2^{O(\log^2(b+2))}N^{O(1)}$ bit operations, where $N$ includes the full input length. The algorithm refines only the cosets that occur.

### Reading routes

| Question | Paper | Proof outline |
| --- | --- | --- |
| How can the algorithm work without knowing $h$? | [Lemma 9.1 and the proof of Theorem 1](Paper/main.pdf#page=42) | [Common threshold](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform) |
| Which maps on the core extend to the whole graph? | [Section 5](Paper/main.pdf#page=20) | [Boundary records](Pseudo-Proofs/4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension) |
| How does the factor improve from $2^{O(h)}$ to $h^{O(\log h)}$? | [Sections 6–8](Paper/main.pdf#page=25) and [Section 9.3](Paper/main.pdf#page=43) | [Strict descent](Pseudo-Proofs/3_labels/7_descent.md#3_labels/7_descent::thm::descent) |
| How are long incidence rows compared? | [Appendix B](Paper/main.pdf#page=47) | [Incidence moments](Pseudo-Proofs/1_groups/5_moments.md#1_groups/5_moments::def::moments) |
| Which group actions can use the bounded-degree result? | [Proposition 3.6](Paper/main.pdf#page=12) | [Hypotheses and notation](Pseudo-Proofs/README.md#using-the-bounded-degree-proof) |
| How does the algorithm handle repeated hyperedges? | [Corollary 2.4](Paper/main.pdf#page=9) and [proof](Paper/main.pdf#page=13) | [Incidence rows](Pseudo-Proofs/5_graphs/3_consequences.md#5_graphs/3_consequences::cor::incidence) |

For two hypergraphs with at most $n$ vertices and at most $m$ explicitly listed edge occurrences each, the [hypergraph corollary](Paper/main.pdf#page=9) gives $n^{O(\log n)}(m+1)^{O(1)}$ bit operations for $n\ge2$. Repeated edges are allowed.

The proof uses Neuen’s [structural results](Pseudo-Proofs/references.md#references::ref::Neuen) and the explicit-action algorithms of [Ye, Chu and Lin](https://xuda-ye-math.github.io/Graph-Isomorphism/). Their revised proof uses a square-root cut. [Corollary 24.12](Paper/README.md#results-from-the-bounded-degree-paper), which we use in Proposition 3.6, is unchanged. The [references](Pseudo-Proofs/references.md) list the precise inputs from earlier work.

The [proof outline](Pseudo-Proofs/README.md#reading-order) has 22 numbered files in five chapters and a bibliography. Start with the [main theorem](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::thm::exclusion) or follow its prerequisites in the [dependency graph](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/Pseudo-Proofs/dependencies.html?graph=1). The [offline reader](Pseudo-Proofs/dependencies.html) searches 102 mathematical entries and 9 references by title, tag or page. Try **Proposition B.6** or **PDF 42**.

Open the [homepage](index.html) or [Lean verification page](verification.html) locally. Keep `Paper/` and `Pseudo-Proofs/` side by side for the links to the 56-page manuscript.

## 中文

若两图均不以 $K_h$ 为拓扑子式，则以 $h$ 为参数的图同构问题是**固定参数可解的（FPT）**。

[**定理 1**](Paper/main.pdf#page=3)　设两个简单无向图各有至多 $n$ 个顶点，且都不含完全图 $K_h$ 的细分作为子图。本文的确定性算法判定两图是否同构，并在同构时给出一个同构映射。无论结果如何，算法都为每个图输出**完整自同构群的一个生成集**。

当 $n\ge 2$ 且 $h\ge 3$ 时，最坏情形下的比特操作次数满足

$$
T(n,h) \le h^{O(\log h)}n^{O(1)}.
$$

只需输入两个图，无需给出 $h$。$n$ 的指数与 $h$ 无关。只要 $h\le 2^{O(\sqrt{\log n})}$，算法就能在[多项式时间](Paper/main.pdf#page=6)内完成。[表 2](Paper/main.pdf#page=6) 给出了如何利用最大度、树宽、欧拉亏格或删除参数选取 $h$。例如，最大度不超过 $d$ 时可取 $h=d+2$。反过来，即使图中不含 $K_4$ 的细分，最大度仍可任意大。

若 $\sigma$ 是从 $G$ 到 $H$ 的一个同构映射，则按从左到右复合映射的约定，从 $G$ 到 $H$ 的所有同构映射恰好组成陪集 $\mathrm{Aut}(G)\sigma$。

### Lean 形式化验证

**Lean 4 已验证图与超图同构的比特复杂度和输出、第 4 节的闭包与元组结果，以及附录 A 的参数选择界。** [验证页](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/verification-zh.html)介绍了计算模型、输入编码及各项结论的适用条件。

| 论文 | 程序保证 | Lean |
| --- | --- | --- |
| [定理 1](Paper/main.pdf#page=3) | 输入只有两张无色图。即使顶点数不同，程序也返回两个完整自同构群各自的生成集。 | [图同构定理](Lean/GIE/Integration/Classification.lean#L18-L25) |
| [推论 2.4](Paper/main.pdf#page=9) | 顶点列表和关联矩阵两种编码都允许重复超边和空超边，解码费用计入比特复杂度。 | [超图同构](Lean/GIE/Integration/Classification.lean#L27-L35) |
| [命题 4.4](Paper/main.pdf#page=16) 和[推论 4.5](Paper/main.pdf#page=17) | 闭包算法或拒绝，或返回一个陪集，覆盖所有满足种子约束的同构在闭包上的限制。若第一张图存在闭包覆盖全图的元组，程序能自行找到并描述全部同构。 | [闭包](Lean/GIE/Integration/Classification.lean#L37-L41)与[元组](Lean/GIE/Integration/Classification.lean#L43-L46) |
| [命题 A.2](Paper/main.pdf#page=45) 和[推论 A.3](Paper/main.pdf#page=46) | 给定参数三元组时，检验费用计入上界。只给两张图时，每个在两图上均成功的三元组都给出同一次运行的时间上界。 | [参数检验](Lean/GIE/Integration/Classification.lean#L48-L51)与[统一时间界](Lean/GIE/Integration/Race.lean#L48-L62) |

[图算法的证明](Lean/GIE/Integration/Main.lean#L32-L43) 将有限单群分类定理显式写成前提 `GI.CFSG`。[最大度项目的 Lean 库](Lean/External/Graph-Isomorphism/Equivalence/Classification.lean#L17-L24) 从 [AxiomMath](https://github.com/AxiomMath/CFSG) 已证明的 [Tau Ceti](https://github.com/TauCetiProject/TauCeti) 版本推出这一前提。[最终模块](Lean/GIE/Integration/Classification.lean#L18-L66)已为上述各项结论代入该证明。

[2026 年 12 月 25 日的验证](Lean/Build.log#L2335-L2336)从源码编译了 **579 个模块**。[全局审计](Lean/Verification/GlobalAudit.lean)从 944 条定理追溯所用公理，并核对了 174 条直接证明依赖。[复核指南](Lean/README.md#verification)列出了复用的 GI 和 Mathlib 库及单独提供的分类定理编译产物。

### 小边界上的匹配问题

在上面的[图 1](Paper/main.pdf#page=2) 中，删去两端的菱形顶点后，每个图都剩下四条相同的路径。只看一条路径时，总能选取一种端点对应使它与另一个图中的任意一条路径匹配。但是，所有路径必须共用同一种端点对应。交换两端只能把叶子的分布从三比一变成一比三，无法得到二比二。

一般地，每个分支都给出一个允许的边界标号陪集，而同一边界上可以连接任意多个分支。[命题 8.5](Paper/main.pdf#page=41) 在 $b$ 个点上比较两份带颜色和重数的标号陪集列表，只细化实际出现的陪集。比特复杂度为 $2^{O(\log^2(b+2))}N^{O(1)}$，其中 $N$ 计入整个输入的长度。

### 阅读路线

| 问题 | 论文 | 证明提纲 |
| --- | --- | --- |
| 未知 $h$ 时如何选择参数？ | [引理 9.1 与定理 1 的证明](Paper/main.pdf#page=42) | [共同阈值](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform) |
| 哪些核心映射可以延拓到全图？ | [第 5 节](Paper/main.pdf#page=20) | [边界记录](Pseudo-Proofs/4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension) |
| 如何把参数因子从 $2^{O(h)}$ 降至 $h^{O(\log h)}$？ | [第 6–8 节](Paper/main.pdf#page=25) 和[第 9.3 节](Paper/main.pdf#page=43) | [陪集的逐层细化](Pseudo-Proofs/3_labels/7_descent.md#3_labels/7_descent::thm::descent) |
| 如何比较子集族的关联矩阵？ | [附录 B](Paper/main.pdf#page=47) | [关联矩](Pseudo-Proofs/1_groups/5_moments.md#1_groups/5_moments::def::moments) |
| 哪些群作用可以直接使用有界度论文的结果？ | [命题 3.6](Paper/main.pdf#page=12) | [假设与记号对照](Pseudo-Proofs/README.md#using-the-bounded-degree-proof) |
| 如何处理重复超边？ | [推论 2.4](Paper/main.pdf#page=9) 和[证明](Paper/main.pdf#page=13) | [关联矩阵的行](Pseudo-Proofs/5_graphs/3_consequences.md#5_graphs/3_consequences::cor::incidence) |

[超图同构推论](Paper/main.pdf#page=9) 允许重边。若每个输入超图有至多 $n$ 个顶点、显式列出至多 $m$ 条超边，则当 $n\ge2$ 时，比特复杂度为 $n^{O(\log n)}(m+1)^{O(1)}$。

证明使用了 [Neuen 的结构定理](Pseudo-Proofs/references.md#references::ref::Neuen) 和 [Ye、Chu、Lin 的有界度图同构论文](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html) 中的显式群作用算法。该文改用平方根切分后，本文命题 3.6 所用的[推论 24.12](Paper/README.md#results-from-the-bounded-degree-paper)保持不变。具体引用见[参考文献](Pseudo-Proofs/references.md)。

[证明提纲](Pseudo-Proofs/README.md#reading-order)共五章，含 22 个编号文件，另附参考文献。可以从[主定理](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::thm::exclusion)读起，或在[交互式依赖图](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/Pseudo-Proofs/dependencies.html?lang=zh&graph=1)中追溯前提。[离线阅读器](Pseudo-Proofs/dependencies.html?lang=zh)支持按标题、标签或页码检索 102 个数学条目和 9 条文献。可试搜 **命题 B.6** 或 **第 42 页**。

[中文主页](index-zh.html)和 [Lean 验证页](verification-zh.html)均可在本地打开。请保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，以便跳转到 56 页手稿的对应页面。

Questions and corrections · 问题与建议请联系 [Xuda Ye](mailto:ye481@purdue.edu)。
