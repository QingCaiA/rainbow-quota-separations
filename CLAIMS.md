# 声明与形式化对应表

[论文](PAPER.md) · [中文摘要](README.zh-CN.md) · [逐项查新](PRIORITY.md) · [源声明和公理](Audit.lean) · [检查输出](verification/check.txt)

下表省略公共前缀 `Rainbow.`。后文的“新增”指相对本项目复用的代码版本。本表不判定学术优先权。

## 读出原问题

| 读法 | 定义或证明 | 来源 |
|---|---|---|
| 宿主边色用对称函数表示，忽略对角。`mass` 对每条边计两次 | [pairs、mass、Caps](Rainbow/Basic.lean)，[Matches](Rainbow/Simultaneous.lean) | 继承 |
| 副本在指定顶点集上单射，所有目标边按无向端点对判异色 | [Graph.Copy](Rainbow/Graph.lean) | 继承 |
| 每个 $n\ge N$ 和每个和为 $\binom n2$ 的 `Fin k → ℕ` 向量均有实现。阈值取满足条件的最小自然数 | [Graph.Universal](Rainbow/Graph.lean) 及各结论中的 `IsLeast` | 继承定义 |
| 无环、连通 | [Graph.Circuit、HasCycle](Rainbow/EmbedGraph.lean)，[Connected](Rainbow/Graph.lean) | 继承 |
| 两个诱导森林及单侧跨部度限制，退化度恰为二 | [Graph.Split、DegeneracyTwo](Rainbow/Criteria.lean) | 取自前作 Nine、Four 两个文件 |
| 更强的逐步删除条件，带有额外三角形的点集 | [Graph.OrderedSplit、Decorated](Rainbow/Criteria.lean) | 新增 |

## 新的图族界

| 论文位置 | 形式化 | 精确范围 |
|---|---|---|
| 引理 2 | [Unequal.debit](Rainbow/Unequal.lean)，[assign、rows](Rainbow/RowShares.lean) | 公共宽度 $b>0$，行总宽 $b$ 至 $2b$，正配额数至多为行数。逐行至多两种标签，全部内部位置能给同一主标签 |
| 定理 3 的配额实现 | [Unequal.construct、transport](Rainbow/PaintRows.lean) | 左部 $k$ 点，右部 $b>0$ 点，$1\le k\le b+1$。逐色核对两个方向之和，换标号保留计数 |
| 定理 3 的结构与量词 | [Graph.ordered_of_copy、simultaneous_ordered、ordered_upper、ordered_threshold](Rainbow/Ordered.lean) | $n\ge\max(2,2k-1)$ 时先选一个染色，再量化所有目标。对于固定的失败图，最终有 $k\le D N$ 且 $N\le2k-1$ |
| 与旧条件的关系 | [Graph.OrderedSplit.split](Rainbow/Ordered.lean)，[Graph.Example.strict](Rainbow/Obstacles.lean) | 新条件推出旧条件。对每个 $t\ge0$ 有满足旧条件却不满足新条件的图 |
| 推论 4 | [Graph.Decorated.excludes、decorated_threshold](Rainbow/Obstacles.lean) | 核非空、最小内部度至少二，每个核点在核外有一对相邻的邻居。允许不同三角形重叠 |
| 定理 5 的强迫向量 | [Book.force_on、deep_witness](Rainbow/DeepBook.lean) | 固定页数和深度 $h\ge3$，每种实现都在第 $h$ 个保留集里含一份全彩虹书图。至少有一种无限制实现 |
| 任意核向外扩展 | [Graph.Branches、Located、extend_core](Rainbow/Branches.lean) | 每个严格包含核的中间点集都能删除一个核外度至多一的点。核本身可以是任意非空图 |
| 定理 5 | [Graph.BranchedBook、BranchedBook.restrict、branches_witness、branches_order](Rainbow/BranchedBooks.lean) | 对固定 $s\ge3,m$，一次选常数及起点，覆盖所有至多 $m$ 点的目标。下界的向量在目标和染色之前选定。上界沿用禁书图构造 |

## 定理 1 的反例与量词

本表省略 `Rainbow.Graph.Example.`。$G_t$ 是大图，$H_t$ 是删去四条边后得到的生成子图。两者都在 `X t` 上。

| 内容 | 形式化 |
|---|---|
| 具体父边、$8+t$ 个顶点、简单连通、退化度二、2-树加入顺序、Split、核外三角形 | [X、lo、hi、step、G、TwoTree、size、sym、loop、connected、degeneracy、order、isSplit、decorated](Rainbow/Witness.lean) |
| 诱导 $B_{t+2}$ 与每条边的公共邻居数上界，包括 $t=0$ | [induced_map、induced、book_cap、book_peak](Rainbow/Witness.lean) |
| 删边集恰好为 $13,34,35,67$，四个核外点各有一个邻居，保留同一书图和同一最大页数 | [H、removed、exactly_four、leaves、image_book、same_book、cut_branches、cut_cap、shared_peak](Rainbow/FourCuts.lean) |
| 删边图的连通性、退化度和划分 | [cut_connected、cut_degeneracy、cut_split](Rainbow/FourCuts.lean) |
| $G_t$ 对每个 $t\ge0$ 的线性阶 | [linear](Rainbow/Obstacles.lean) |
| $H_t$ 对每个 $t\ge1$ 的 $k^{4/3}$ 阶及两族差距 | [cut_order、power_gap、separation](Rainbow/Gap.lean)。最终 $kB^3<C A^3$，任意固定 $M\ge0$ 最终有 $MB<A$。$A=g(H_t,k)$，$B=g(G_t,k)$ |
| 恢复步骤 $i=0,1,2,3$ 每次恰加指定的一条无向边。五个阶段共享结构数据 | [stage、added、start、finish、single_edge、stage_data](Rainbow/Stages.lean) |
| 对每个充分大的 $k$，存在一步给出十二次幂不等式 | [Jump、moving_edge](Rainbow/OneEdge.lean) |
| 存在一个固定步骤，对任意 $K$ 都有某个 $k\ge K$ 给出同样不等式 | [fixed_edge](Rainbow/OneEdge.lean)。这里不交换固定步骤与最终全称量词 |

## 依赖边界

* [Book.pay](Rainbow/Payments.lean)、[paint_mass](Rainbow/Paired.lean)、[Graph.linear_lower](Rainbow/LinearLower.lean) 支持定理 3。旧的等宽 `Rectangle.fill` 与本轮不等宽分配要区分。
* [Book.spine_cover](Rainbow/Packing.lean)、[Book.book_bound](Rainbow/BookLower.lean)、[book_budget](Rainbow/FanBudget.lean)、[Book.all_books](Rainbow/BookUpper.lean) 是第 37 轮的输入。[peel](Rainbow/Peel.lean) 和 [layer_next、layer_mass](Rainbow/Embed.lean) 已用于更早的圈与树扩展工作。
* 本项目不主张 `OrderedSplit` 成立就有超线性阶，不确定 $H_0$ 的阶，不确定三个中间图各自的精确阶，不主张单边的固定步骤对所有充分大的 $k$ 起作用。
* [verify.py](verify.py) 从源码枚举具名公开定理和引理，并比对 [Audit.lean](Audit.lean) 的逐项清单。私有和自动生成的声明也参加整库传递公理审计及 [内核重放](Replay.lean)。
