# 查新、归属与结论边界

核对日期为 2026 年 12 月 13 日，北京时间。比较对象是[定理表](CLAIMS.md)中的量词。以下区分数学命题、方法来源和形式化工作。此次没有检出已覆盖整组分离结论的早先解答。公开检索有遗漏风险，未作全球首创、首次证明、首次形式化或同行评审声明。

## 1. 原题时间与先行工作

* [Gyárfás、Pálvölgyi、Patkós、Wales，2019-03-11 初稿，2019-07-26 第四版](https://arxiv.org/abs/1903.04380)研究 Gallai 染色的颜色分布。作者表和题目版本以论文页为准。[Feffer、Fu、Yan，2019-10-30，2020-08-22 修订](https://arxiv.org/abs/1910.13623)改进三角形界并研究切割方法。这些工作的时间不能直接作为一般退化度二问题的提出时间。
* [Yan 2023-03-19 的个人稿](https://arxiv.org/abs/2303.10748)处理三角形，后于 2023-09-12 撤回。能定位到的一般问题公开报告为 [Jun Yan 2023-05-19 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。第 4 页从连通图开始，第 30 页给一般上下界，第 31 页直接询问所有退化度二图的增长阶。封面日期可核，PDF 首次上传时刻不明。
* [Zhuo Wu、Jun Yan，arXiv:2309.05606v1，2023-09-11](https://arxiv.org/abs/2309.05606v1) 中[定义 1.3、引理 1.4、问题 1.5、定理 1.9](https://arxiv.org/pdf/2309.05606v1#page=2)适用于一般简单图。先固定目标和正整数 $k$，再取能覆盖全部 $n\ge N$ 的最小起点。每个配额向量的分量是有编号的非负整数，和为 $\binom n2$。要求存在无彩虹目标的普通边染色。较大禁图的阈值不超过较小禁图的阈值。该文对退化度二只给出线性下界和三角形量级上界，另有退化度至少三的线性阶。
* 这里的两森林条件、它的逆向猜想、同一最大书页数能否决定增长阶，以及四条指定边的比较都是后续研究问题。没有证据将这些具体假设归给上述作者。本文没有解决问题 1.5 的全部退化度二情形。

## 2. 最接近的已有形式化与系列研究

下表各项为公开仓库的固定版本。除另注外，日期以北京时间计。直接复用范围见[许可及来源](NOTICE.md)。

| 日期与来源 | 已有内容 | 本轮比较 |
|---|---|---|
| 2026-12-12 [圈与伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 含环伪森林的三角形阶，按颜色度分层，反向接叶 | 沿用分层损失和选取新顶点的思想。新下界需在深层集合中强迫整本书 |
| 2026-12-12 [风车早期界](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[一般固定风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 蝴蝶图与固定风车的三角形阶，早期已有 $k^{4/3}$ 尺度的强迫向量 | 风车的三角形共一点。本文的书页共边，额外三角形依附于核的不同顶点 |
| 2026-12-12 [退化度二反例及 Split](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c) | 不满足 Split 的固定图有线性阶，已有九点例，跨部矩形每行至多两色 | 本轮将内部后向星与同一行的跨边联动。给出了满足旧条件的线性阶 2-树，因此旧判据的逆向不成立。对原判据覆盖的图，旧的 $\lceil\sqrt2 k\rceil$ 上界系数更小 |
| 2026-12-12 [Split 的极小障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 退化度至多二时至多八点均可分，九点三种极小障碍以及无限障碍族 | 对照对象是划分性质。八点 $G_0$ 满足 Split，与该分类相容。不能从障碍分类推出满足条件的图都超线性 |
| 2026-12-13 [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) | 两页书的三角形阶，固定至少三页的 $k^{4/3}$ 阶，统一上界，公共边覆盖表和小色质量界 | 直接复用。单靠含书的子图关系只给本对照图共同的上界。本轮新增线性反例、删边比较和树扩展证明。该仓库文档标注的研究日为 12 月 12 日，公开提交跨北京时间午夜 |
| 2026-12-13 [五点 2-树及局部颜色数](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 宝石图的 $k^{4/3}$ 阶，全部至少五点 2-树的统一 $O(k^{4/3})$ 上界 | 该界允许较低增长阶。本文在可分的更大 2-树中得到线性阶 |
| 2026-12-13 [多环仙人掌与三角形链](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) | 两圈、花束等图族的匹配阶，三角形链与风车的分离，颜色度扩展方法 | 本文对照两图共享同一个诱导多页书，外加三角形也允许相互重叠。两类工作均使用先找核再接树的思路 |

[Google DeepMind 的 Wu–Yan 形式化](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)已包含[门槛定义](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean#L317)、[一般退化度二界](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean#L82)和三角形精确阶。与该工作比较时核对了源码及实际声明，未将其作为依赖。本文采用有限标签集、对称着色函数和 `IsLeast` 给出有限阈值及界。

## 3. 分项检索

**不等宽行和线性构造。** [Wu 与 Yan 引理 3.3](https://arxiv.org/pdf/2309.05606v1#page=5)已用两种颜色处理新顶点，依靠目标的最小度至少三。等宽行至多两标签有经典别名表先例，见 [Smith、Jacobson，2005](https://www2.stat.duke.edu/courses/Spring06/sta293.2/alias.pdf) 和 [TAOCP Lean 的 alias_exists_nat](https://github.com/tamnd/taocp-lean/blob/9de962c7203b4585ab6ac920f2fb1a243f423eae/TAOCP/V2/S3_4_1.lean#L271)。[Bals 等，2026-11-06](https://arxiv.org/abs/2611.09267)在箱数至少为物品数时得到每箱至多两个碎块，规定箱内总量为平均数的上、下取整。本文使用预先给定且可在 $[b,2b]$ 内各自不同的整行宽度，还需给部内位置同一主色。检索扩展到 variable-sized bin packing、item fragmentation、two fragments、alias method、nonuniform loads。分配问题本身可能有其他表述，不单独声称装箱引理首创。候选增量是把这个分配和两个有序团结合，推出所有彩虹子图的删除条件及严格更广的线性充分判据。

**同一书图和单边效应。** 另查 booksize、common neighbours、2-tree、triangle expansion、decorated triangle、pendant vertices、forest extension、edge addition/deletion、rainbow graph threshold。对照 [Schiermeyer、Soták，2012](https://arxiv.org/abs/1210.6924) 的反彩虹色数、[Zou 等，2018](https://arxiv.org/abs/1802.04930) 的 Gallai–Ramsey 书图、[Chen、Ning，2023](https://arxiv.org/abs/2302.00851) 的最小颜色度与共边彩虹三角形、[Gao、Wu、Xue，2023，2026 修订](https://arxiv.org/abs/2311.15289) 的广义 theta 禁图计数，以及 [Benevides、de O. Bastos，2026](https://arxiv.org/abs/2609.23179) 的染色计数。以上条件都不能直接替代对所有指定全局配额的存在量词。没有检出同样的四边对照或固定单边幂次差距。四步连乘和有限鸽巢推理属常规推论，关键在于两端图的精确阶与共同结构。

**接树后的下界。** 图内包含一本书只能给出阈值上界。这里保证每种实现都在高颜色度剥离后的集合中留下一本全彩虹书，因而能从任一页向外扩展。查找了 rainbow book with leaves、attachment、rooted book、prescribed multiplicities、color class sizes、rainbow H-free coloring、colour distribution sequence、g(H,k) 及中文“禁彩虹图、逐色配额、颜色分布、退化度二、书图”。未检出在同一全局配额模型下直接给出整族匹配下界的早先论文。扩展技术和源质量估计已有明确前作。

## 4. 可见范围

检索覆盖网页、arXiv 摘要及原文、引文资料和 GitHub 代码。GitHub 的 `is:public` 限定在一次查询中漏掉已知样本，撤去该限定并只比对公开命中后，`rainbowColorThreshold extension:lean` 读到上述 Google DeepMind 项目的五个文件，准确论文题名命中该项目的三个文件。另查 BranchedBook、OrderedSplit、rainbow、book、quota 等组合及 TeX、Coq/Rocq、Isabelle 后缀，没有找到可直接复用的同范围证明。术语和索引延迟可能造成漏检。

在线 OpenAlex 与 Semantic Scholar 引文请求返回 HTTP 429。另核读前一日保存的公开 OpenAlex 题名列表，其中[三角形早期论文](https://openalex.org/W2921953080)、[后续论文](https://openalex.org/W3034771006)、[联合预印本](https://openalex.org/W4386655748)对应 10、1、0 条记录。题名中涉及书图和更大完全图的条目已另行区分。这个清单不保证完整或最新。未能排除其他语言、学位论文、付费库未索引内容、传播中的证明、未公开研究以及不同记号下更强的一般结果。
