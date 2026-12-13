# 查新报告与可主张范围

核对日为北京时间 2026 年 12 月 13 日。以可核实原文、公开提交及其定理为比较单位。同账号的前序工作是直接先例，不构成独立评审。以下“新增”仅表示相对已定位文献和版本的差异。

## 原题与时间线

* 2019-03-11 [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 提出 Gallai 染色分布的量级问题。2019-10-30 [Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 改进上下界。[Yan 的早期稿](https://arxiv.org/abs/2303.10748) 首投 2023-03-19，于 2023-09-12 撤回，不按另一条独立有效证明计数。
* [Warwick 报告](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) 封面署期 2023-05-19。第 4 页先用连通图，第 31 页单列四环和所有退化度二图。署期不能确定首次上线日。
* [Wu、Yan 合著预印本 v1](https://arxiv.org/abs/2309.05606) 的提交记录为 2023-09-11 16:41 UTC。[第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2) 定义 1.3、引理 1.4、问题 1.5 对一般图给出起点、单调性和量级问题。逐色非负整数向量有标签，要求从起点到无穷每个 $n$ 上每份合法向量均存在某种回避实现。三角形阶、森林有限性分界、高退化度和退化度二一般界为原有成果。本文研究的删块、同时保证与有限档位判据是对母题的细化。

## 逐项对照

下列同系列工作均已通过匿名 GitHub 接口核对固定提交。按北京时间，这些提交均为 2026 年 12 月 13 日。对应 Lean 文件的改动见[来源说明](NOTICE.md)。

| 本文主张 | 最接近的先例 | 增量与保留意见 |
|---|---|---|
| A 的可删块 | [Hall，1935](https://doi.org/10.1112/jlms/s1-10.37.26)，[Batagelj 与 Zaveršnik，2002-02-28](https://arxiv.org/abs/cs/0202039) 的广义核 | 代表系与单调剥离的一般思想已有。若把一个点是否属于某个合法块视为点性质，顺序独立性本身与广义核思想接近。新增部分集中在颜色来源表、交集限制、可拼接性与配额分层表示的双向等价 |
| A 的阶数 | [树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)、[饱和分类](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)、[连接限制](https://github.com/QingCaiA/rainbow-saturation-transfer/tree/b0b1ec68631e34c128ccfb1891faa8371075d03b) | 原有 $5/4$ 配额实现、树锥下界及补全可直接复用。新检验作用于任意简单图。饱和类三分法是校准，不能重新认领 |
| B 的传播与分离 | 上述连接限制的 View.full、heavy_edge、budget 以及七点扩张 | 已知重连接点间的边形成匹配。此处沿普通非邻点传递一条必须花主色的有向边，允许任意有限步。新例族对所有可能根逐一排除了原三项见证。联合阈值的下界只需取其中一图，这是分离后的短推论 |
| C 的两层限制 | [三片](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)、[四片](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c)、[五片和六片](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) | 两种嵌套前缀支付和松链阶均为已知。把链中割点换成没有共同辐条的三角形中心，再取相关边图的内边，给出任意图的必要条件。这是对 Mark 和 Border 的直接开发，不单列为新指数 |
| C 的整体上界 | [无锥障碍](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[共同标记](https://github.com/QingCaiA/rainbow-diamond-forests/tree/d881f4b92cfae9a2958839619b2d45599c3d71c0)、[森林挂环](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431)、[多种实现合取](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16) | 旧测试分别保留。组合上界及由严格尺度分离得到的逆否推理很短。新增实质在中间判据及严格扩展其适用域。来自不同实现的证书没有被假定共用点集 |
| 旧反例与未覆盖区间 | [缺边分类](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)、[共同邻点](https://github.com/QingCaiA/rainbow-joint-books/tree/7a8fe48972e0aa5b6b433bf9bd8f82611b832595)、[删边预算](https://github.com/QingCaiA/rainbow-deletion-budgets/tree/b486c076d764ee1b247e1371da622056bca16b5c)、[配额对偶](https://github.com/QingCaiA/rainbow-quota-duality/tree/663359c480dc6cd82744a9a8f7e1d078bd6c97c9) | 缺边分类有更强的线性判据。第 87 轮分析的是预删边、禁色和单色星分解，参数与本文固定目标的删块不同。没有主张本指标支配所有单独的旧判据，也没有借用未解决的联合强迫下界 |

## 检索路径和盲区

实际核对了原题和参考文献，证明完成后按题名、作者、arXiv 号、color/colour、prescribed colour class sizes、colour distribution sequence、rainbow H-free、degeneracy two、tree cones、Hall、peeling、anti-Ramsey、triangle chains、$g(H,k)$、$k^{5/4}$、$k^{8/7}$ 交叉查找。又检查了可能发生量词替换的相邻问题。

* [Böttcher、Kohayakawa、Procacci，2010-07-21](https://arxiv.org/abs/1007.3767) 和 [Ehard、Glock、Joos，2019-07-23](https://arxiv.org/abs/1907.09950) 的限色嵌入结果有全局或局部色类条件。它们不提供这里对每份向量的回避实现。[随机图熵转移，2026-08-05](https://arxiv.org/abs/2608.04845) 固定色数、研究随机宿主上的计数，未将其列为直接覆盖本文的结果。
* [OpenAlex 前向引文](https://api.openalex.org/works?filter=cites:W4386655748)、[DataCite](https://api.datacite.org/dois/10.48550/arXiv.2309.05606?include=citations) 和 [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2309.05606) 对所查预印本记录均返回零。Semantic Scholar 返回 HTTP 429。Crossref 题名检索的前几项未匹配。期刊版、改题、索引延迟及缺失链接均可能造成漏检。
* GitHub 按 rainbow 与 quota 搜 Lean 仓库前述范围返回 15 项，未定位同账号之外的候选。认证后的公开代码题名检索命中 [Google DeepMind formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606)。另查固定提交的 Defs、Triangle、DegeneracyTwo 和 MinDegreeThree，已见 `rainbowColorThreshold`、`rainbowColorThreshold_le_of_copy`、`triangle_threshold_theta`、`degen2_threshold_upper` 和 `general_lower`。母题原文的若干结论已有独立形式化。本项目不含其代码。只搜编号或 rainbow H-free 限 Lean 未返回结果，说明代码检索本身有漏项。

**分级判断。** 在可追溯范围内，未找到先前已覆盖上述完整表示等价、传播分离族及豁免后同时阈值的文献。Hall 定理、广义核的想法、配额实现、各尺度存在性和若干直接推论均有不同程度先例。此处给出本轮加强的形式化，不认定首次证明、首次形式化、外部同行评议或任何特定刊物水平。未覆盖未索引、付费、非英语或未公开的全部研究。
