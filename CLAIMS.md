# 从数学陈述查到 Lean 证明

[论文](PAPER.md) · [全部公开定理的类型、公理与重放](verification/check.txt) · [审计入口](Audit.lean) · [来源](NOTICE.md)

下表中新定理默认在 `Rainbow.Core88`。输入图是任意类型上的有限点集 $S$ 和邻接关系 $G$，需要时显式给出对称、无圈和大小假设。`LinearOrder` 仅用于把每条边取一个代表和有限集合的判等，任何编号都可以。后文的上界和阶均要求最小起点存在。

| 论文对象 | 声明与文件 | 需要核对的量词 |
|---|---|---|
| 配额、彩虹、起点 | [mass](Rainbow/Basic.lean)、[Matches](Rainbow/Simultaneous.lean)、[Graph.Copy 与 Graph.Universal](Rainbow/Graph.lean#L16)、[Hinge.Order](Rainbow/OrdersIff.lean#L7) | 逐项、从某点起所有阶数、每一合法向量、存在染色、无向边两两异色。自然数常数和最终性 |
| A，局部检验 | [front、menu、Fits、Move、Locked、core](Rainbow/Offers88.lean#L16) 与 [hall](Rainbow/Offers88.lean#L51) | 每个候选块可选自己的右点集，一次选择对该块全部边子集同时有效。`none` 为共享符号。调用 [Mathlib Hall 定理](Rainbow/Hall88.lean#L249) |
| 引理 1，终点唯一 | [move_restrict、untouched、invariance、greatest、terminal、empty_iff](Rainbow/Offers88.lean#L56) | 任意非空交、任意合法一步、非空核自身锁住、无合法步时余集等于核 |
| 引理 2，双向 | [clear_of_layers、assignment](Rainbow/Trace88.lean#L23) 与 [prepend、trace_iff、step_iff](Rainbow/Glue88.lean#L8) | 列表匹配延至非边和反向点对，归纳拼接时颜色取不交和。抽象可表示性与空核等价 |
| A，真实区间 | [finite_host、extends_old、simultaneous、upper、rounded、exact_order、cone_law](Rainbow/Threshold88.lean#L12) | 先存在同一实现再量化目标。任意目标的上界，删一点消环时的匹配下界，至少五点树锥上的双向判据 |
| 引理 3–4 | [Sends、Jam、Scene.receive、Scene.forced、Scene.clash、jam_blocks](Rainbow/Relay88.lean#L17) | 允许任意有限次传播。每条边两端必须在同一根的邻域外。两种终止冲突均可排除 |
| B，例族 | [Ladder.chain、blocked、forest](Rainbow/Ladder88.lean#L76)、[no_conflict、no_test](Rainbow/Escape88.lean#L105)、[family](Rainbow/Sharp88.lean#L24)、[graded](Rainbow/Applications88.lean#L64) | 所有自然数 $n\ge2$，旧检验遍历所有根，新核非空、删一点森林、规模无界、两个版本的指标和真实精确阶 |
| B，同时保证 | [Enforce、sharp](Rainbow/Sharp88.lean#L36) | 布尔参数取真时豁免旧检验拒绝的图。允许不同目标有各自的匹配。下界固定使用 $H_2$ |
| C，一层与两层 | [Hub、Toll、UniqueToll、unique_toll、toll_bound](Rainbow/Triangle88.lean) 和 [Branch、Deep、UniqueDeep、deep、deep_bound](Rainbow/Double88.lean) | 任意目标，逐边讨论。两次实现分别来自 [marked](Rainbow/Upper78.lean) 和 [marked6](Rainbow/Orders86.lean)。[hub_triangle](Rainbow/Applications88.lean#L10) 不要求链状结构 |
| C，六档基线 | [price、ordered](Rainbow/Scales88.lean)、[Accept、score、ceiling、envelope、necessary、close](Rainbow/Index88.lean) | 旧版次序为 $1,6/5,5/4$ 三个幂次再接对数修正的 $4/3$、纯 $4/3$ 与三角形阶。`Floor` 对每个合格起点给下界 |
| C，七档 | [value、test、grade、strict、first_failure、seven_bound、seven_floor、seven_exact、retained](Rainbow/Seven88.lean) | 加入 $8/7$ 阶。`strict` 量化任意较小、较大两档和每个固定自然数倍。`seven_exact` 显式要求相应下界 |
| C，完整适用域 | [frontier、saturated](Rainbow/Frontier88.lean#L40) 与 [seven_saturated、seven_frontier](Rainbow/Applications88.lean#L28) | 至少五点、退化度至多二、边数达到上限。另一条要求有环、至少两点、指定反馈点。只在非空核分支给出后一类的精确阶 |

### 前置定理的用途

* [Cone.noncone](Rainbow/Forcing.lean) 和 [Graph.linear_lower](Rainbow/LinearLower.lean) 控制线性分支。[Canopy.lower](Rainbow/Root.lean)、[Link84.cover_of_feedback](Rainbow/Forest84.lean) 给删一点消环类下界。
* [Canopy.construct](Rainbow/Layers.lean)、[View.budget](Rainbow/Early84.lean)、[View.full](Rainbow/Propagation84.lean)、[Link84.exclude](Rainbow/Transfer84.lean) 分别提供存在性、可用颜色和原三项拒绝条件。
* [Crown.reject](Rainbow/Ceiling77.lean)、[Ports.bound](Rainbow/Orders80.lean)、[Rainbow.realize](Rainbow/Realize.lean) 与 [Graph.part_acyclic](Rainbow/SplitOne.lean) 给出三个较高上界。第 77、80 轮的充分性问题没有被这三条旧输入解决。
* [Hinge.exact_completion](Rainbow/Blocks.lean) 和 [Hinge.decide_apex](Rainbow/Decision.lean) 用于标定饱和类。指数本身与旧树锥分类分支均不计为新结论。

[样例账本](verification/examples.json) 仅记录 Python 运行输出，未作为证明输入。除上表中有单独证明的例族外，示例表不主张有新的逐例形式化。
