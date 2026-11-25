# 广义创世理论数学首版总报告

数学首版研究何时能用一个合法源态及一套生成规律同时实现各层，何时能从观测恢复状态或区分机制，以及何时能以冲突反例排除共同生成。验收以有明确前提的 Lean 定理、可运行的有限见证及独立复验为依据。定理台账列出 107 项验收主命题，十个核心模块分别链接其适用域、证明和失败边界。[十模块验收对照](MATHEMATICAL_CORE.md) · [定理登记册](../THEOREM_REGISTER.md) · [首版复验](../ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md)

给定合法源态、允许的生成作用和各层观测，**联合实现**要求所有指定读数能由同一个合法源态给出。**规律相容**要求这些作用能在指定的观测层上定义一致的更新。**恢复**另有一个条件，即所有观测上无法区分的源态必须在所求目标上取相同值。三项都有正例，也各有失败见证。[形式化基础报告](FOUNDATION_REPORT.md)

## 共同源态和生成规律

`SourceModel` 以合法性谓词限定源态，以动作给出更新，并要求合法状态经允许的动作后仍合法。观测可以取不同类型，联合读出可以用任意索引族。内部钟由状态或历史上的读出给出。频率、振幅、相位、空间维数与层数都可以在具体应用中另行定义。[源态定义](../GCT/SourceState/Basic.lean) · [作用复合](../GCT/Generator/Basic.lean) · [异类型读出](../GCT/Hierarchy/ObservationOrder.lean) · [内部时间](EMERGENT_TIME.md)

| 问题 | 已验证的条件 | 正例与失败边界 |
| --- | --- | --- |
| 多项读数能否共用一个源态 | 把各路读数组成元组。该元组属于合法源态的联合像时，恰有共同见证存在。若要求多类实现关系恰好是确定函数的图，`exact_graph_iff` 要求每个类别和源态对应唯一允许值。 | 共享的八状态模型有四个可达联合读数。第一位为真和计数为零各自可达，要求二者同时出现则无解。空纤维及多值纤维也会阻止精确的确定实现。[共享模型](../Examples/Integrated.lean) · [相容关系](../GCT/Realization/Relation.lean) · [实现反例](../Examples/Realization.lean) |
| 一层读数能否承载原规律 | 对确定作用，`step_descends_iff` 要求任意同读数的两个状态经同一动作后仍同读数。对关系作用，`projected_step_exact_iff` 要求同读数状态给出相同的后继读数集合。对有限马尔可夫转移，相应条件是每个动作下的下一读数分布相同。 | 联合读出可以承载更新。只保留第一位时，交换两位可使原先相同的读数分开。关系模型中直接复合投影边会拼出无法从给定代表提升的路径。[确定作用](../GCT/Hierarchy/Dynamics.lean) · [关系动作](../GCT/Hierarchy/Relational.lean) · [概率转移](../GCT/Branching/ProbabilisticProjection.lean) · [投影反例](../Examples/ProjectedDynamics.lean) · [路径反例](../Examples/RelationalProjection.lean) |
| 观测可以恢复什么 | `factor_response_iff` 要求目标在完整动作响应的每个等价类上恒定。取目标为源态本身，就要求完整响应区分所有不同源态。解码定义在实际出现的响应上。 | 允许交换两位时，读取第一位的完整响应能恢复两位。只有恒等作用时，第一位的响应无法恢复第二位。[恢复判据](../GCT/SourceState/Response.lean) · [正反例](../Examples/Response.lean) |
| 内部钟何时存在 | 在有限因果关系中，逐边严格递增的自然数钟恰在无环时存在。目标能由钟恢复，还须在同一钟读数的纤维上恒定。 | 周期相位会丢失圈数，有向环会排除严格钟。重参数化保留联合读数需覆盖所有旧组合，传递因果顺序另需保序。[钟解码](../GCT/Time/Clock.lean) · [因果钟](../GCT/Time/CausalClock.lean) · [钟反例](../Examples/CausalClockBoundary.lean) · [重参数化](../GCT/Time/Reparametrization.lean) |
| 信息歧义怎样变化 | 当细读数能确定粗读数，相应细纤维包含在粗纤维中。对归一化的有限分组，细化后的条件 Shannon 熵至多等于原值，取等恰要求同一粗组内的各正权重细组具有相同的目标分布。 | 可逆状态变化可以改变观测歧义。纤维基数和条件熵各自有定义，热力学对应需要另外规定。[有限纤维](../GCT/Entropy/Fibers.lean) · [多类条件熵](../GCT/Entropy/Categorical.lean) · [熵实例](../Examples/CategoricalEntropy.lean) |
| 指定量何时守恒 | 沿全部有限动作词守恒恰要求逐个生成动作守恒。开放模型可另给通量并核对账本平衡。 | 可逆作用也可能改变指定量。随机转移可保持均值，同时把量值 `1` 分别变成 `0` 和 `2`。[守恒](../GCT/Energy/Invariant.lean) · [账本](../GCT/Energy/Ledger.lean) · [期望守恒反例](../Examples/ExpectedInvariant.lean) |

在完整枚举的有限模型上，确定性区分、关系细化、概率细化和联合通量细化都已有可执行判定器。合法输入的完备性、概率表的归一化及读数判等各按对应定理要求。关系模型的无限后继反例显示，各个有限深度分别可以匹配，仍可能无法建立完整的逐步匹配。[四种判定器的复现](FOUNDATION_REPORT.md#隔离复现与证据) · [局部有限定理](../GCT/Hierarchy/RelationalLimit.lean) · [无限后继反例](../Examples/InfiniteBranching.lean)

### 从局部规律反推共同生成

T113 给出两个有限局部概率分布的精确条件。存在保留两个局部边缘、且只支持共同读数一致状态对的联合分布，当且仅当两边对每个共同读数赋予相同概率。构造按共同读数分组，并覆盖零质量组。两边的支持相同仍可因概率不同而无解。即使存在，完整联合分布也可有多种实现。[T113 证明](../GCT/Branching/ObservationCoupling.lean) · [非唯一与同支持反例](../Examples/ObservationCoupling.lean)

T114 将此判据用于受控转移。对每条共同指令和每个合法共同状态，左右局部转移的下一共同读数须同分布。这恰好保证存在定义在整个合法共同域上的联合转移，且两侧都保持指定的完整状态边缘。逐行精确投影足以保持任意预定指令下的各侧有限轨迹。运行实例另需给出合法初态，空共同域允许存在量词退化。三个公平成对律要求 `X=Y`、`Y=Z` 和 `X≠Z` 时，同一变量在各重叠处同分布却无三元联合律。[受控共同转移和轨迹](../GCT/Branching/ControlledObservationCoupling.lean) · [初态与概率反例](../Examples/ControlledObservationCoupling.lean) · [三层反例](../Examples/TripleObservationCoupling.lean)

### 同一八状态基准

合法状态为三个布尔位 `(x,m,t)`，左层读 `(x,m)`，右层读 `(m,t)`。发出指令后，实际写入位为 `b`，状态按同一函数更新为 `(m,b,t)`。确定模式的 `b` 就是指令。随机模式用 `3/4` 的概率写入指令值，反值概率为 `1/4`。T115 把确定更新变成集中在唯一后继的概率转移，在给定读出、初态和指令词时，唯一匹配的逐步指令与读数记录概率为 `1`，偏离的记录为 `0`。终点相同的记录仍可能有不同前缀。[确定性轨迹](../GCT/Branching/DeterministicTrace.lean) · [同末项反例](../Examples/DeterministicTrace.lean) · [共同合法域](../Examples/IntegratedGeneration.lean)

| 问题 | 同一基准的验收结果 |
| --- | --- |
| 共同读出和恢复 | 两侧读数恰在共享 `m` 一致时可联合实现。合用两层读出可唯一确定完整状态。单看左层，两个不同 `t` 的起点可保有相同的全部有限轨迹律。仅改变右侧下一记忆的概率可以使共同转移无解。[联合视图及映射](../Examples/IntegratedGeneration.lean) · [转移冲突](../Examples/IntegratedGenerationBoundary.lean) · [标签遮蔽](../ResearchLogs/2026-11-25-WP-I2-INTEGRATED-GENERATION.md#隔离复验) |
| 两种动力学与守恒 | 两种模式均逐行保留两侧边缘。指定的同一两步记录概率分别为 `1` 与 `9/16`。每个正概率后继保持 `t`，数值化的标签在任意固定有限指令词后保持期望。[模式、轨迹与守恒](../Examples/IntegratedGenerationBoundary.lean) |
| 历史钟与信息 | 正概率完整历史的每次合法单步扩展增加一刻。三步返回的完整状态和初态相同，历史钟分别为 `3` 与 `0`。首指令为真时，下一可见位由第一记忆位决定。只读取第一可见位的条件熵为 `h(3/4)>0`，再读第一记忆时为 `0`。[时钟](../Examples/IntegratedHistory.lean) · [条件熵](../Examples/IntegratedInformation.lean) |
| 反馈与快照分支 | 固定第一条真指令，用两步的记忆保留事件评分。读取记忆的策略达到 `3/4`，只读公共可见历史的策略至多为 `5/8`。从第一步同一个合法快照续接两条指令历史，下一可见位相同，到第三步读真概率分别为 `3/4` 与 `1/4`。同日而记忆相反的左右读出无法拼接。若比较原线的保持，固定原线指令后，分别按 T109、T111 核对确定性下一原线投影或随机下一原线读数律的逐步相容性。[反馈对照](../Examples/IntegratedFeedback.lean) · [合法快照与分叉](../Examples/IntegratedHistory.lean) · [原线独立性](SNAPSHOT_BRANCHING.md) |

## 跨层作用、反馈与分支

- **作用和观察。** 给定低层命令到高层动作的提升，必须分别检查高层状态是否改变，以及后续低层读数能否区分改变后的状态。`equal_length_outputs_iff` 给出所有同读数起点的等长控制历史均不可区分的条件。固定同一起点时，一步未显现的作用仍可能在下一步出现。[一步条件](../GCT/Causality/Feedback.lean) · [等长控制判据](../GCT/Causality/Coupling.lean) · [延迟对照](../Examples/Coupling.lean)
- **路径归因。** 若命令和高层状态可分别指定，强制设置只改高层状态且返回函数保持固定，完整干预表识别该返回函数。被动读数可以由低层直通复现。若强制请求还能绕过高层直接进入返回端，两种机制在整张干预表上也可以一致。[强制读取判据](../GCT/Causality/Coupling.lean) · [直通与旁路对照](../Examples/CouplingIntervention.lean)
- **继承与合流。** `law_inherited` 要求合法初态满足谓词且每一步保持它。确定模型中，两个分支到达同一完整状态后，执行同一后缀会得到相同终态。投影合流后，若每个允许动作保持投影纤维，则任意共同后缀的读数仍一致。事前档案可以区分已经合流的历史。[分支继承](../GCT/Branching/History.lean) · [投影合流](../GCT/Branching/Projected.lean) · [再分歧反例](../Examples/ProjectedBranches.lean) · [历史记录](../GCT/Branching/Retrospective.lean)
- **同一模型上的联合见证。** 八状态模型的首次命令可改变记忆，低层第一步同读数、第二步分歧、第三步完整状态合流。它的标签在每条分支中守恒。另有两状态只在标签上不同，任意共同后缀下的联合读数仍相同。这同时展示可见反馈、规律继承和观测无法恢复的量。[集成模型](../Examples/Integrated.lean)

## 含噪观测的判别与恢复

对给定的两个有限候选，同一个独立重复抽样方案下，观测律不同就可以用事件频率使两类误判率都任意小。判别器所见的完整样本律相同时，任意共享随机规则的两类错误率之和为一。即使每条边缘分布正确，整批复制同一个读数也会破坏独立性带来的判别保证。[有限样本定理](../GCT/Branching/ObservationDiscrimination.lean) · [重复抽样反例](../Examples/ObservationDiscriminationBoundary.lean)

对于等权候选及相同错判代价，最优平均误判率为 `(1−TV(P,Q))/2`。确定性粗化或共享随机读出只有在同一输出混入两种相反的严格似然证据时才增加这一风险。损失可由逐输出抵消的概率差算出。共享有限通道还给出对所有输入的统一收缩上界。固定有限通道能唯一识别先验时，输出总变差同时有统一的正比例下界。可识别的四分之一翻转通道把距离减半，恢复放大因子恰为二。三条均为正且彼此不同的通道行，仍能使两个完全分离的混合先验产生同一分布。[精确误判率](../GCT/Branching/ObservationBayesRisk.lean) · [共享通道损失](../GCT/Branching/ObservationBayesRiskChannel.lean) · [统一上界](../GCT/Branching/ObservationChannelContraction.lean) · [稳定恢复](../GCT/Causality/FiniteReturnStability.lean) · [恢复正例](../Examples/FiniteReturnStability.lean) · [恢复反例](../Examples/FiniteReturnStabilityBoundary.lean)

### 指定机制的预定测试

T118 固定初态 `(false,false,true)` 和两步指令 `[true,false]`。共同记忆模型的第二可见位继承实际第一记忆。直通模型按第一条公开指令重新独立抽取第二可见位。自然运行时，四种两步可见记录的完整律相同。单独设置实际记忆时，模型给出以下精确预测。[完整记录表](../Examples/IntegratedMechanism.lean)

| 条件 | 共同记忆的第二步读真概率 | 独立重抽的第二步读真概率 |
| --- | ---: | ---: |
| 自然运行 | `3/4` | `3/4` |
| 首步后独立设实际记忆为假 | `0` | `3/4` |
| 首步后独立设实际记忆为真 | `1` | `3/4` |

设假后出现真读数会排除精确的共同记忆模型。对固定五次独立试次，直通模型下全假的概率为 `1/1024`，按预定 `0.001` 水平，五次全假是对该直通模型的统计拒绝事件。任一试次的判断依赖初态、实际设值及读出符合协议，五次的概率界另需独立重置。自然低层读出加同一个有限后处理仍然等价。同时读取第一记忆时，事件 `m₁=x₂` 的概率分别为 `1` 和 `5/8`。让直通机制读取设值请求的有理数对照复现了全部可见表。先前的独立设值研究为这种旁路另有 Lean 反例。[排除规则与有理数复算](../ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md) · [已有旁路定理](../Examples/HierarchicalFeedback.lean)

## 现实应用的证据边界

| 应用线索 | 已有的条件化预测 | 用于现实前需要的证据 |
| --- | --- | --- |
| 物质状态与控制 | 满足守恒、方向和预算的二容器模型可到达指定目标。仅提高预算无法打开被禁止的反向动作。 | 给出实际状态、允许的动作、资源计量和守恒测量。对同一目标比较预算与方向约束的不同预测。[二容器对照](../ResearchLogs/2026-11-25-WP-A6.md) |
| 意识、思想与传统名称对应的观察 | 主体隐状态的被动关联可由共同因素或不同返回接口给出。固定共同因素后，独立强制输入可以产生不同的预测。其他对照处理遮蔽、信号对齐和历史可恢复性。 | 指定可测的行为或信号目标、盲法、对照、独立测量及排除信息旁路的条件。[隐藏状态对照](../ResearchLogs/2026-11-25-WP-A2.md) · [其他观察模型](APPLICATION_CATALOG.md) |
| 引力与推进 | 三格周期 Poisson 模型要求零和源，势的常数偏置不可由场差判定。闭合冲量交换中，势值限幅可缩小一步可达范围。 | 明确所采用的物理理论、边界、源和动量交换测量，再比较可区分的场或轨迹预测。[三格模型](../ResearchLogs/2026-11-25-WP-A8.md) |
| 平行宇宙线索 | 同一分支规律可配不同实际性指派。对特定有限分支模型，额外标签或成对抽样可以区分原来在单次读数下等价的模型。 | 由候选物理解释给出可操作的读出、权重和联合抽样规则，再用独立数据比较其预测。[历史实际性复验](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [有限概率对照](../ResearchLogs/2026-11-25-WP-A9.md) · [成对抽样对照](../ResearchLogs/2026-11-25-WP-A9-PAIRED.md) |

当前交付的证据来自 Lean 证明、明确前提下的模型和反例。物理或心理对应仍需区分竞争解释的预测和独立观测。更一般的概率空间、连续和可计算的逆问题各需额外假设。[应用范围](APPLICATION_CATALOG.md) · [待检验假说](../HYPOTHESES.md)

已核对的公开实验数据缺少 T118 所需的中间实际状态设值、初态重置和两步联合读出。Transparent Psi 可复算的是预测随机图片位置的表现，FMI 提供仿真组件的状态接口。对两则现实报告作跨层归因的研究目前停在证据边界。恢复该研究需要操作化的中介测量、独立控制或可区分预测以及排除信息旁路的对照。实际分叉存在和个人跨历史延续也各需可核验的观测定义。[已查公开资料和适用条件](../ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md#公开资料的对应范围) · [快照和现实证据](SNAPSHOT_BRANCHING.md#验收和现实证据)

## 复验入口

- 源码冻结于 `a7e9394350273ebf0b386aecd7bdeb4fcdaeddc1`，Lean 固定为 `4.19.0`，Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。在已配置锁定工具链和 `.lake/packages` 的仓库运行 `bash scripts/replay_mathematical_v1.sh`，从空项目构建目录重放全库与验收输入。复验复制固定依赖检出和已有依赖编译产物，并核对其版本及跟踪源码。[复验脚本](../scripts/replay_mathematical_v1.sh) · [最终验收记录](../ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md)
- 定义、定理与见证按 GCT 编号可定位。基础报告对应模块的正文和复现命令。[定理登记](../THEOREM_REGISTER.md) · [基础报告](FOUNDATION_REPORT.md)
- 隔离基准固定 Lean、Mathlib 和原始提交，记录全库构建、依赖审计、四种判定器及最近六项命题的独立 Lean 验收。[T107 复验](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md)
- 原始研究包的身份、源码复验和历史到现有结论的映射可追溯。重参数化中联合读数的覆盖条件和因果方向条件已发展为 T101。[历史复验](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [重参数化](../ResearchLogs/2026-11-25-WP-04-REPARAMETRIZATION.md)
