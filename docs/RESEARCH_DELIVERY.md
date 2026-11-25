# 广义创世理论的形式化交付

给定合法源态、允许的生成作用和各层观测，统一描述有两项可分别核验的要求。**联合实现**要求所有指定读数能由同一个合法源态给出。**规律相容**要求这些作用能在指定的观测层上定义一致的更新。**恢复**另有一个条件，即所有观测上无法区分的源态必须在所求目标上取相同值。三项都有正例，也各有失败见证。[形式化基础报告](FOUNDATION_REPORT.md) · [定理登记册](../THEOREM_REGISTER.md) · [隔离验收与复现](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md)

## 共同源态和生成规律

`SourceModel` 以合法性谓词限定源态，以动作给出更新，并要求合法状态经允许的动作后仍合法。观测可以取不同类型，联合读出可以用任意索引族。内部钟由状态或历史上的读出给出。频率、振幅、相位、空间维数与层数都可以在具体应用中另行定义。[源态定义](../GCT/SourceState/Basic.lean) · [作用复合](../GCT/Generator/Basic.lean) · [异类型读出](../GCT/Hierarchy/ObservationOrder.lean) · [内部时间](EMERGENT_TIME.md)

| 问题 | 已验证的条件 | 正例与失败边界 |
| --- | --- | --- |
| 多项读数能否共用一个源态 | 把各路读数组成元组。该元组属于合法源态的联合像时，恰有共同见证存在。若要求多类实现关系恰好是确定函数的图，`exact_graph_iff` 要求每个类别和源态对应唯一允许值。 | 共享的八状态模型有四个可达联合读数。第一位为真和计数为零各自可达，要求二者同时出现则无解。空纤维及多值纤维也会阻止精确的确定实现。[共享模型](../Examples/Integrated.lean) · [相容关系](../GCT/Realization/Relation.lean) · [实现反例](../Examples/Realization.lean) |
| 一层读数能否承载原规律 | 对确定作用，`step_descends_iff` 要求任意同读数的两个状态经同一动作后仍同读数。对关系作用，`projected_step_exact_iff` 要求同读数状态给出相同的后继读数集合。对有限马尔可夫转移，相应条件是每个动作下的下一读数分布相同。 | 联合读出可以承载更新。只保留第一位时，交换两位可使原先相同的读数分开。关系模型中直接复合投影边会拼出无法从给定代表提升的路径。[确定作用](../GCT/Hierarchy/Dynamics.lean) · [关系动作](../GCT/Hierarchy/Relational.lean) · [概率转移](../GCT/Branching/ProbabilisticProjection.lean) · [投影反例](../Examples/ProjectedDynamics.lean) · [路径反例](../Examples/RelationalProjection.lean) |
| 观测可以恢复什么 | `factor_response_iff` 要求目标在完整动作响应的每个等价类上恒定。取目标为源态本身，就要求完整响应区分所有不同源态。解码定义在实际出现的响应上。 | 允许交换两位时，读取第一位的完整响应能恢复两位。只有恒等作用时，第一位的响应无法恢复第二位。[恢复判据](../GCT/SourceState/Response.lean) · [正反例](../Examples/Response.lean) |
| 内部钟何时存在 | 在有限因果关系中，逐边严格递增的自然数钟恰在无环时存在。目标能由钟恢复，还须在同一钟读数的纤维上恒定。 | 周期相位会丢失圈数，有向环会排除严格钟。重参数化保留联合读数需覆盖所有旧组合，传递因果顺序另需保序。[钟解码](../GCT/Time/Clock.lean) · [因果钟](../GCT/Time/CausalClock.lean) · [钟反例](../Examples/CausalClockBoundary.lean) · [重参数化](../GCT/Time/Reparametrization.lean) |
| 信息歧义怎样变化 | 当细读数能确定粗读数，相应细纤维包含在粗纤维中。对归一化的有限分组，细化后的条件 Shannon 熵至多等于原值，取等恰要求所有正权重细组的目标分布相同。 | 可逆状态变化可以改变观测歧义。纤维基数和条件熵各自有定义，热力学对应需要另外规定。[有限纤维](../GCT/Entropy/Fibers.lean) · [多类条件熵](../GCT/Entropy/Categorical.lean) · [熵实例](../Examples/CategoricalEntropy.lean) |
| 指定量何时守恒 | 沿全部有限动作词守恒恰要求逐个生成动作守恒。开放模型可另给通量并核对账本平衡。 | 可逆作用也可能改变指定量。随机转移可保持均值，同时把量值 `1` 分别变成 `0` 和 `2`。[守恒](../GCT/Energy/Invariant.lean) · [账本](../GCT/Energy/Ledger.lean) · [期望守恒反例](../Examples/ExpectedInvariant.lean) |

在完整枚举的有限模型上，确定性区分、关系细化、概率细化和联合通量细化都已有可执行判定器。合法输入的完备性、概率表的归一化及读数判等各按对应定理要求。关系模型的无限后继反例显示，各个有限深度分别可以匹配，仍可能无法建立完整的逐步匹配。[四种判定器的复现](FOUNDATION_REPORT.md#隔离复现与证据) · [局部有限定理](../GCT/Hierarchy/RelationalLimit.lean) · [无限后继反例](../Examples/InfiniteBranching.lean)

## 跨层作用、反馈与分支

- **作用和观察。** 给定低层命令到高层动作的提升，必须分别检查高层状态是否改变，以及后续低层读数能否区分改变后的状态。`equal_length_outputs_iff` 给出所有同读数起点的等长控制历史均不可区分的条件。固定同一起点时，一步未显现的作用仍可能在下一步出现。[一步条件](../GCT/Causality/Feedback.lean) · [等长控制判据](../GCT/Causality/Coupling.lean) · [延迟对照](../Examples/Coupling.lean)
- **路径归因。** 若命令和高层状态可分别指定，强制设置只改高层状态且返回函数保持固定，完整干预表识别该返回函数。被动读数可以由低层直通复现。若强制请求还能绕过高层直接进入返回端，两种机制在整张干预表上也可以一致。[强制读取判据](../GCT/Causality/Coupling.lean) · [直通与旁路对照](../Examples/CouplingIntervention.lean)
- **继承与合流。** `law_inherited` 要求合法初态满足谓词且每一步保持它。确定模型中，两个分支到达同一完整状态后，执行同一后缀会得到相同终态。投影合流后，若每个允许动作保持投影纤维，则任意共同后缀的读数仍一致。事前档案可以区分已经合流的历史。[分支继承](../GCT/Branching/History.lean) · [投影合流](../GCT/Branching/Projected.lean) · [再分歧反例](../Examples/ProjectedBranches.lean) · [历史记录](../GCT/Branching/Retrospective.lean)
- **同一模型上的联合见证。** 八状态模型的首次命令可改变记忆，低层第一步同读数、第二步分歧、第三步完整状态合流。它的标签在每条分支中守恒。另有两状态只在标签上不同，任意共同后缀下的联合读数仍相同。这同时展示可见反馈、规律继承和观测无法恢复的量。[集成模型](../Examples/Integrated.lean)

## 含噪观测的判别与恢复

对给定的两个有限候选，同一个独立重复抽样方案下，观测律不同就可以用事件频率使两类误判率都任意小。判别器所见的完整样本律相同时，任意共享随机规则的两类错误率之和为一。即使每条边缘分布正确，整批复制同一个读数也会破坏独立性带来的判别保证。[有限样本定理](../GCT/Branching/ObservationDiscrimination.lean) · [重复抽样反例](../Examples/ObservationDiscriminationBoundary.lean)

对于等权候选及相同错判代价，最优平均误判率为 `(1−TV(P,Q))/2`。确定性粗化或共享随机读出只有在同一输出混入两种相反的严格似然证据时才增加这一风险。损失可由逐输出抵消的概率差算出。共享有限通道还给出对所有输入的统一收缩上界。固定有限通道能唯一识别先验时，输出总变差同时有统一的正比例下界。可识别的四分之一翻转通道把距离减半，恢复放大因子恰为二。三条均为正且彼此不同的通道行，仍能使两个完全分离的混合先验产生同一分布。[精确误判率](../GCT/Branching/ObservationBayesRisk.lean) · [共享通道损失](../GCT/Branching/ObservationBayesRiskChannel.lean) · [统一上界](../GCT/Branching/ObservationChannelContraction.lean) · [稳定恢复](../GCT/Causality/FiniteReturnStability.lean) · [恢复正例](../Examples/FiniteReturnStability.lean) · [恢复反例](../Examples/FiniteReturnStabilityBoundary.lean)

## 现实应用的证据边界

| 应用线索 | 已有的条件化预测 | 用于现实前需要的证据 |
| --- | --- | --- |
| 物质状态与控制 | 满足守恒、方向和预算的二容器模型可到达指定目标。仅提高预算无法打开被禁止的反向动作。 | 给出实际状态、允许的动作、资源计量和守恒测量。对同一目标比较预算与方向约束的不同预测。[二容器对照](../ResearchLogs/2026-11-25-WP-A6.md) |
| 意识、思想与传统名称对应的观察 | 主体隐状态的被动关联可由共同因素或不同返回接口给出。固定共同因素后，独立强制输入可以产生不同的预测。其他对照处理遮蔽、信号对齐和历史可恢复性。 | 指定可测的行为或信号目标、盲法、对照、独立测量及排除信息旁路的条件。[隐藏状态对照](../ResearchLogs/2026-11-25-WP-A2.md) · [其他观察模型](APPLICATION_CATALOG.md) |
| 引力与推进 | 三格周期 Poisson 模型要求零和源，势的常数偏置不可由场差判定。闭合冲量交换中，势值限幅可缩小一步可达范围。 | 明确所采用的物理理论、边界、源和动量交换测量，再比较可区分的场或轨迹预测。[三格模型](../ResearchLogs/2026-11-25-WP-A8.md) |
| 平行宇宙线索 | 同一分支规律可配不同实际性指派。对特定有限分支模型，额外标签或成对抽样可以区分原来在单次读数下等价的模型。 | 由候选物理解释给出可操作的读出、权重和联合抽样规则，再用独立数据比较其预测。[历史实际性复验](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [有限概率对照](../ResearchLogs/2026-11-25-WP-A9.md) · [成对抽样对照](../ResearchLogs/2026-11-25-WP-A9-PAIRED.md) |

当前交付的证据来自 Lean 证明、明确前提下的模型和反例。物理或心理对应仍需区分竞争解释的预测和独立观测。更一般的概率空间、连续和可计算的逆问题各需额外假设。[应用范围](APPLICATION_CATALOG.md) · [待检验假说](../HYPOTHESES.md)

## 复验入口

- 定义、定理与见证按 GCT 编号可定位。基础报告对应模块的正文和复现命令。[定理登记](../THEOREM_REGISTER.md) · [基础报告](FOUNDATION_REPORT.md)
- 隔离基准固定 Lean、Mathlib 和原始提交，记录全库构建、依赖审计、四种判定器及最近六项命题的独立 Lean 验收。[T107 复验](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md)
- 原始研究包的身份、源码复验和历史到现有结论的映射可追溯。重参数化中联合读数的覆盖条件和因果方向条件已发展为 T101。[历史复验](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [重参数化](../ResearchLogs/2026-11-25-WP-04-REPARAMETRIZATION.md)
