# 广义源态与生成规律的形式化基础

核验基准为 `main` 上的 `1bef00bad68be80dbb1a2ca0a1ed17dfbd79a28a`，覆盖 97 项本地验收主命题（GCT-T011 至 GCT-T107）。通用接口允许任意状态类型、多种输出形态和有限动作词，无需预设层数、空间维数或频谱表示。[形式化交付](RESEARCH_DELIVERY.md) · [定理台账](../THEOREM_REGISTER.md) · [综合验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md)

## 何时能够统一描述

给定候选模型，先指定合法源态域、允许的动作及作用之后的合法状态。把同一状态上的不同读数组成联合读出。**多项读数能由同一个合法源态实现，当且仅当其元组位于联合读出的像中。某层的实际读数能独立承载同一确定生成规律，当且仅当每个动作都保持该读出的等价类。** 联合实现、动态相容及源态可恢复各有独立的判据。

识别范围取决于所给动作和测量。目标在完整响应的每个纤维上都恒定时，才可唯一从已实现的响应恢复。两份竞争模型对已测事件给出同一分布时，区分它们需要能产生不同预测的新观察或干预。[响应商](../GCT/SourceState/Response.lean) · [分支观测概率](../GCT/Branching/ObservationLaw.lean)

| 要求 | 判据和正例 | 失败见证 |
| --- | --- | --- |
| 合法源态及生成 | `run_append` 给出有限动作词的复合。显式布尔模型的合法域非空，且动作可改变读数。 [有限生成](../GCT/Generator/Basic.lean) · [源态实例](../Examples/SourceState.lean) | 空合法域没有源态。复合动作也可能无法由单个标签表示。 [源态反例](../Examples/SourceState.lean) · [动作反例](../Examples/Generator.lean) |
| 多类关系的确定实现 | `exact_graph_iff` 要求每个类别、每个源态的允许输出恰有一个值。 [精确图](../GCT/Realization/Relation.lean) · [正例](../Examples/Realization.lean) | 空纤维没有实现。若允许输出有两个值，任何确定选择都会遗漏一个。 [反例](../Examples/Realization.lean) |
| 观察恢复 | `factor_response_iff` 要求目标在每个完整响应类中恒定。交换两位的响应能恢复两位。恢复整个源态要求完整响应区分所有不同源态。 [响应商](../GCT/SourceState/Response.lean) · [交换见证](../Examples/Response.lean) | 恒等动作下，仅登记第一位，第二位不可恢复。 [反例](../Examples/Response.lean) |
| 读出承载确定规律 | `step_descends_iff` 要求同读数状态经同一动作后仍同读数。唯一相容更新定义在实际读数上。共享模型的联合读出满足条件。 [动作下降](../GCT/Hierarchy/Dynamics.lean) · [联合模型](../Examples/Integrated.lean) | 只读第一位时，交换两位可使同读数变成不同读数。 [反例](../Examples/ProjectedDynamics.lean) |
| 层级路径一致 | `agree_on_reached` 说明两条路径若各自与同一源域上的起讫观察相容，则在实际出现的上层读数上一致。 [路径定理](../GCT/Hierarchy/Projection.lean) · [菱形见证](../Examples/Hierarchy.lean) | 在无源态见证的读数上，两条相容路径可以给出不同结果。 [反例](../Examples/Hierarchy.lean) |
| 多个请求联合实现 | `joint_reachable_iff` 刻画共享模型中联合读数的可达像，四种读数均有路径见证。 [共享有限模型](../Examples/Integrated.lean) | 第一位可以为真，计数也可以为零，同时要求二者时无可行源态。 [反例](../Examples/Realization.lean) |
| 关系路径精确提升 | `projected_step_exact_iff` 要求同读数状态有相同的后继读数集合。在此前提下，有限投影路径可从给定上层代表提升。 [关系投影](../GCT/Hierarchy/Relational.lean) · [多后继正例](../Examples/RelationalProjection.lean) | 直接复合投影边可拼接彼此不相容的上层路径。这里的判据处理存在可行路径的有限可达性。 [反例](../Examples/RelationalProjection.lean) |

完整响应记录每个允许的有限动作词（含空词）的结果。前接相同动作词保持完整响应等价，因此能在响应级别定义更新。选定的瞬时读出是否足够，取决于每个动作能否保持其纤维。联合读出满足条件时，各坐标仍需分别检查。[完整响应与动作下降](../GCT/Hierarchy/Dynamics.lean)

完整响应是保留原读出并能承载所有总确定动作的最小细化。任一与动作相容的读出只要能确定原读出，就能确定完整响应。有限倒计时模型的最短充分截断长度等于计数上限，因而跨模型选定同一个固定长度可能漏掉差异。完整响应仍可让不同源态保持等价。[最小动态细化](../GCT/Hierarchy/ResponseRefinement.lean) · [倒计时实例](../Examples/ResponseRefinement.lean)

在总确定作用下，若合法状态数为 `n`，初始读数有 `c` 个类，则长度至 `n-c` 的响应已足以判断完整响应等价。若两个状态确实能区分，则有长度至多 `n-2` 的动作词可以区分。单动作链可达到这一上界。动作族无限时，给定长度内仍可能有无限多种动作词。[区分长度定理](../GCT/Hierarchy/FiniteHorizon.lean) · [达到上界的实例](../Examples/FiniteHorizon.lean)

对可执行的确定性响应，`findDifference` 在完整的有限动作表中搜索。若状态表也完整，表长为 `m`，限制词长至 `m-2` 即可判定完整响应等价。返回的动作词确实区分两个响应。完整输入下，空结果等价于完整响应相等。漏动作或搜索过短同样可能得到空结果。读数须可判等。[有限区分器](../GCT/Hierarchy/FiniteDistinguisher.lean) · [运行对照](../ResearchLogs/2026-11-25-WP-06-FINITE-DISTINGUISHER.md)

对于同一源域，如果每个细读数纤维都包含在单一粗读数纤维中，则实际细读数到实际粗读数存在唯一降级。任意索引族的联合读出是各路读出的最小共同细化。允许用不同类型表示每一路，联合元组仍需由同一个源态见证。[信息序](../GCT/Hierarchy/ObservationOrder.lean) · [异类型实例与反例](../Examples/ObservationOrder.lean)

最大共同粗化保留每一路观察都能独立确定的全部信息。两源态若能经有限步单路同读数的边连接，公共读数恰好相同。两个坐标联合时可以恢复源态，公共读出却可能恒定。若两路都含同一标签，有限模型的公共读出可以恰好保留该标签。[公共信息判据](../GCT/Hierarchy/CommonObservation.lean) · [坐标与标签对照](../Examples/CommonObservation.lean)

若确定性动作保持各路读出纤维，它也保持联合与公共读出的纤维。对多后继动作，各路的后继读数稳定性保证公共读数稳定。联合读数则可能受各项后继取值之间的约束影响。三位状态反例中，每一位分别都有相同的可达值，相同位与相反位却形成不相交的两组联合后继。若逐项匹配能由一个共同后继实现，则可保证联合读出相容。[动态相容定理](../GCT/Hierarchy/ObservationDynamics.lean) · [三位模型](../Examples/ObservationDynamics.lean)

对关系动作，把保留原读出且后继读数相容的所有观察作公共粗化，得到最小相容细化。任一相容细化都能确定有限终点响应。有限终点响应恰在自身逐步相容时，才保留最小相容细化的全部信息。七状态反例的两个起点在所有有限动作词下共享终点读数集合，却无法在保持该读出的同时匹配后继。[关系式细化](../GCT/Hierarchy/RelationalRefinement.lean) · [分支反例](../Examples/RelationalRefinement.lean)

有限关系模型还可从原读出逐轮比较上一轮的后继等价类。相邻两轮相同就得到最小相容细化。`n` 个源态和 `c` 个初始读数类时，第 `n-c` 轮一定已经达到它。常值读出的倒计时链可恰好需要 `n-1` 轮，此处死锁提供额外的区分信息。[稳定轮数](../GCT/Hierarchy/RelationalRounds.lean) · [倒计时链](../Examples/RelationalRounds.lean)

若源态和动作标签各有完整列表，转移由布尔函数给出且读数可判等，`checkBranchingEquivalence` 返回两个状态是否属于同一最小相容类。长度为 `m` 的状态表允许重复，检查 `m-1` 轮仍足够。遗漏动作或提前停止可能误合并。遗漏状态既可能藏起应检查的后继而误合并，也可能藏起可匹配的后继而误分开。即使完整检查，属于同一相容类的不同源态仍会合并。[判定器与正确性](../GCT/Hierarchy/RelationalDecision.lean) · [执行对照](../Examples/RelationalDecision.lean) · [遗漏状态对照](../ResearchLogs/2026-11-25-WP-11-BASELINE-54.md)

每个状态在每个动作下只有有限后继时，各有限深度都能匹配就足以推出两状态属于同一最小相容类。自然数倒计时模型满足局部有限性，但对任意给定深度都能找到通过该轮、整体可区分的状态对。若允许无限后继，两个根可以在每一轮都匹配。反例中一个根可额外跳到自循环，另一个根只能跳到任意长的有限链，任何一条链最终都会到达死锁。[全深度匹配](../GCT/Hierarchy/RelationalLimit.lean) · [有限分支正例](../Examples/FiniteBranching.lean) · [无限分支反例](../Examples/InfiniteBranching.lean)

对于带拓扑的源态和读数，将实际读数赋予子空间拓扑。若源态到实际细读数是商映射，静态细化与粗读出连续是存在唯一连续降级的充要条件。即使两种读出都连续，且细读出能辨认所有源态，缺少商映射条件仍可能使相容降级不连续。[连续判据](../GCT/Realization/ContinuousFactorization.lean) · [正反例](../Examples/ContinuousFactorization.lean)

## 从控制到分支

- **可观察控制。** 固定旧状态，若更新保留不同命令的差异，观察再保留相关后继的差异，则一步输出差异等价于有效命令差异。给定控制提升映射，任意等长控制历史从所有初始同读数状态保持同读数，当且仅当每个控制都保持读数纤维，且任意两个控制在同一旧状态上的一步读数相同。固定同一起点时，一步静默仍可能在第二步显现。[一步反馈](../GCT/Causality/Feedback.lean) · [有限时域](../GCT/Causality/Coupling.lean) · [延迟反例](../Examples/Coupling.lean)
- **返回的路径。** 当命令和高层状态可分别指定、强制设置只作用于高层状态且返回法则保持固定时，完整干预表能识别指定的返回函数。常规读数可由低层直通复现。若强制请求也能直接进入返回端，完整干预表仍可能相同。[受控判据](../GCT/Causality/Coupling.lean) · [路径反例](../Examples/CouplingIntervention.lean)
- **公开历史反馈。** 在有限状态与动作的受控概率模型中，控制器从同一公开前缀出发，每次依已记录的动作与读数选择下一动作。反馈下的联合轨迹概率等于预先指定动作的轨迹概率乘以沿途动作选择概率之积。乘子为零时，预先指定动作可产生的轨迹也会从该策略的记录中消失。每个动作使同读数状态的下一读数分布相同，当且仅当所有公开控制器都保持同读数起点的有限联合轨迹同分布。读取隐藏位的控制器可使两个同读数起点的下一步读到真的概率分别为 `0` 和 `1`。[反馈定理](../GCT/Causality/ProbabilisticFeedback.lean) · [正反例](../Examples/ProbabilisticFeedback.lean)
- **规律继承和合流。** 合法初态满足的谓词若被每一步保持，就沿每条有限分支继承。完整状态合流保证所有共同后缀的终点相同。仅有投影合流时，若各动作都保持投影纤维，共同后缀的读数以及经读数可恢复的目标会继续一致。缺少纤维稳定性时，同读数可再分开。[完整分支](../GCT/Branching/History.lean) · [投影分支](../GCT/Branching/Projected.lean) · [反例](../Examples/ProjectedBranches.lean)
- **概率转移下的读数相容。** 给定有限状态的受控马尔可夫转移，若每个动作在每个同读数状态对上给出相同的下一读数分布，则这些状态对在每条指定的有限动作和读数轨迹上有相同概率。反过来，单步轨迹足以推出该条件。对于真假读数均可达的两状态，下一步为真的概率仍可分别为 `1/4` 和 `3/4`。只检查一对起点的一步分布也可能漏掉下一步分歧。[定理](../GCT/Branching/ProbabilisticProjection.lean) · [四态正反例](../Examples/ProbabilisticProjection.lean)
- **概率相容的最粗细化。** 从原读数起，逐轮比较每个动作下进入上一轮各类的总概率。有限状态下第 `n-c` 轮已得到保留原读数的最粗相容分区，`n` 为状态数，`c` 为初始类数。七状态模型的两个根对每条原读数轨迹给出相同概率，第二轮仍因进入某个细化中间类的概率不同而分开。[细化定理](../GCT/Branching/ProbabilityRefinement.lean) · [七状态反例](../Examples/ProbabilityRefinement.lean)
- **精确有理判定。** 在完整编号的有限状态和动作上，若转移表非负、各行和为一且读数可判等，可用有理数加法和判等直接运行细化。每轮布尔结果与精确转换后的实数模型一致，有 `n` 个状态时取 `n−1` 轮即可判定最粗相容分区。[判定器与证明](../GCT/Branching/ProbabilityDecision.lean) · [执行对照](../Examples/ProbabilityDecision.lean)
- **分支预测。** 两个有限分支模型对单次观测的所有有限读数事件给出相同概率，恰当两个模型对每个读数分配的总权重相同。相同分支支持仍可产生不同概率。额外可测标签也可解除粗读数的等价。联合试验还需要联合抽样规律。[观测概率](../GCT/Branching/ObservationLaw.lean) · [三分支见证](../Examples/BranchObservations.lean)
- **成对预测。** 对已规定抽样方式的二值成对读数，两项边际为真的概率和两位相等的概率共同确定全部成对事件的概率。重复记录同一个公平位，或分别记录两个独立公平位，两种方式的边际均为 `1/2`，两位相等的概率分别为 `1` 和 `1/2`。[联合分布判据](../GCT/Branching/PairedObservationLaw.lean) · [公平位对照](../Examples/PairedBranchObservations.lean)

若高层两个状态的返回真值概率为 `a`、`b`，高层真值概率 `p` 产生的低层真值概率为 `q = a + (b−a)p`。固定且已标定的通道在 `a ≠ b` 时可从低层分布恢复高层分布。两个干预的概率差会乘以 `b−a`。若干预也改变通道，两个各自可逆的通道仍可把不同高层分布变成相同低层分布。[定理](../GCT/Causality/BinaryReturn.lean) · [带噪正例](../Examples/BinaryReturn.lean) · [反例](../Examples/BinaryReturnBoundary.lean)

推广到一般有限回传时，同一个固定通道可以识别任意高层分布，恰当它无法消去任何非零零和扰动。三输入、三输出的带噪正例把零和概率差逐项减半，仍能完整恢复。三输入、二输出的反例中，每种高层状态单独产生的低层分布都不同，但中间状态和两个端点的等概率混合给出同一低层分布。[定理](../GCT/Causality/FiniteReturn.lean) · [正例](../Examples/FiniteReturn.lean) · [反例](../Examples/FiniteReturnBoundary.lean)

在完整的有限输入与输出类型上，固定通道能识别先验，当且仅当所有先验对的输入总变差都受输出总变差的统一有限倍数 `C>0` 控制。任一线性左逆的各列绝对值和都有上界 `C` 时，该值就是一个可用的误差放大界。翻转概率 `1/4` 的二值读出把任意先验距离减半，能用精确因子 `2` 恢复距离。通道若消去非零零和扰动，则有一对总变差为一的先验给出相同输出。[稳定恢复定理与正反例](../ResearchLogs/2026-11-25-WP-08-FINITE-RETURN-STABILITY.md)

只恢复指定高层量的期望时，恰需该量在所有被通道消去的概率差方向上给出零期望差。这个条件保证实际低层分布上存在唯一解码。三状态通道的返回真值概率为 `1/4, 1/4, 3/4` 时，可从低层真值概率恢复第三个状态的概率。前两个状态的点分布有相同的低层分布，第一个状态的概率仍可分别为 `1` 和 `0`。[定理](../GCT/Causality/ReturnExpectation.lean) · [正例](../Examples/ReturnExpectation.lean) · [反例](../Examples/ReturnExpectationBoundary.lean)

对有限通道，每个可识别的高层期望都有一个逐个低层读数赋值的实值评分。各高层状态下的评分条件期望须等于该状态的目标值。上述三状态模型中，第三个状态的概率可由低层评分的期望恢复，真假两项评分被唯一确定为假 `−1/2`、真 `3/2`。用同一通道匹配另一目标 `(3/8, 3/8, 5/8)` 时，可用区间内的评分 `1/4` 与 `3/4`。[定理](../GCT/Causality/ReturnScore.lean) · [有界评分正例](../Examples/ReturnScore.lean) · [区间约束反例](../Examples/ReturnScoreBoundary.lean)

给定正概率读数，用该读数的似然逐状态乘以目标值，所得高层量恰在可以用低层评分表示时，才能从完整低层分布推出后验期望。计算时用低层评分期望除以所给读数的概率。两个高层点分布即使给出同一低层分布且所给读数概率为 `1/4`，仍可能对应不同的后验期望。[定理](../GCT/Causality/ReturnPosterior.lean) · [正例](../Examples/ReturnPosterior.lean) · [反例](../Examples/ReturnPosteriorBoundary.lean)

保留同一个三值高层状态，用同一二值通道作两次条件独立读取时，成对分布恰在三个条件真值概率两两不同时识别整个先验。两次都为真的概率是各状态真值概率的平方按先验加权求和。三状态正例的两个先验给出同一个单次分布，两次都为真的概率却分别为 `1/4` 和 `5/16`。复制第一次读数，或每次读取前分别重抽高层状态，两个先验的成对分布仍相同。[定理](../GCT/Causality/RepeatedBinaryReturn.lean) · [正例](../Examples/RepeatedBinaryReturn.lean) · [反例](../Examples/RepeatedBinaryReturnBoundary.lean)

把这类读取推广到 `m` 次，完整读数分布等价于潜在状态条件真值概率的第 `0` 至第 `m` 阶矩。四个偏置为 `1/8`、`3/8`、`5/8`、`7/8` 时，两组先验可以给出完全相同的两次分布，但三次都为真的概率分别为 `47/256` 与 `53/256`。即使每次读取的条件边缘分布符合通道，条件依赖也可使成对分布无法识别二阶矩。[定理](../GCT/Causality/BinaryWordReturn.lean) · [正例](../Examples/BinaryWordReturn.lean) · [反例](../Examples/BinaryWordReturnBoundary.lean)

在上述模型中，若高层状态数 `n` 为正且各状态的条件真值概率两两不同，`n−1` 次读取就足以从完整联合分布唯一恢复整个先验，且任何更少次数都存在完整读取分布相同的不同先验。如果两个状态共享一个真值概率，集中在其中任一状态的先验在每个有限读取长度上都给出同一分布。这里的读取次数指单个联合分布内部的序列长度。[定理](../GCT/Causality/BinaryWordIdentification.lean) · [正例](../Examples/BinaryWordIdentification.lean) · [反例](../Examples/BinaryWordIdentificationBoundary.lean)

固定已知的二值通道下，共享同一条件真值概率的状态组成一类。读数分布只依赖各类的先验总质量。若有 `d≥1` 个不同真值概率，只需 `d−1` 次读取就能唯一识别所有类质量，少于该次数时会有不同类质量给出相同完整分布。三个状态中有两个偏置相同的例子具有两类，一次读取就够，类内的逐状态质量仍可变化。[定理](../GCT/Causality/BinaryBiasIdentification.lean) · [正例](../Examples/BinaryBiasIdentification.lean) · [反例](../Examples/BinaryBiasIdentificationBoundary.lean)

比较两个隐藏状态类型或通道都可不同的模型时，可把两者的先验推到偏置并集上。如果并集含 `r` 个偏置，`m+1≥r` 时，完整读数分布相等就意味着两模型在每个偏置上的总质量相等。相同的加权偏置分布在任何读取长度上都产生同一分布。两个模型各有两个不同的偏置时，仍可在两次读取上完全一致，第三次才区分。[定理](../GCT/Causality/BinaryBiasComparison.lean) · [正例](../Examples/BinaryBiasComparison.lean) · [反例](../Examples/BinaryBiasComparisonBoundary.lean)

若两侧模型各至多有 `d≥1` 个偏置，`2d−1` 次读取是所有模型对的统一最小保证。对每个 `d`，可将 `2d` 个等距偏置按奇偶位置分给两组模型，再用二项式系数归一化各自的先验。两组的偏置集合不相交，长度小于 `2d−1` 的完整读数分布仍完全相同。达到 `2d−1` 次时才能区分这组模型。[定理](../GCT/Causality/UniformBinaryIdentification.lean) · [实例](../Examples/UniformBinaryIdentification.lean)

固定已知的 `d` 个不同偏置时，用 `ε` 统一控制零阶至第 `d−1` 阶的矩误差，可将每个偏置类的质量误差控制在 `ε` 乘以对应拉格朗日多项式绝对系数和以内。偏置为 `0` 和 `1/2` 的例子在该界上取等。仅知道两个偏置不同而允许其距离任意小时，各阶矩误差都可以任意小，而类质量误差仍为一。[定理](../GCT/Causality/BinaryMomentStability.lean) · [正例](../Examples/BinaryMomentStability.lean) · [反例](../Examples/BinaryMomentStabilityBoundary.lean)

完整读数分布的总变差界也能用于类质量误差，因为前 `k` 位全真的概率就是第 `k` 阶偏置矩。当读取长度 `m` 与不同偏置个数 `d` 满足 `m+1≥d`，各类质量误差至多为总变差乘以对应拉格朗日多项式的绝对系数和。一次读取的正例达到该界；四偏置反例仅作两次读取时，总变差为零但偏置 `1/8` 的类质量相差 `1/4`。[定理](../GCT/Causality/BinaryWordStability.lean) · [正例](../Examples/BinaryWordStability.lean) · [反例](../Examples/BinaryWordStabilityBoundary.lean)

若任意不同偏置至少相隔 `γ>0`，并且读取长度 `m` 与偏置数 `d` 满足 `m+1≥d`，则每个偏置类的质量误差至多为完整读数分布的总变差乘以 `(2/γ)^(d−1)`。两偏置上可以达到 `1/γ` 的放大倍数。通用上界也可有余量，例如偏置 `0,1/2` 的一次读取实例中，界为 `2`，质量差为 `1`。[定理](../GCT/Causality/BinaryBiasGapStability.lean) · [正例](../Examples/BinaryBiasGapStability.lean) · [下界](../Examples/BinaryBiasGapStabilityBoundary.lean)

当 `d≥2` 且只读取 `d−1` 次时，任何低于 `d−1` 的非负整数间隔指数都无法统一控制类质量误差。等距偏置配交错二项式先验，可令端点质量差保持正数而总变差至多按 `γ^(d−1)` 收缩。三偏置例的两次读取总变差恰为 `2γ²`，端点质量差为 `1/2`。[定理](../GCT/Causality/BinaryBiasGapSharpness.lean) · [三偏置实例](../Examples/BinaryBiasGapSharpness.lean)

当两个通道的隐藏状态已对齐且共用先验时，若逐状态的真值概率误差不超过 `ε≤1`，`m` 次条件独立读取的完整联合分布的总变差至多为 `1−(1−ε)^m`，进一步至多为 `mε`。偏置由 `0` 改为 `ε` 的单状态模型可达到前一上界。保持通道相同却改变先验时，即使校准误差为零，读数分布仍可有总变差一。[定理](../GCT/Causality/BinaryWordCalibration.lean) · [取等实例](../Examples/BinaryWordCalibration.lean) · [先验变化反例](../Examples/BinaryWordCalibrationBoundary.lean)

若拟合通道与参考通道校准不同，可先将拟合先验代回参考通道。在读取长度足够时，参考类质量误差由拟合总变差与按拟合先验加权的校准修正之和控制，再乘目标类的系数绝对值之和。具体一次读取中，两项分别为 `1/16` 和 `3/16`，目标系数为一，恰好给出类质量差 `1/4`。单独将拟合误差或校准误差置零，类质量差仍可为正。[定理](../GCT/Causality/BinaryWordMisfitStability.lean) · [取等实例](../Examples/BinaryWordMisfitStability.lean) · [反例](../Examples/BinaryWordMisfitStabilityBoundary.lean)

若每条完整读数序列独立重抽隐藏状态，并在同条序列内保留该状态，`N>0` 条样本的前 `k` 位全真频率是第 `k` 阶偏置矩 `Mₖ` 的无偏估计，方差为 `Mₖ(1−Mₖ)/N≤1/(4N)`。四条样本的两状态带噪例给出 `M₂=5/16` 和方差 `55/1024`。若所有序列共享一个随机隐藏状态，即使每条序列的边缘分布相同，频率方差也可对任意正样本数保持 `1/4`。[定理](../GCT/Causality/BinaryPrefixMomentSampling.lean) · [正例](../Examples/BinaryPrefixMomentSampling.lean) · [反例](../Examples/BinaryPrefixMomentSamplingBoundary.lean)

对同一批 `N>0` 条独立序列，用各自的全真前缀频率估计第 `1` 至第 `K` 阶矩。它们同时满足绝对误差不超过 `τ>0` 的概率至少为 `1−K/(4Nτ²)`，其中 `K` 不超过单条序列长度。不同阶数的频率可以相关。两阶矩、64 条样本且容许误差 `1/4` 的对照给出至少 `7/8` 的保证。共用一个隐藏状态的反例中，单阶误差可始终超过 `1/4`，尽管每条序列的边缘分布正确。[定理](../GCT/Causality/BinaryPrefixMomentConfidence.lean) · [正例](../Examples/BinaryPrefixMomentConfidence.lean) · [反例](../Examples/BinaryPrefixMomentConfidenceBoundary.lean)

当固定通道有 `d` 个已知偏置且序列至少有 `d−1` 位时，可将前缀频率代入拉格朗日选择多项式来估计各类的总质量。令 `C_j` 为第 `j` 类选择多项式的非恒定系数绝对值之和，则所有类同时满足误差 `≤τC_j` 的概率至少为 `1−(d−1)/(4Nτ²)`。估计之和恒为一。偏置 `1/4,3/4` 的模型中，全真样本有正概率，估计为 `−1/2,3/2`。[定理](../GCT/Causality/BinaryBiasMassEstimation.lean) · [数值保证与边界](../Examples/BinaryBiasMassEstimation.lean)

把总和为一的估计中的负值截为零，再除以保留的正权重总和 `S`，得到合法分布。修正后的总绝对误差至多为原误差的 `1/S`，且这个系数可取等。在同一个有限样本事件上，修正分布到真实类先验的总变差至多为 `τ∑C_j/(2S)`。截零归一化可改变均值，一次读数的实例中高偏置类原估计均值为真实质量 `1/4`，修正均值为 `3/8`。[误差定理](../GCT/Entropy/ClipNormalize.lean) · [总变差保证](../GCT/Causality/BinaryBiasMassRepair.lean) · [边界](../Examples/ClipNormalize.lean) · [偏差反例](../Examples/BinaryBiasMassRepair.lean)

### 同一个模型中的对照

八个布尔状态采用 `(x,m,t)`，分别表示可见位、记忆位和标签。输入 `u` 更新为 `(m,u,t)`。低层读取 `x`，联合读取 `(x,w(x)+w(m))`，其中 `w(false)=0`、`w(true)=1`。联合读数恰有四个可达值 `(false,0)`、`(false,1)`、`(true,1)`、`(true,2)`，均可从指定原点在两步达到。联合读数承载原有更新，第一坐标单独读出时缺少下一步所需的信息。[共享有限模型](../Examples/Integrated.lean)

从 `(false,false,false)` 出发，比较首次输入 `false` 和 `true`，随后各输入两次 `false`。

| 步数 | 首次输入 false | 首次输入 true | 低层结果 |
| --- | --- | --- | --- |
| 1 | `(false,false,false)` | `(false,true,false)` | 同读数 |
| 2 | `(false,false,false)` | `(true,false,false)` | 读数分歧 |
| 3 | `(false,false,false)` | `(false,false,false)` | 完整状态合流 |

两个起点若只在 `t` 上不同，则每个共同后缀后联合读数都相同，且 `t` 各自守恒。这个模型在同一合法源域上检验了生成相容性、延迟控制、规律继承和观察恢复。识别指定返回函数的充分条件由上面的独立干预判据给出。[集成研究记录](../ResearchLogs/2026-11-25-WP-10-INTEGRATION.md) · [路径判据](../GCT/Causality/Coupling.lean)

## 相关模块与适用范围

| 模块 | 已核验条目及边界 |
| --- | --- |
| 作用域 | 偏动作的整串定义域要求上一段实际后继可输入下一段。关系作用以存在可行路径给出复合。可行终点唯一时仍可能有失败路径。 [偏作用](../GCT/Generator/Partial.lean) · [关系动作](../GCT/Generator/Relational.lean) · [实例](../Examples/RelationalActions.lean) |
| 内部时间 | 目标在钟读数纤维上恒定才能唯一解码。周期读数会丢失圈数。分支钟须在共有状态上一致才能拼合。步数不同的两条路径可在合流处冲突。 [钟读数](../GCT/Time/Clock.lean) · [分支钟](../GCT/Time/BranchClock.lean) · [反例](../Examples/BranchClocks.lean) |
| 条件不确定性 | 确定性细读出使原像包含于对应的粗原像。对非空固定样本上的二值目标，按二值观测分组后最优 0–1 判错风险不会上升。两组对目标值出现严格的相反多数时才严格降低风险。有限分组的条件 Shannon 熵在细化后非增，等号要求各正权重组的目标分布一致。 [纤维计数](../GCT/Entropy/Fibers.lean) · [预测风险](../GCT/Entropy/Prediction.lean) · [二值熵](../GCT/Entropy/Shannon.lean) · [多类熵](../GCT/Entropy/Categorical.lean) |
| 不变量、通量与成本 | 每步守恒等价于全部有限动作词守恒。边界通量及成本都在实际前状态计算。单步势降低的成本界沿有限路径成立。等总量的目标仍可能受方向或预算限制。 [守恒](../GCT/Energy/Invariant.lean) · [账本](../GCT/Energy/Ledger.lean) · [预算反例](../Examples/TransferBudget.lean) |
| 实现与区域稳定 | 最大分量代价下联合增益界等价于各分量的共同界，相同中间代价允许复合界相乘。自然数平方函数可精确实现，绝对差代价下无全域有限增益界。区域闭合、等级零必在区域内、且区域外每步的自然数等级严格下降时，初始等级给出进入区域的步数上界。进入后仍可变化。 [增益定理](../GCT/Realization/Stability.lean) · [平方反例](../Examples/Stability.lean) · [进入上界](../GCT/Causality/Stability.lean) · [区域见证](../Examples/RegionStability.lean) |
| 采样与历史 | 已知、无噪声采样表上任意布尔信号的完整恢复等价于覆盖全部时刻。未知对齐时，覆盖仍可能不足以确定信号。历史目标经现态和档案恢复的条件是目标在联合读数的原像上恒定。档案固定、后续状态由现态确定时，可恢复的目标范围只能缩小或保持。仅由现态生成补录无法弥补合流造成的损失。 [采样](../GCT/Time/Sampling.lean) · [对齐反例](../Examples/SignalSampling.lean) · [历史恢复](../GCT/Branching/Retrospective.lean) · [历史反例](../Examples/HistoryRecovery.lean) |

有限因果转移不存在非空回返路径时，给每个状态赋值为它的严格前驱数，钟就在每条边上严格递增，且钟值小于状态总数。菱形分支的两个中间状态可共用一个钟值。三状态图若同时含两步路径和通向同一终点的捷径，则每边恰加一会给终点两个不同读数。无限模型中，反向自然数链无环，仍无严格递增的自然数钟。[全局钟定理](../GCT/Time/CausalClock.lean) · [分支正例](../Examples/CausalClock.lean) · [边界见证](../Examples/CausalClockBoundary.lean)

根状态可达全图时，根值为零且逐边恰加一的全局钟存在且唯一，恰当从根到同一个终点的所有路径长度一致。此判据也适用于无限状态。未覆盖的状态可能含有自环，使全局钟无法存在。无边相连的孤立状态也可能让钟值无法由根状态确定。[固定步长定理](../GCT/Time/UnitCausalClock.lean) · [正例](../Examples/UnitCausalClock.lean) · [边界见证](../Examples/UnitCausalClockBoundary.lean)

对任意状态及动作类型，严格自然数钟存在，恰当到达每个状态的有限路径长度分别有界。到达一个状态的最长路径长度给出逐点最小钟。四状态菱形顶点的最小值为 `2`，严格前驱数为 `3`。无限无环图的同一个终点可以汇入任意长的有限路径，使它无法取得有限钟值。[定理](../GCT/Time/LongestPathClock.lean) · [正例](../Examples/LongestPathClock.lean) · [反例](../Examples/LongestPathClockBoundary.lean)

对于固定钟和观测，重参数化恰在每种旧联合读数仍有代表时保留所有可达组合及其逐点规律。逐项覆盖仍可能遗漏组合。对于指定的先后关系，旧先后对上的所有二点规律恰在新先后对映到旧先后对时可以传递。布尔翻转覆盖全部读数并反转次序，自然数后继严格保序并遗漏初始读数。[精确判据](../GCT/Time/Reparametrization.lean) · [覆盖实例](../Examples/Reparametrization.lean) · [方向边界](../Examples/ReparametrizationOrder.lean)

### 有界随机演化中的守恒与投影

状态有限且转移行非负、归一时，从任意状态出发的每条固定有限动作序列保持实值状态量的期望，当且仅当每个动作在每个状态保持一步期望。每条正概率转移保持原量可保证期望守恒。公平转移可从量值 `1` 走到 `0` 或 `2`，两个分支的量都变化，期望仍为 `1`。后继支持相同而权重改变时，期望也可改变。[期望守恒定理](../GCT/Energy/ExpectedInvariant.lean) · [三状态正反例](../Examples/ExpectedInvariant.lean)

一步均值守恒时，二阶矩的增加量等于一步变化平方的期望。均值与二阶矩在任意起点的所有固定有限动作序列上同时守恒，当且仅当每条正概率转移保持原量。在两位交换模型中，不同后继可有同一个真值总数。三状态模型可分别实现只保留均值或只保留二阶矩，且读数均为非负值。[二阶矩判据](../GCT/Energy/SecondMomentInvariant.lean) · [随机交换](../Examples/SecondMomentInvariant.lean) · [单项守恒反例](../Examples/ExpectedInvariant.lean)

状态和动作有限时，可以预先给定每一阶段的规则，由规则根据当时的完整状态选择动作分布。所有这类有限规则序列从任意起点都保持终点期望，当且仅当每个动作在每个状态上保持一步期望。固定等权混合可能让两个动作的偏移相抵。三状态模型中，反复使用等权混合时期望守恒，若在中间态只选上升动作，一步期望从 `1` 变成 `2`。[随机策略定理](../GCT/Energy/AdaptiveExpectedInvariant.lean) · [三状态正反例](../Examples/AdaptiveExpectedInvariant.lean)

在有限状态、有限动作模型中，给定有限步数上限，策略和停止决定在下一步抽样前只读取当前状态和已发生历史。所有这类规则保持停止读数期望，当且仅当每个动作在每个状态保持一步期望。公平分支可在不同步数停止，期望仍为一。若看到下一步为零就回选初值一、看到二则选二，得到的期望为 `3/2`。[有界停止定理](../GCT/Time/BoundedStopping.lean) · [停止与回选对照](../Examples/BoundedStopping.lean)

有界停止时，实际发生的每次转移按动作、前态和后继计入一笔有符号通量。若要求所有历史策略和停止规则都满足停止存量期望等于起始存量加累计通量期望，这等价于每个动作在每个状态满足一步期望平衡。偏置模型的起始存量为 `1`，累计期望通量为 `1/2`，停止存量期望为 `3/2`。公平模型在零通量下仍满足期望平衡，两条正概率分支的存量各自变化 `−1` 和 `+1`。[期望通量定理](../GCT/Energy/BoundedFlux.lean) · [三状态对照](../Examples/BoundedFlux.lean)

账目残差为实际存量变化减申报通量。若每个动作在每个状态满足一步期望平衡，则从起始累计值 `b` 出发，有界停止时累计残差的平方期望等于 `b²` 加沿途残差平方和的期望。从零累计开始，要求所有有界规则与任意起点的累计残差平方期望为零，等价于每条正概率转移平衡。这个零值判据无需另加均值前提。对于单条两步路径，异号残差可在终点抵消，逐条账目仍失衡。[平方恒等式](../GCT/Energy/BoundedResidual.lean) · [有限模型](../Examples/BoundedResidual.lean)

在有限状态、有限动作模型中，从零通量开始，所有同读数状态对在任意共同的有界公开策略和停止规则下有相同的停止读数与累计通量联合分布，当且仅当每个动作在所有同读数状态对上都保持下一读数与当步通量的联合分布。策略和停止规则读取当前读数及公开的动作、后继读数和通量记录。四状态模型在仅使用原读数的控制下轨迹同分布，且单步通量边际相同，但依赖隐藏态的通量能把一步联合结果 `(true, 1)` 的概率从 `1/2` 变为零。[联合投影定理](../GCT/Branching/StoppedFluxProjection.lean) · [四状态对照](../Examples/StoppedFluxProjection.lean)

从原读数类出发，按每个动作进入各后继类且携带各通量标签的概率逐轮细化，至多 `n−c` 轮得到最粗相容划分。用最终的商类作读数，可应用有界停止的联合分布判据。三状态倒数模型的原读数恒定，通量先区分零态，第二轮才区分状态一和状态二，达到 `3−1=2` 轮上界。[联合通量细化](../GCT/Branching/FluxProbabilityRefinement.lean) · [三状态见证](../Examples/FluxProbabilityRefinement.lean)

完整编号、转移行非负且归一、读数和通量标签可判等时，联合通量判定器逐轮比较精确有理概率和。标签由比较的两行转移给出。从任意可查询的状态对出发，默认 `n−1` 轮足以判定最粗相容划分。四状态例的原读数和通量边际分别一致，联合结果的概率仅差 `10⁻²⁰`，判定器在第一轮即可分开。[精确判定器](../GCT/Branching/FluxProbabilityDecision.lean) · [运行见证](../Examples/FluxProbabilityDecision.lean)

恰在划分满足联合通量相容时，商上存在唯一精确转移规律。每步共同抽样后继类和该步通量。从原状态和对应商类出发，使用相同的公开策略、有限步数上限及停止规则，可复现读数与累计通量的终点联合分布。公开读数可以是商类本身，也可以由商类解码。四状态模型中，同一后继类携带通量零与一的概率各为 `1/4`，必须保留这两种联合结果。[精确商转移定理](../GCT/Branching/QuotientFlux.lean) · [四状态见证](../Examples/QuotientFlux.lean)

给定细划分到粗划分的映射，保留通量，把精确细商的每行后继结果按粗类汇总，与从源模型直接汇总该行一致。只有当同粗类的各条汇总行完全相同时，才可以得到只依赖粗类的第二级商核。此时两级商核与直接商核相等，共用粗层公开规则时，有界停止的公开读数与累计通量联合分布也一致。读数与通量边际分别相同仍可能遗漏这种联合一致性。[商转移复合定理](../GCT/Branching/QuotientFluxComposition.lean) · [复合与失败见证](../Examples/QuotientFluxComposition.lean)

状态和通量标签可以同时映射。状态映射满射时，精确粗核存在且唯一，恰当同一粗状态的各原状态给出相同的映射后联合转移。若标签映射在正概率更新下封闭的「状态、累计值」域上保持加法，从域内起点与对应初始累计值出发、共用投影后的公开历史，也可复现映射后的停止读数与累计通量。平方映射在每步通量都为一、从零开始时给出相同的一步结果。两步原累计的平方为 `4`，逐步平方后累计为 `2`。[同步映射定理](../GCT/Branching/JointFluxProjection.lean) · [正反例](../Examples/JointFluxProjection.lean)

给定动作、粗前态、粗后态和通量标签，实际账目残差能在已实现记录上唯一恢复，恰当同记录转移的存量变化之差恰好等于通量之差。只要两项的差可确定，两项本身仍可分别隐藏。三状态反例的粗账逐条平衡，细账也在期望下平衡，但同一粗记录对应 `−2` 和 `+2` 的细层残差，公平一步的平方期望为 `4`。[残差恢复定理](../GCT/Energy/LedgerRecovery.lean) · [模型对照](../Examples/LedgerRecovery.lean)

若联合粗核精确，且每条正概率边的细层残差能由粗边记录解出，可直接在粗核上重放公开有界停止的累计残差。控制器继续读取通量标签，另行累加解码出的实值残差。三状态对照中，首个读到的通量标签 `2` 触发停止，平方残差为 `1`。继续走满两步时，平方残差为 `4`。若一个确定的粗边隐藏等权的 `−2` 与 `+2`，单一确定残差无法同时匹配均值与二阶矩。[粗核账目重放定理](../GCT/Energy/StoppedLedgerReplay.lean) · [停止与失配对照](../Examples/StoppedLedgerReplay.lean)

即使同一粗边含多个细层残差，只要同粗类的每个起点都给出同样的「后继类、公开标签、残差」联合转移，就有唯一精确商核。每次联合抽样，再把标签加入公开历史、残差加入累计值，可复现公开有界停止的终点分布。三状态账目可用等权残差 `−2` 和 `+2` 重放。四状态对照的公开转移与残差边际各自相同，某个联合结果的概率却分别为 `1/4` 与 `0`。[定理](../GCT/Energy/HiddenLedgerReplay.lean) · [正例](../Examples/HiddenRewardReplay.lean) · [反例](../Examples/HiddenRewardIncompatibility.lean)

只重放累计残差的均值、二阶矩和更一般的二次终点函数时，逐个「后继粗类、公开标签」转移格匹配质量、加权残差及加权残差平方就足够。这三项一致等价于所有按格选系数的单步二次测试期望一致。正例的两个残差分布具有相同低阶矩，一步四阶矩分别为 `1` 和 `4`。反例保留各格质量和二阶矩，也保留整个残差边际，但改变了继续分支的一阶矩。同一公开停止规则给出平方期望 `1/2` 和 `5/2`。[单步判据](../GCT/Branching/RewardMoments.lean) · [矩重放定理](../GCT/Energy/StoppedLedgerMoments.lean) · [正例](../Examples/StoppedRewardMomentReplay.lean) · [反例](../Examples/StoppedRewardMomentBoundary.lean)

## 应用对照

这些案例把模型预测与增补前提写成可校验的对照。现实应用需要独立规定测量、竞争解释和失败条件，并以实际观测或实验检验。

| 案例 | 对照 |
| --- | --- |
| 内部状态稳定 | 完整粗响应可一致，记忆探针区分状态固定与交替。 [WP-A1](../ResearchLogs/2026-11-25-WP-A1.md) |
| 隐藏主体状态 | 被动关联可由共同因素或直接通道生成。共同因素固定时，成对强制输入产生不同预测。 [WP-A2](../ResearchLogs/2026-11-25-WP-A2.md) |
| 遮蔽条件下的读出 | 两路和稳定标定合用可恢复目标位。偏置未知时两种目标可给出同样读数。 [WP-A3](../ResearchLogs/2026-11-25-WP-A3.md) |
| 离散信号 | 已知对齐的覆盖可恢复。两种未知对齐各自满覆盖时，仍有脉冲读数冲突。 [WP-A4](../ResearchLogs/2026-11-25-WP-A4.md) |
| 历史重构 | 两段历史可合流，事前档案仍可区分它们，终态补录无法区分。 [WP-A5](../ResearchLogs/2026-11-25-WP-A5.md) |
| 预算约束下的状态控制 | 二容器目标在守恒、方向和足够预算下可达。提高预算无法打开反向动作。 [WP-A6](../ResearchLogs/2026-11-25-WP-A6.md) |
| 双向层级耦合 | 独立强制能区分指定高层返回与低层直通，强制请求旁路会破坏归因。 [WP-A7](../ResearchLogs/2026-11-25-WP-A7.md) |
| 势场与动量交换 | 三格周期 Poisson 目标源要求零和。闭合交换中，势值限幅会缩小同总动量下的一步可达范围。 [WP-A8](../ResearchLogs/2026-11-25-WP-A8.md) |
| 分支宇宙 | 同粗观测概率的有限分支模型在额外标签上可有不同预测。两种抽样规则的单项预测相同，成对预测仍可区分。 [单次观测](../ResearchLogs/2026-11-25-WP-A9.md) · [成对观测](../ResearchLogs/2026-11-25-WP-A9-PAIRED.md) |

两套已知有限观测律对于某个事件的概率分别为 `p<q` 时，比较 `N>0` 条独立观测的经验频率与 `(p+q)/2`，两类错误率分别至多为 `4p(1−p)/(N(q−p)²)` 与 `4q(1−q)/(N(q−p)²)`。不同观测律一定存在这样的事件。观测律一致时，任意随机判别的错误率之和为一。成对读数对照中，整批复制同一个读数可保留每条边缘的完整分布，仍让误判固定在 `1/2`。[有限样本判别与边界](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md)

给两个候选模型同等权重，并用它们生成的完整观测分布比较所有共享随机规则，最低平均误判率恰为 `(1−TV)/2`。规则须在严格似然比较时选择质量较大的候选，平局允许任意随机化。独立成对读数对照的精确最优误判率为 `2^{−(N+1)}`。三值单次观测的对照中，把两种读数并到同一事件会使指定中点规则的风险为 `1/4`，逐记录比较的风险为 `1/8`。[最优误判率与边界](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-BAYES-RISK.md)

粗读出保持此最优风险，当且仅当同一个粗读数内没有分别严格偏向两种候选模型的记录。对每组读数，把相反方向的概率差分别求和，取较小者。把各组所得相加就是总变差损失，也等于最优平均误判率增加量的两倍。对于独立公平位和重复同一位的成对模型，仅记「全批是否每对都相同」仍保留最优风险。仅保留各对第一位则使两个模型的完整读数分布相同。[等号与损失](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-COARSENING.md)

两个模型共享有限随机读出时，对每个输出分别累加两个方向的输入概率差，每项乘上从对应输入到该输出的概率。两侧总量的较小者就是该输出造成的总变差损失。最优风险保持当且仅当每个输出至多接收到一个方向的严格概率差。保留成对相等的标志并附加一个公平随机位，风险仍为 `1/4`。共用二值翻转通道则会把两个相反点分布的风险升到翻转概率。两模型各用不同通道时，输出甚至可以区分完全相同的输入律。[共享通道判据与边界](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CHANNEL.md)

固定一个共享通道时，输出总变差至多为输入总变差乘以系数 `η`。最紧的 `η` 是任意两个输入对应的输出律之间的最大总变差，取值于 `[0,1]`。每对通道行有共同的正概率输出，当且仅当 `η<1`。等权最优误判率因此至少为 `(1−η·TV(P,Q))/2`。相邻行有重叠并连通所有输入时，仍可能有一对端点完全分离，使 `η=1`。[统一收缩界](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CONTRACTION.md)

若同一个通道还能识别全部有限输入律，输出距离同时有正比例下界 `TV(P,Q)/C`。上界衡量最多能保留多少判别差异，下界保证仍有多少差异可用于恢复。[稳定恢复](../ResearchLogs/2026-11-25-WP-08-FINITE-RETURN-STABILITY.md)

## 隔离复现与证据

固定 Lean `4.19.0`，发行版提交 `6caaee842e94`。Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，其余依赖见锁文件。从含本报告和两个基准日志、且已配置工具链与依赖缓存的云工作区仓库根运行。命令复制依赖缓存，在临时目录重新生成全部项目模块，并复现四种判定器、附加守卫及独立 Lean 验收。默认使用 T107 基准，设置 `GCT_REPLAY_BASELINE=101` 可重放此前 T101 基准。[T107 日志](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md) · [T101 日志](../ResearchLogs/2026-11-25-WP-11-BASELINE-101.md)

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  unset LEAN_PATH LEAN_SRC_PATH
  repo=$(git rev-parse --show-toplevel)
  baseline=${GCT_REPLAY_BASELINE:-107}
  case "$baseline" in
    107)
      revision=1bef00bad68be80dbb1a2ca0a1ed17dfbd79a28a
      modules=265
      ;;
    101)
      revision=9a97d78f01aadd6941231265b0d130a4d47e2fab
      modules=242
      ;;
    *) printf 'Unknown replay baseline %s\n' "$baseline" >&2; exit 2 ;;
  esac
  scratch=$(mktemp -d /tmp/gct-wp11.XXXXXXXX)
  trap 'rm -rf "$scratch"' EXIT
  checkout="$scratch/source"
  mkdir "$checkout"
  git archive "$revision" | tar -xf - -C "$checkout"
  test ! -e "$checkout/.lake"
  mkdir "$checkout/.lake"
  cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
  python3 - "$checkout/lake-manifest.json" "$checkout/.lake/packages" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

manifest = json.loads(Path(sys.argv[1]).read_text())
package_root = Path(sys.argv[2])
for package in manifest['packages']:
    git = ['git', '-C', str(package_root / package['name'])]
    revision = subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
    if revision != package['rev']:
        raise SystemExit(f"Revision mismatch for {package['name']}")
    if subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no'], text=True):
        raise SystemExit(f"Tracked package sources modified for {package['name']}")
print(f"Verified {len(manifest['packages'])} dependency revisions and tracked source trees")
PY
  test ! -e "$checkout/.lake/build"
  cd "$checkout"
  python3 - "$baseline" "$modules" <<'PYREGISTER'
from pathlib import Path
import sys

last_theorem, module_count = map(int, sys.argv[1:])
rows = [int(row.split('|')[1].strip().removeprefix('GCT-T'))
        for row in Path('THEOREM_REGISTER.md').read_text().splitlines()
        if row.startswith('| GCT-T') and '| 已验收（本地' in row]
assert rows == list(range(11, last_theorem + 1)), rows
print(f"Verified {len(rows)} registered principal results from T011 to T{last_theorem:03d}")
source_files = sorted(path for directory in ['GCT', 'Examples'] for path in Path(directory).rglob('*.lean'))
source_files.extend([Path('GCT.lean'), Path('Examples.lean')])
assert len(source_files) == module_count, len(source_files)
Path('../project-sources.txt').write_text(''.join(f'{path}\n' for path in source_files))
PYREGISTER
  xargs -r sha256sum < "$scratch/project-sources.txt" > "$scratch/project-before.sha256"
  lean --version
  python3 scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
  lake --no-cache build
  if ! lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" 2>&1; then
    tail -n 30 "$scratch/audit.log"
    exit 1
  fi
  rg 'Checked foundations' "$scratch/audit.log"
  for file in lean-toolchain lake-manifest.json lakefile.lean LEAN_POLICY.md \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml; do
    git -C "$repo" show "$revision:$file" | cmp - "$file"
  done
  sha256sum --check --quiet "$scratch/project-before.sha256"
  find .lake/build/lib/lean -type f -name '*.olean' | sort > "$scratch/project-oleans.txt"
  python3 - <<'PYMODULES'
from pathlib import Path

sources = sorted(path.removesuffix('.lean') for path in Path('../project-sources.txt').read_text().splitlines())
artifacts = sorted(path.removeprefix('.lake/build/lib/lean/').removesuffix('.olean')
                   for path in Path('../project-oleans.txt').read_text().splitlines())
assert sources == artifacts
print(f"Regenerated {len(artifacts)} project modules")
PYMODULES
  lake env lean --stdin -DwarningAsError=true <<'LEAN'
import Examples.FiniteDistinguisher
import Examples.RelationalDecision
import Examples.RelationalRefinement
import Examples.ProbabilityDecision
import Examples.FluxProbabilityDecision

open GCT.Hierarchy GCT.Branching
open GCT.Examples.FiniteDistinguisher (swapResponse)
open GCT.Examples.RelationalDecision (actions states edge observe)
open GCT.Examples.ProbabilityDecision (sevenWeights sevenObserve fairWeights fairObserve)
open GCT.Examples.FluxProbabilityDecision (countdownWeights countdownObserve countdownFlux nearbyFlux)

def deterministicResults : List (Option (List Bool)) :=
  [[false, true], [false]].map fun alphabet =>
    findDifference alphabet 2 (swapResponse (false, false)) (swapResponse (false, true))

def relationalResults : List Bool :=
  [checkBranchingEquivalence actions states edge observe (false, false) (true, false),
   checkBranchingEquivalence actions states edge observe (true, false) (true, true),
   checkBranchingEquivalence [] states edge observe (false, false) (true, false)]

def sevenEdge (action : Unit) (start finish : Fin 7) : Bool :=
  @decide (GCT.Examples.RelationalRefinement.step action start finish)
    (by unfold GCT.Examples.RelationalRefinement.step; infer_instance)

def sevenRounds : List Bool :=
  [0, 1, 2, 3].map fun depth =>
    checkRelationalRound [()] (List.finRange 7) sevenEdge
      GCT.Examples.RelationalRefinement.observe depth 0 1

def probabilityRounds : List Bool :=
  [0, 1, 2].map fun depth => checkProbabilityRound sevenWeights sevenObserve depth 0 1

def probabilityResults : List Bool :=
  [checkProbabilityEquivalence sevenWeights sevenObserve 0 1,
   checkProbabilityEquivalence fairWeights fairObserve 0 1,
   checkProbabilityEquivalence fairWeights fairObserve 0 2]

def closeProbabilityWeights (_ : Fin 1) (start finish : Fin 3) : ℚ :=
  let hit : ℚ := if start.val = 1 then 1 / 2 + 1 / (10 ^ 20) else 1 / 2
  if start.val = 2 then if finish.val = 2 then 1 else 0
  else if finish.val = 2 then hit else if finish.val = 0 then 1 - hit else 0

def nearbyObserve (state : Fin 3) : Bool := state.val == 2

def nearbyResults : List Bool :=
  [checkProbabilityRound closeProbabilityWeights nearbyObserve 0 0 1,
   checkProbabilityRound closeProbabilityWeights nearbyObserve 1 0 1,
   checkProbabilityEquivalence closeProbabilityWeights nearbyObserve 0 1]

def fluxCountdown : List Bool :=
  [0, 1, 2].map fun depth =>
    checkFluxProbabilityRound countdownWeights countdownObserve countdownFlux depth 1 2

def fluxResults : List Bool :=
  let weights := GCT.Examples.FluxProbabilityDecision.nearbyWeights
  let readout := GCT.Examples.FluxProbabilityDecision.nearbyObserve
  [checkProbabilityEquivalence weights readout 0 1,
   checkFluxProbabilityEquivalence weights readout nearbyFlux 0 1,
   checkFluxProbabilityEquivalence weights readout nearbyFlux 2 3]

#eval deterministicResults
#eval relationalResults
#eval sevenRounds
#eval probabilityRounds
#eval probabilityResults
#eval nearbyResults
#eval fluxCountdown
#eval fluxResults
#guard deterministicResults == [some [false, true], none]
#guard relationalResults == [false, true, true]
#guard sevenRounds == [true, true, false, false]
#guard probabilityRounds == [true, true, false]
#guard probabilityResults == [false, true, false]
#guard nearbyResults == [true, false, false]
#guard fluxCountdown == [true, true, false]
#guard fluxResults == [true, false, true]
LEAN
  python3 - "$repo/ResearchLogs/2026-11-25-WP-11-BASELINE-101.md" "$scratch" <<'PYFIXTURE'
from hashlib import sha256
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_bytes()
fixtures = re.findall(rb'^```lean\n(.*?)^```\n', log, re.M | re.S)
expected = (
    ('WP11Acceptance.lean', '55ff7627d532c33f4754e7b474f3c7228d45d9530bf775e5100b8e1ac9054024'),
    ('WP11CheckerEdges.lean', '70f52bf457f10c0fa7c5c7340d06e2b556af0beacaf232966cf94cc5d82bd5f6'),
)
for fixture, (name, digest) in zip(fixtures, expected, strict=True):
    assert sha256(fixture).hexdigest() == digest, name
    Path(sys.argv[2], name).write_bytes(fixture)
PYFIXTURE
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/WP11Acceptance.lean"
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/WP11CheckerEdges.lean"
  if [[ "$baseline" == 107 ]]; then
    python3 - "$repo/ResearchLogs/2026-11-25-WP-11-BASELINE-107.md" "$scratch" <<'PYACCEPTANCE'
from hashlib import sha256
from pathlib import Path
import re
import runpy
import sys

log = Path(sys.argv[1]).read_bytes()
scratch = Path(sys.argv[2])
expected = {
    'WP11AcceptanceA': 'e89124e39efe60256c70b86d9d2b344c5b4b75615095115ef36fca13531b67fe',
    'WP11AcceptanceB': '17b9916e1f315f42cfdcd871faf9ff3d21193b65ce525b0ac1b7c78903d0f723',
    'WP11AcceptanceC': '8dbb6514d833c8f73986b01c016ccfe39d6895c659135771dac44aa5ab863f50',
}
fixtures = re.findall(rb'^```lean\n(.*?)^```\n', log, re.M | re.S)
for fixture, (module, digest) in zip(fixtures, expected.items(), strict=True):
    assert sha256(fixture).hexdigest() == digest, module
    (scratch / f'{module}.lean').write_bytes(fixture)
audit = runpy.run_path('scripts/check_lean_policy.py')['AUDIT']
scope = '(`GCT).isPrefixOf mod || (`Examples).isPrefixOf mod'
assert audit.count(scope) == 1
fixture_scope = ' || '.join(f'mod == `{module}' for module in expected)
imports = ''.join(f'import {module}\n' for module in expected)
(scratch / 'WP11Audit107.lean').write_text(imports + audit.replace(scope, fixture_scope))
PYACCEPTANCE
    for module in WP11AcceptanceA WP11AcceptanceB WP11AcceptanceC; do
      lake env lean --root="$scratch" -DwarningAsError=true -o "$scratch/$module.olean" "$scratch/$module.lean"
    done
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
      lean --root="$1" -DwarningAsError=true "$1/WP11Audit107.lean"' _ "$scratch"
  fi
)
```

T107 隔离复建核对九个依赖的锁定提交与已跟踪源码，检查 266 个 Lean 文件，从空项目构建目录生成 265 个模块。4,155 项库内声明通过依赖审计，允许的逻辑依赖为 `propext`、`Classical.choice` 与 `Quot.sound`。四种判定器的八组对照共 24 个运行结果。此前的六条附加守卫和九项独立 Lean 验收重跑通过。T102 至 T107 的 14 项新验收也通过，其独立模块的 73 项声明符合相同依赖限制。工具链和依赖编译产物取自云环境，GitHub Actions 查询受限，远端 CI 尚未核实。[T107 验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md) · [T101 验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-101.md) · [更早基准](../ResearchLogs/2026-11-25-WP-11-BASELINE-93.md)

用户上传的 LEG-03 与内嵌 LEG-02、LEG-01 已在本基准再次按原始摘要和工具链隔离编译。22 个证明模块的 598 项安全内核声明通过审计，314 条历史索引的依赖逐项吻合，代表性的正例和边界均通过。[原始材料清单](LEGACY_IMPORT.md) · [隔离复验及源码映射](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md)

## 仍缺的证据

- **数学扩展。** 判定器目前适用于完整枚举的有限输入。有限后继定理给出任意深度匹配的条件。一般概率空间、任意目标的可计算恢复及连续稳定性仍需分别研究。
- **经验对应。** 本轮的预测与反例限于指定数学模型。物质、意识、思想、传统神通、引力与推进及实际平行宇宙的物理或心理对应仍缺独立证据。[应用范围](APPLICATION_CATALOG.md)
