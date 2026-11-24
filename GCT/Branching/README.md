# GCT.Branching

[History.lean](History.lean) 证明有限合法分支的谓词继承与共同后缀的合流判据。不同历史合流和单选/双选策略的实例见 [WP-09](../../ResearchLogs/2026-11-25-WP-09.md)。[Projected.lean](Projected.lean) 验证投影合流在共同延续下持续的条件，详见 [投影分支断点](../../ResearchLogs/2026-11-25-WP-09-PROJECTION.md)。局部钟与物理实际化仍需另设模型。

[StoppedFluxProjection.lean](StoppedFluxProjection.lean) 验证有界公开停止下联合保留读数和累计通量的精确一步判据。[停止通量投影断点](../../ResearchLogs/2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md)

[FluxProbabilityRefinement.lean](FluxProbabilityRefinement.lean) 证明保留原读数的最粗联合通量相容细化与有限轮数界。[联合通量细化断点](../../ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-REFINEMENT.md)

[FluxProbabilityDecision.lean](FluxProbabilityDecision.lean) 实现精确有理数的联合通量判定，并验证与实数细化逐轮一致。[联合通量判定断点](../../ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-DECISION.md)

[QuotientFlux.lean](QuotientFlux.lean) 构造精确的联合通量商转移，验证公开策略与有界停止的终点重放。[精确商转移断点](../../ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX.md)

[QuotientFluxComposition.lean](QuotientFluxComposition.lean) 刻画联合通量商的第二级相容性，证明两级做商与直接做商一致。[商转移复合断点](../../ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX-COMPOSITION.md)

[JointFluxProjection.lean](JointFluxProjection.lean) 证明同时映射状态与通量标签的粗核判据及累计重放条件。[状态与通量同步映射断点](../../ResearchLogs/2026-11-25-WP-09-JOINT-FLUX-PROJECTION.md)

[StoppedReward.lean](StoppedReward.lean) 将公开边标签用于策略与停止规则，同时单独累加实值奖励，并验证精确联合粗核的终点期望重放。[残差重放实例](../../ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-REPLAY.md)

[HiddenReward.lean](HiddenReward.lean) 在粗模型上联合抽取后继状态、公开标签和实值奖励。只把公开标签写入历史，把抽到的奖励加至累计值。[随机残差实例](../../ResearchLogs/2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md)

[RewardMoments.lean](RewardMoments.lean) 刻画公开转移格的矩匹配与单步二次测试等价。[StoppedRewardMoments.lean](StoppedRewardMoments.lean) 用该判据证明有界停止的二次期望重放。
