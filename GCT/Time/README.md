# GCT.Time

[Clock.lean](Clock.lean) 给出钟读数的恢复判据。周期相位、圈数和严格递增钟的有限循环反例见 [WP-04 断点](../../ResearchLogs/2026-11-25-WP-04.md)。[BranchClock.lean](BranchClock.lean) 验证局部钟在共有状态上何时能拼合；见 [分支钟断点](../../ResearchLogs/2026-11-25-WP-04-BRANCH-CLOCK.md)。

[CausalClock.lean](CausalClock.lean) 刻画有限转移关系存在严格递增全局自然数钟的条件，并给出严格前驱数构造。[全局钟断点](../../ResearchLogs/2026-11-25-WP-04-CAUSAL-CLOCK.md)

[UnitCausalClock.lean](UnitCausalClock.lean) 在单根可达模型中用同终点路径的长度一致性刻画唯一的逐边加一钟。[固定步长断点](../../ResearchLogs/2026-11-25-WP-04-UNIT-CAUSAL-CLOCK.md)

[LongestPathClock.lean](LongestPathClock.lean) 以每个终点的路径长度有界刻画严格自然数钟的存在，最长路径长度给出逐点最小钟。[最小严格钟断点](../../ResearchLogs/2026-11-25-WP-04-LONGEST-PATH-CLOCK.md)
