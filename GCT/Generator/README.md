# GCT.Generator

[Basic.lean](Basic.lean) 定义合法状态上的有限动作序列。空序列作用为恒等，拼接序列等于按顺序复合两段作用。

[WP-02 日志](../../ResearchLogs/2026-11-25-WP-02.md) 记录复合、单标签不闭包与不可逆重置的证明。[Partial.lean](Partial.lean) 验证偏作用的实际中间状态条件及全作用嵌入。见 [偏作用断点](../../ResearchLogs/2026-11-25-WP-02-PARTIAL.md)。[Relational.lean](Relational.lean) 验证关系式多后继的可达复合与偏作用嵌入，见 [关系式断点](../../ResearchLogs/2026-11-25-WP-02-RELATIONAL.md)。
