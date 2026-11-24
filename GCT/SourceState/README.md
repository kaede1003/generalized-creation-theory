# GCT.SourceState

[Basic.lean](Basic.lean) 定义源态接口。约束从原始类型中筛出合法状态，给定动作把合法状态映到合法状态，读出函数取合法状态为输入。

[WP-01 日志](../../ResearchLogs/2026-11-24-WP-01.md) 记录首个有限模型、可观察转移的见证和反例。[Response.lean](Response.lean) 定义有限动作词的响应和响应商，并证明目标量的恢复判据。见 [WP-03 日志](../../ResearchLogs/2026-11-25-WP-03.md)。
