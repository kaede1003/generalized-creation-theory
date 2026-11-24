# GCT.Causality

[Feedback.lean](Feedback.lean) 定义旧状态读数、驱动、更新与观察的显式闭环，并验证一步可观察控制的分离条件。[WP-08 断点](../../ResearchLogs/2026-11-25-WP-08.md) 记录闭环、观察掩盖和瞬时无解的实例。[Coupling.lean](Coupling.lean) 验证显式控制提升下跨层读数保持的充要条件。即时与延迟反例见 [跨层耦合断点](../../ResearchLogs/2026-11-25-WP-08-COUPLING.md)。[Stability.lean](Stability.lean) 验证自然数下降等级给出的稳定区域进入上界。见 [稳定区域断点](../../ResearchLogs/2026-11-25-WP-08-STABILITY.md)。一般可达性与连续稳定性仍待研究。
