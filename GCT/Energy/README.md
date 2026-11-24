# GCT.Energy

[Invariant.lean](Invariant.lean) 证明单步守恒与有限序列守恒等价。交换模型及可逆反例见 [WP-07](../../ResearchLogs/2026-11-25-WP-07.md)。[Ledger.lean](Ledger.lean) 验证确定性边界通量的总账平衡，见 [账本断点](../../ResearchLogs/2026-11-25-WP-07-LEDGER.md)。[BoundedFlux.lean](BoundedFlux.lean) 验证有限受控概率转移中一步期望平衡与有界停止下的期望通量平衡等价，见 [停止账本断点](../../ResearchLogs/2026-11-25-WP-07-BOUNDED-FLUX.md)。

[BoundedResidual.lean](BoundedResidual.lean) 给出一步期望平衡时的停止残差平方恒等式，以及所有有界规则的平方期望为零时的逐分支判据。[残差平方断点](../../ResearchLogs/2026-11-25-WP-07-BOUNDED-RESIDUAL.md)

[LedgerRecovery.lean](LedgerRecovery.lean) 给出粗边记录的残差恢复判据，以及在原有界停止过程中使用解码残差的条件。[残差恢复断点](../../ResearchLogs/2026-11-25-WP-07-LEDGER-RECOVERY.md)

[StoppedLedgerReplay.lean](StoppedLedgerReplay.lean) 验证在精确粗核上用解码残差重放公开有界停止。[粗核残差重放断点](../../ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-REPLAY.md)

[HiddenLedgerReplay.lean](HiddenLedgerReplay.lean) 刻画带随机残差的精确商核何时存在，并验证公开有界停止的累计残差重放。[随机残差断点](../../ResearchLogs/2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md)

[StoppedLedgerMoments.lean](StoppedLedgerMoments.lean) 在公开转移格的若干矩相容时，用代表元转移重放停止时的均值和二阶矩。[矩重放断点](../../ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-MOMENTS.md)
