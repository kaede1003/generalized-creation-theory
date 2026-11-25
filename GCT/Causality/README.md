# GCT.Causality

[Feedback.lean](Feedback.lean) 定义旧状态读数、驱动、更新与观察的显式闭环，并验证一步可观察控制的分离条件。[WP-08 断点](../../ResearchLogs/2026-11-25-WP-08.md) 记录闭环、观察掩盖和瞬时无解的实例。[Coupling.lean](Coupling.lean) 验证显式控制提升下跨层读数保持的充要条件。即时与延迟反例见 [跨层耦合断点](../../ResearchLogs/2026-11-25-WP-08-COUPLING.md)。[Stability.lean](Stability.lean) 验证自然数下降等级给出的稳定区域进入上界。见 [稳定区域断点](../../ResearchLogs/2026-11-25-WP-08-STABILITY.md)。一般可达性与连续稳定性仍待研究。

[BinaryReturn.lean](BinaryReturn.lean) 刻画固定二值概率回传对高层状态分布的识别能力，并给出逆公式和概率差缩放式。[二值回传断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-RETURN.md)

[FiniteReturn.lean](FiniteReturn.lean) 用通道是否消去非零零和扰动，刻画一般有限回传能否识别高层状态分布。[有限回传断点](../../ResearchLogs/2026-11-25-WP-08-FINITE-RETURN.md)

[ReturnExpectation.lean](ReturnExpectation.lean) 刻画低层分布能唯一识别的高层期望，并给出实际低层分布上的解码判据。[期望识别断点](../../ResearchLogs/2026-11-25-WP-08-RETURN-EXPECTATION.md)

[ReturnScore.lean](ReturnScore.lean) 证明有限通道上的可识别高层期望恰好能写成某个实值低层评分的期望。[评分表示断点](../../ResearchLogs/2026-11-25-WP-08-RETURN-SCORE.md)

[ReturnConditioning.lean](ReturnConditioning.lean) 定义正概率读数对应的后验分布。[ReturnPosterior.lean](ReturnPosterior.lean) 给出后验期望由完整低层分布识别的评分判据。[后验期望断点](../../ResearchLogs/2026-11-25-WP-08-RETURN-POSTERIOR.md)

[BinaryPairReturn.lean](BinaryPairReturn.lean) 构造给定同一高层状态时条件独立的成对读取。[RepeatedBinaryReturn.lean](RepeatedBinaryReturn.lean) 刻画三状态先验何时可由成对分布识别。[成对回传断点](../../ResearchLogs/2026-11-25-WP-08-REPEATED-BINARY-RETURN.md)

[BinaryWordLaw.lean](BinaryWordLaw.lean) 构造任意有限次条件独立二值读取的联合分布。[BinaryWordReturn.lean](BinaryWordReturn.lean) 证明完整分布与读取次数以内的条件真值概率矩等价。[多次回传断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-RETURN.md)

[BinaryWordIdentification.lean](BinaryWordIdentification.lean) 给出从固定通道的联合读数分布识别整个先验的充要条件及最少读取次数。[识别次数断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-IDENTIFICATION.md)

[BinaryBiasClasses.lean](BinaryBiasClasses.lean) 将状态分布沿实际出现的偏置聚合。[BinaryBiasIdentification.lean](BinaryBiasIdentification.lean) 给出识别偏置类总质量的精确阈值。[类质量识别断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-IDENTIFICATION.md)

[CommonBinaryBias.lean](CommonBinaryBias.lean) 将两个不同二值通道嵌入共同偏置域。[BinaryBiasComparison.lean](BinaryBiasComparison.lean) 给出跨通道加权偏置分布的识别条件。[跨通道比较断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-COMPARISON.md)

[CrossBinaryMoments.lean](CrossBinaryMoments.lean) 给出跨通道读数分布与偏置矩相等的等价条件。[UniformBinaryIdentification.lean](UniformBinaryIdentification.lean) 证明每侧至多有 `d` 个偏置时的统一最少读取次数。[统一阈值断点](../../ResearchLogs/2026-11-25-WP-08-UNIFORM-BINARY-IDENTIFICATION.md)

[BinaryMomentReconstruction.lean](BinaryMomentReconstruction.lean) 给出类质量差的矩表示。[BinaryMomentStability.lean](BinaryMomentStability.lean) 量化矩误差对各偏置类质量的影响。[矩反演稳定性断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-MOMENT-STABILITY.md)

[BinaryWordTotalVariation.lean](BinaryWordTotalVariation.lean) 用完整读数分布的总变差界定偏置矩误差。[BinaryWordStability.lean](BinaryWordStability.lean) 将这一界传给各类质量。[读数分布稳定性断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-STABILITY.md)

[BiasSeparation.lean](BiasSeparation.lean) 用偏置间隔控制拉格朗日多项式的绝对系数和。[BinaryBiasGapStability.lean](BinaryBiasGapStability.lean) 给出显式类质量误差界。[间隔稳定性断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-STABILITY.md)

[BinaryWordMomentTotalVariation.lean](BinaryWordMomentTotalVariation.lean) 给出低阶矩相同时的精确总变差。[BinaryBiasGapSharpness.lean](BinaryBiasGapSharpness.lean) 证明最少读取长度下的间隔指数下界。[间隔指数断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-SHARPNESS.md)

[BinaryWordCalibrationRow.lean](BinaryWordCalibrationRow.lean) 从单条二值通道行的校准误差控制条件读数分布。[BinaryWordCalibration.lean](BinaryWordCalibration.lean) 将该界推广到共同先验下的完整读数分布。[校准误差断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-CALIBRATION.md)

[BinaryWordMisfitStability.lean](BinaryWordMisfitStability.lean) 合并完整分布拟合误差与校准误差，控制参考偏置类的恢复。[恢复误差断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-MISFIT-STABILITY.md)

[BinaryPrefixMomentSampling.lean](BinaryPrefixMomentSampling.lean) 给出独立完整读数序列的前缀频率的无偏性与精确方差。[样本矩误差断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-SAMPLING.md)

[BinaryPrefixMomentConfidence.lean](BinaryPrefixMomentConfidence.lean) 将单阶方差界转成同一批样本上多个前缀矩的同时误差保证。[同时误差断点](../../ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-CONFIDENCE.md)
