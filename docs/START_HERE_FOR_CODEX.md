# Codex 启动入口

先查阅数学首版及有限到无限续研的总交付记录。T119–T121 分别处理可数状态的原线轨迹、无限时间的可测路径律和无限尺度快照的共同源态。[数学首版总报告](RESEARCH_DELIVERY.md) · [首版冻结复验](../ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md) · [续研总报告](../ResearchLogs/2026-11-25-FINITE-TO-INFINITE-REPLAY.md) · [续研工作包](../WORK_PACKAGES.md#有限到无限)

当前一轮以条件预测增益为数学首包，全球传统知识与经验对照并行取证，后续核对多尺度共同初态与生成。[当前设计](superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md) · [当前工作包](../WORK_PACKAGES.md#条件观测与多尺度共同生成)

## 当前状态
- 基础模块、反例与复现步骤见 [形式化基础报告](FOUNDATION_REPORT.md)。
- WP-01 的最小源态模型已通过本地验证和独立审查。见 [研究断点](../ResearchLogs/2026-11-24-WP-01.md)。
- WP-02 已验证合法域上有限全作用的复合。见 [研究断点](../ResearchLogs/2026-11-25-WP-02.md)。
- WP-03 已验证响应等价及恢复判据。见 [研究断点](../ResearchLogs/2026-11-25-WP-03.md)。
- WP-04 已验证钟读数的恢复判据、周期歧义和双状态循环反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-04.md)。
- WP-05 已验证有限纤维计数及等号条件。见 [研究断点](../ResearchLogs/2026-11-25-WP-05.md)。
- WP-06 已验证层级降级相容复合及实际读数上的路径一致性。见 [研究断点](../ResearchLogs/2026-11-25-WP-06.md)。
- WP-07 已验证单步与有限序列的读出守恒等价。见 [研究断点](../ResearchLogs/2026-11-25-WP-07.md)。
- WP-08 已验证显式反馈的一步可观察控制。见 [研究断点](../ResearchLogs/2026-11-25-WP-08.md)。
- WP-09 已验证有限分支的规律继承和共同后缀的合流判据。见 [研究断点](../ResearchLogs/2026-11-25-WP-09.md)。
- WP-10 已验证多类关系的精确函数化及联合不可达反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-10.md)。
- WP-06 的后续工作已验证联合读出上的生成规律与有限动作相容性。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-DYNAMICS.md)。
- WP-08 的后续工作已验证跨层控制有限时域的不可区分判据及延迟回投影反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-08-COUPLING.md)。
- WP-09 的后续工作已验证投影合流与可恢复目标的一致性。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-PROJECTION.md)。
- WP-10 的共享有限模型已联合验证多类读出、跨层控制与分支合流。见 [研究断点](../ResearchLogs/2026-11-25-WP-10-INTEGRATION.md)。
- WP-04 的分支钟拼合已验证，并给出路径长度冲突例子。见 [研究断点](../ResearchLogs/2026-11-25-WP-04-BRANCH-CLOCK.md)。
- WP-05 的概率子问题已验证二值观测的最优判错风险。见 [研究断点](../ResearchLogs/2026-11-25-WP-05-PREDICTION.md)。
- WP-07 的账本子问题已验证单步和有限演化的边界通量平衡。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-LEDGER.md)。
- WP-10 的稳定性子问题已验证联合与复合增益。见 [研究断点](../ResearchLogs/2026-11-25-WP-10-STABILITY.md)。
- WP-05 已验证二值目标经两组细分的条件 Shannon 熵与等号条件。见 [研究断点](../ResearchLogs/2026-11-25-WP-05-SHANNON.md)。
- WP-05 已验证二值目标经任意有限组细分时的等号条件。见 [研究断点](../ResearchLogs/2026-11-25-WP-05-SHANNON-FINITE.md)。
- WP-05 已验证有限多类目标的条件 Shannon 熵与概率向量等号判据。见 [研究断点](../ResearchLogs/2026-11-25-WP-05-SHANNON-CATEGORICAL.md)。
- WP-02 已验证偏作用的实际复合域和全作用嵌入。见 [研究断点](../ResearchLogs/2026-11-25-WP-02-PARTIAL.md)。
- WP-02 已验证关系式可达复合与偏作用嵌入。见 [研究断点](../ResearchLogs/2026-11-25-WP-02-RELATIONAL.md)。
- WP-06 已验证关系投影的精确提升与虚假路径反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RELATIONAL.md)。
- WP-08 已验证稳定区域的自然数下降等级判据。见 [研究断点](../ResearchLogs/2026-11-25-WP-08-STABILITY.md)。
- WP-A1 已验证指标稳定与完整状态稳定的有限对照。见 [研究断点](../ResearchLogs/2026-11-25-WP-A1.md)。
- WP-A2 已验证共同因素与直接通道的有限干预对照。见 [研究断点](../ResearchLogs/2026-11-25-WP-A2.md)。
- WP-A3 已验证遮蔽模型在标定稳定时的联合恢复，以及偏置未知或翻转时的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A3.md)。
- WP-A4 已验证布尔信号的采样覆盖判据，以及完整覆盖下仍因对齐未知而不能恢复的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A4.md)。
- WP-A5 已验证历史目标经现态与记录恢复的判据，以及合流、补录时序与档案可用性的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A5.md)。
- WP-A6 已验证有限动作的势差成本界，以及二容器在守恒、方向和预算约束下的精确可达判据。见 [研究断点](../ResearchLogs/2026-11-25-WP-A6.md)。
- WP-A7 已验证独立高层干预下的返回规律识别，以及直通、交互抵消和强制请求串扰的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A7.md)。
- WP-A8 已验证三格周期 Poisson 可解性、势的常数歧义和内部动量交换的可达边界。见 [研究断点](../ResearchLogs/2026-11-25-WP-A8.md)。
- WP-A9 已验证有限分支的观测概率等价、读出细化和相同支持的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A9.md)。
- WP-11 已更新综合报告并完成 63 个项目模块的隔离复建。见 [研究断点](../ResearchLogs/2026-11-25-WP-11.md)。
- WP-06 的一般信息序已验证实际读数间的唯一降级，以及任意索引族的最小共同细化。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-ORDER.md)。
- WP-10 已验证实际读数的连续因子化、商映射条件及移除条件的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-10-CONTINUOUS.md)。
- WP-06 已验证最大共同粗化、等读数链及联合恢复与公共信息的区别。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-COMMON.md)。
- WP-06 已验证联合与公共读出的动态相容条件和多后继动作的联合匹配反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-STABLE-READOUTS.md)。
- WP-06 已验证完整响应是最小动态细化，以及有限倒计时的精确观测时域。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RESPONSE-REFINEMENT.md)。
- WP-06 已验证有限模型的充分测试长度，以及最短区分词的可达到上界。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-FINITE-HORIZON.md)。
- WP-06 已运行有限区分器，验证其在覆盖完整、长度充足时的正确性。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-FINITE-DISTINGUISHER.md)。
- WP-06 已验证关系动作的最小相容细化及终点响应无法区分分支结构的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RELATIONAL-REFINEMENT.md)。
- WP-06 已验证有限关系模型的分支细化轮数及死锁链的锐界。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RELATIONAL-ROUNDS.md)。
- WP-06 已验证有限关系判定器，以及漏状态、漏动作或轮数不足时的误判。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RELATIONAL-DECISION.md)。
- WP-11 的 44 项阶段性核验已完成。见 [旧基准复现](../ResearchLogs/2026-11-25-WP-11-BASELINE-54.md)。
- WP-06 已验证有限后继下全深度匹配的完备性，及无限分支下的失败反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-06-RELATIONAL-LIMIT.md)。
- WP-A9 已验证二值成对读数的联合分布判据和同边际、不同联合分布的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-A9-PAIRED.md)。
- WP-09 已验证有限概率投影的一步相容判据与有限观测轨迹同分布。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-PROBABILISTIC-PROJECTION.md)。
- WP-09 已验证保留原读数的最粗概率相容细化、有限轮数上界及轨迹同分布的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-PROBABILITY-REFINEMENT.md)。
- WP-09 已验证精确有理概率判定器的逐轮正确性，并运行公平及七状态模型。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-PROBABILITY-DECISION.md)。
- WP-08 已验证公开历史反馈的轨迹同分布判据，以及隐藏控制可区分同读数起点的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-08-PROBABILISTIC-FEEDBACK.md)。
- WP-11 已隔离复现覆盖 73 项主命题的提交，重跑四种判定器，并独立复核有限回传与因果钟。[73 项综合验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-83.md)
- WP-07 已验证有限概率转移的一步及固定动作序列期望守恒，并给出正概率分支各自变动的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-EXPECTED-INVARIANT.md)。
- WP-07 已验证均值和二阶矩共同决定逐分支守恒的判据，并检查只保留其中一项的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-SECOND-MOMENT-INVARIANT.md)。
- WP-07 已验证状态依赖的有限阶段随机策略何时保持期望，以及固定混合掩盖单动作偏移的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-ADAPTIVE-EXPECTED-INVARIANT.md)。
- WP-04 已验证有界历史停止的期望守恒，以及使用未来读数回选时点的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-04-BOUNDED-STOPPING.md)。
- WP-07 已验证一步期望通量平衡的有界停止判据，并核对期望平衡时仍可发生逐分支失衡。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-BOUNDED-FLUX.md)。
- WP-07 已验证有界停止下的残差平方恒等式，以及所有有界规则下平方期望为零与逐分支平衡的等价。见 [研究断点](../ResearchLogs/2026-11-25-WP-07-BOUNDED-RESIDUAL.md)。
- WP-09 已验证有界公开停止下的读数与累计通量联合投影判据，并复核两项一步边际均相同的反例。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md)。
- WP-09 已验证保留原读数的最粗联合通量相容细化与轮数界，并构造达到上界的三状态模型。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-REFINEMENT.md)。
- WP-09 已验证联合通量细化的精确有理数判定器，并运行第二轮才分开与联合概率微差的模型。见 [研究断点](../ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-DECISION.md)。
- WP-09 已构造唯一的精确联合通量商转移，并证明公开有界停止的重放判据。[研究断点](../ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX.md)
- WP-09 已验证两级精确商转移和有界停止重放的一致性，以及保留两个边际仍不能第二次做商的反例。[研究断点](../ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX-COMPOSITION.md)
- WP-09 已验证状态与通量同步映射的粗核判据和累计重放，并给出精确一步投影下的平方累计反例。[研究断点](../ResearchLogs/2026-11-25-WP-09-JOINT-FLUX-PROJECTION.md)
- WP-07 已验证粗边记录的残差恢复判据，以及粗账平衡仍可隐藏细层失衡的对照。[研究断点](../ResearchLogs/2026-11-25-WP-07-LEDGER-RECOVERY.md)
- WP-07 已验证精确粗核用解码残差重放有界停止，并在公开历史中保留原通量标签。[研究断点](../ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-REPLAY.md)
- WP-07 已验证带随机残差的精确商核及其相容条件，并核对两个边际不足以重建联合规律的反例。[研究断点](../ResearchLogs/2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md)
- WP-07 已验证公开转移格的矩匹配可重放有界停止的二次期望，以及缺少该格一阶矩时的两步停止反例。[研究断点](../ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-MOMENTS.md)
- WP-08 已验证固定二值概率回传的分布识别与逆公式，含通道行相同及随干预变化的反例。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-RETURN.md)
- WP-08 已验证一般有限回传通道的分布识别判据，含通道行两两不同仍无法识别混合分布的反例。[研究断点](../ResearchLogs/2026-11-25-WP-08-FINITE-RETURN.md)
- WP-08 已验证高层期望的唯一解码判据，并用同一个有损通道对照可识别与不可识别的高层量。[研究断点](../ResearchLogs/2026-11-25-WP-08-RETURN-EXPECTATION.md)
- WP-08 已验证可识别高层期望的实值低层评分表示，以及评分限于 `[0,1]` 时的失效条件。[研究断点](../ResearchLogs/2026-11-25-WP-08-RETURN-SCORE.md)
- WP-04 已验证有限因果关系存在严格递增全局钟的充要条件和严格前驱数构造。[研究断点](../ResearchLogs/2026-11-25-WP-04-CAUSAL-CLOCK.md)
- WP-04 已验证同根到同一终点的路径同长恰可给出唯一的逐边加一钟，并核对失去根覆盖后的边界。[研究断点](../ResearchLogs/2026-11-25-WP-04-UNIT-CAUSAL-CLOCK.md)
- WP-04 已验证按终点的路径长度有界是严格自然数钟的充要条件，最长路径长度给出逐点最小钟。[研究断点](../ResearchLogs/2026-11-25-WP-04-LONGEST-PATH-CLOCK.md)
- WP-08 已验证给定正概率读数后的后验期望识别判据，并核对零概率边界及同返回分布的反例。[研究断点](../ResearchLogs/2026-11-25-WP-08-RETURN-POSTERIOR.md)
- WP-08 已验证同一三值高层状态的成对二值回传何时能区分单次相同的分布，并核对复制和重抽时的失效。[研究断点](../ResearchLogs/2026-11-25-WP-08-REPEATED-BINARY-RETURN.md)
- WP-08 已验证任意有限次同状态条件独立二值读取的分布与对应阶数的偏置矩等价，以及两次和三次可分辨性不同的正例。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-RETURN.md)
- WP-08 已验证，非空有限状态域的偏置两两不同时，识别整个先验的最少读取次数是状态数减一。偏置重合的点先验在任意有限次数下均不可分辨。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-IDENTIFICATION.md)
- WP-08 已验证固定通道的读数分布经偏置类质量分解，非空域识别这些质量的最少次数是不同偏置个数减一。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-IDENTIFICATION.md)
- WP-08 已验证两个不同通道在共同有限偏置域上的识别条件，并核对不同加权偏置分布在两次读取时可能完全相同。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-COMPARISON.md)
- WP-08 已验证每侧模型至多有 `d≥1` 个偏置时的统一最少读取次数 `2d−1`，以及适用于所有正整数 `d` 的下界构造。[研究断点](../ResearchLogs/2026-11-25-WP-08-UNIFORM-BINARY-IDENTIFICATION.md)
- WP-08 已验证由矩到偏置类质量的误差传递，并核对偏置任意接近时无统一稳定性界。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-MOMENT-STABILITY.md)
- WP-08 已验证完整读数分布总变差对矩误差与类质量误差的控制，并核对长度不足时总变差为零的反例。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-STABILITY.md)
- WP-08 已验证由已知偏置间隔得到的显式误差界，以及两偏置下误差系数随间隔缩小而增大的下界。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-STABILITY.md)
- WP-11 已隔离复现 83 项主命题，独立复核 T084 至 T093，并重跑四种判定器。[83 项综合验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-93.md)
- WP-08 已验证最少读取长度下的间隔指数下界，并独立核对三偏置模型的精确二次缩放。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-SHARPNESS.md)
- WP-08 已验证对齐状态的偏置校准误差怎样传到完整读数分布，并核对共同先验条件和精确取等例。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-CALIBRATION.md)
- WP-08 已验证不同校准下的参考类质量误差界，并核对拟合误差和校准误差各自不可省略的例子。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-WORD-MISFIT-STABILITY.md)
- WP-08 已验证独立完整序列的前缀频率的无偏性、精确方差和跨样本共用隐藏状态的反例。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-SAMPLING.md)
- WP-08 已验证有限样本上各阶前缀矩的同时误差界，并核对共享状态时成功概率为零的边界。[研究断点](../ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-CONFIDENCE.md)
- WP-00 已从用户附件恢复三个原包并隔离复验 22 个证明模块。314 项历史索引的基础依赖与新审计逐一一致，六条历史线索已映射到当前定理登记册。后续按命题迁移源码。[历史基线复验](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md)
- WP-08 已验证从同一批样本的前缀频率估计全部已知偏置类的质量，含估计总和和出现负估计的边界。[类质量估计](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-MASS-ESTIMATION.md)
- WP-08 已验证截零归一化对总绝对误差的可取等改进、有限样本总变差保证和引入抽样偏差的实例。[分布修正](../ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-MASS-REPAIR.md)
- WP-04 已从 LEG-03 的满射条件推进到固定联合读出的精确覆盖判据，并独立验证了覆盖与保序可以各自失效。[重参数化](../ResearchLogs/2026-11-25-WP-04-REPARAMETRIZATION.md)
- WP-11 已隔离复验 91 项主命题，重跑四种判定器，独立复核 T094 至 T101，并重放三个历史包。[91 项综合验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-101.md)
- WP-A9 已验证已知有限观测律的独立重复判别，以及观测同分布和整批复制时的误判边界。[有限样本判别](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md)
- WP-A9 已验证等权候选的最优平均误判率及所有最优规则的严格似然条件，含任意成对样本量及中点非最优对照。[最优误判率](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-BAYES-RISK.md)
- WP-A9 已验证确定性粗读出保持等权最优风险的条件及精确损失，含平局、空组、相反比较和任意成对样本量的对照。[观测粗化](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-COARSENING.md)
- WP-A9 已验证共享有限随机通道保持等权最优风险的条件及精确损失，含保留判别的噪声模型、共同翻转造成的损失和更换通道的反例。[共享随机读出](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CHANNEL.md)
- WP-A9 已验证有限共享通道的最紧总变差收缩系数、严格收缩的行重叠判据和三状态反例。[统一收缩界](../ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CONTRACTION.md)
- WP-08 与 WP-A9 已验证固定有限通道的统一正下界、左逆误差界以及正且互异的通道行仍丢失先验判别的反例。[稳定恢复](../ResearchLogs/2026-11-25-WP-08-FINITE-RETURN-STABILITY.md)
- WP-11 已隔离复验至 T107，独立重验 T102 至 T107，复验三个历史包并完成形式化交付说明。[97 项综合验收](../ResearchLogs/2026-11-25-WP-11-BASELINE-107.md) · [交付说明](RESEARCH_DELIVERY.md)
- WP-S1 已验证从快照启动新分支时保持原线的条件，含同原线输入逐步一致和延迟干扰反例。[快照与分叉计划](SNAPSHOT_BRANCHING.md) · [T109 复现](../ResearchLogs/2026-11-25-WP-S1-SNAPSHOT-FORK.md)
- WP-S2 已验证带日期快照的相容性、后续响应的有限长度判据，以及 1750 年档案、3100 年候选和创建顺序的对照。[T110 替代快照验收](../ResearchLogs/2026-11-25-WP-S2-DATED-SNAPSHOT.md)
- WP-S3 已验证随机分叉的原线轨迹同分布判据、可区分的成对读数和第二步才显现的回传。快照与分叉三阶段已汇总并隔离复验。[三阶段交付](SNAPSHOT_BRANCHING.md) · [T111 复现](../ResearchLogs/2026-11-25-WP-S3-PROBABILISTIC-FORK.md)
- WP-S4 已验证从同一快照干预高层状态的低层轨迹判据，以及自然运行等价、独立设值可区分和请求旁路的正反例。公开资料与测量缺口随复验记录归档。[T112 验收](../ResearchLogs/2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)
- 不得从对话摘要重建或声称复现旧证明。
- 当前基础设施 smoke test 不计为研究成果。
- 长期研究以工作包为单位逐项推进。

## 交接顺序
1. 检查最新 main SHA、工作区、工具链和 CI。
2. 阅读研究章程与架构总则。
3. 阅读历史材料清单并核对来源哈希。
4. 对照 [核心问题与假说](MATHEMATICAL_CORE.md) 及 [工作包](../WORK_PACKAGES.md#当前接续顺序) 核对续研的数学增量或测量条件。
5. 只在有 Lean 编译与审计结果后更新定理状态。
