# WP-00 历史研究包恢复与用途核对

## 原包核验

本会话收到 `Universe_Universal_Input_Time_Verification.zip`。外层为 LEG-03，依次内嵌 LEG-02 与 LEG-01。三份 ZIP 的字节数和 SHA-256 均与建库记录逐字节匹配。全部成员通过 CRC 核验，外层到内层分别有 28、26、66 个文件。检查在内存中读取条目和文本完成，归档自带的脚本、Lake 配置和 Lean 源码尚未运行。[原始材料清单](../docs/LEGACY_IMPORT.md) · [先前的取证断点](2026-11-24-WP-00.md)

| 档案 | 在上传材料中的位置 | 工具链 |
| --- | --- | --- |
| LEG-03 | 上传的外层 ZIP | Lean `v4.19.0`，三个新增模块只导入 `Init` |
| LEG-02 | LEG-03 的 `basis/Universe_Research_Revision.zip` | Lean `v4.19.0`，配置指定 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| LEG-01 | LEG-02 的 `basis/Universe_Strict_Lean_Verification.zip` | Lean `v4.19.0`，锁文件记录上述 Mathlib 提交和完整依赖 |

三份包的历史定理索引分别列有 29、30、255 项声明。这些是各阶段的历史记录。目前核验的是文件身份和源码陈述，定理重放与去重仍待完成。[当前定理登记册](../THEOREM_REGISTER.md)

## 与当前框架的对照

| 历史内容 | 现有对应与可复用价值 |
| --- | --- |
| LEG-03 `Time/UniversalInput.lean` 和 `Time/RelationalClock.lean` | 可达联合读出、纤维上的目标恢复、更新下降和周期相位歧义已有较广的仓库内结果。旧例可用于回归对照。读出族在动作下可重新编号，是保持联合纤维的一个简明充分条件。 [联合读出](../GCT/Hierarchy/ObservationOrder.lean) · [更新下降](../GCT/Hierarchy/Dynamics.lean) · [钟读数](../GCT/Time/Clock.lean) |
| LEG-03 `Time/Reparametrization.lean` | 共同满射重标号保持可达的钟读数和观察量之间的相关集合；保序需要方向条件。该模块还区分了整数取负的反向例与满射重复参数位置的例子。当前采样恢复、分支钟拼合与最小严格钟处理各自不同的问题。这批历史命题值得作为内部时间专项复验。 [当前采样](../GCT/Time/Sampling.lean) · [分支钟](../GCT/Time/BranchClock.lean) · [内部时间范围](../docs/EMERGENT_TIME.md) |
| LEG-02 `Extensions/Feedback.lean` | 闭环轨迹可以完全相同，固定一个闭环未实际发出的指令时，两个接口仍可给出不同响应。现有钳制干预例已给出相近的读数区别，旧包的价值在于补充所有初态、完整轨迹的表述。 [闭环模型](../GCT/Causality/Feedback.lean) · [钳制干预例](../Examples/CouplingIntervention.lean) |
| LEG-02 `Extensions/EntropyOrder.lean` 与 LEG-01 基础模块 | 有限纤维大小描述在指定读数下的歧义。当前仓库已有纤维精化相关结果，旧源码有助于比对前提与见证。频谱、相位和能量模块可作为特定表示下的模型。 [有限纤维](../GCT/Entropy/Fibers.lean) · [研究架构](../docs/RESEARCH_ARCHITECTURE.md) |

旧手稿把广义能量的物理本体解释列为待验证假说，把频率放在已选定的钟与相位之后。该范围与当前架构相容，可继续用于区分数学建模与经验检验。[研究架构](../docs/RESEARCH_ARCHITECTURE.md) · [应用与经验范围](../docs/APPLICATION_CATALOG.md)

## 恢复点

已恢复 WP-00 所需的原始材料。接续时从已核验的 LEG-01 开始，在隔离目录用固定工具链复编译和审计，再处理 LEG-02、LEG-03。对能由新定理覆盖的历史命题保留映射与原始来源；优先核验重参数化与闭环干预反例的增量价值。[工作包顺序](../WORK_PACKAGES.md#当前接续顺序)
