# Generalized Creation Theory（GCT，广义创世理论）

> **阶段状态（v1.0 Archive，封存于 `de34688`）**：广义数学骨架与边界审查已正式封存，不再继续追加同质工作包；通用形式化因果推断与系统辨识代码转入独立 Lean 4 库剥离。[阶段结题与封存报告](docs/FINAL_CLOSEOUT.md) · [Lean 4 去壳剥离蓝图](docs/LEAN_SPINOFF_BLUEPRINT.md)

研究一个数学问题：能否用不局限于空间维数或频率、振幅与相位的统一源态，描述一族层级实现、内部时间、因果反馈与分支？“原初能量”是待澄清的物理解释，不是预设存在的已知物理量。

**数学首版覆盖十个核心模块和 107 项验收主命题。** 总报告给出共同源态的存在和失败条件、可观测恢复、共享生成基准以及可区分机制的预定对照。WP-11 的 T107 基准及三个历史原包保留独立复验记录和源码映射。[数学首版总报告](docs/RESEARCH_DELIVERY.md) · [冻结版本复验](ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md) · [定理登记册](THEOREM_REGISTER.md) · [历史证明复验](ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md)

有限到无限续研新增 T119–T121，分别核对可数状态下的原线轨迹、无限时间的可测路径律，以及无限尺度快照的共同源态。[续研路线](ROADMAP.md#有限到无限的理论续研) · [续研总报告](ResearchLogs/2026-11-25-FINITE-TO-INFINITE-REPLAY.md)

**快照分叉与层级反馈。** 已验证确定性原线独立性、带日期快照的合法性与后续、随机分叉的联合观测，以及从同一快照干预高层状态时的低层反馈判据。[研究交付](docs/SNAPSHOT_BRANCHING.md) · [三阶段隔离复验](ResearchLogs/2026-11-25-WP-S3-PROBABILISTIC-FORK.md) · [层级反馈与公开证据](ResearchLogs/2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)

## 从这里开始

1. 阅读数学首版总报告，了解可实现条件、正反例与证据范围。[总报告](docs/RESEARCH_DELIVERY.md)
2. 查看十个模块的条件和见证，按台账定位 Lean 源码。[核心模块](docs/MATHEMATICAL_CORE.md) · [定理登记](THEOREM_REGISTER.md)
3. 在锁定工具链工作区重跑全库构建、依赖审计和独立验收。[复现命令](docs/RESEARCH_DELIVERY.md#复验入口)
4. 展开各研究线的历史与接续范围。[长期工作包](WORK_PACKAGES.md) · [Codex 接续入口](docs/START_HERE_FOR_CODEX.md)

## 核心文件

- [研究章程](RESEARCH_CHARTER.md) · [研究路线](ROADMAP.md) · [假说登记](HYPOTHESES.md)
- [定理台账](THEOREM_REGISTER.md) · [Lean 规范](LEAN_POLICY.md) · [模型使用策略](MODEL_USAGE_POLICY.md)
- [应用现象目录](docs/APPLICATION_CATALOG.md) · [历史材料清单](docs/LEGACY_IMPORT.md)

## 研究结构

**第一层：基础理论**——源态本体、生成算子、最小源态、内部时间、熵与秩序、层级投影、广义能量与不变量、因果反馈、分支继承、统一实现。

**第二层：通用数学性质**——存在性、唯一性、可识别性、可计算性、稳定性、可达性、守恒、因果闭合及适用边界。

**第三层：应用与压力测试**——物质、意识、思想、传统六神通（神足、天眼、天耳、他心、宿命、漏尽）、引力与推进、平行宇宙等。应用不能反向成为基础公理。

## 仓库结构

- `docs/`：研究规格、长期架构、Codex 接续手册与历史材料清单。
- `GCT/`：正式定义与证明；子目录 README 仅说明研究范围，不代表已有证明。
- `Examples/`：有明确边界的实例与反例。
- `ResearchLogs/`：研究断点、审查和交接记录。

## 证明与证据边界

使用固定 Lean/Mathlib 版本，遵守 [Lean 规范](LEAN_POLICY.md)。研究定理必须有显式前提、非空见证、反例审查和依赖审计。编译通过不是物理验证；数学分支不等于实际平行宇宙；传统名称不构成能力证据。未经核对的旧源码不得从对话摘要重建。
