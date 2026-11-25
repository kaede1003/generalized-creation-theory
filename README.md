# Generalized Creation Theory（GCT，广义创世理论）

研究一个数学问题：能否用不局限于空间维数或频率、振幅与相位的统一源态，描述一族层级实现、内部时间、因果反馈与分支？“原初能量”是待澄清的物理解释，不是预设存在的已知物理量。

**WP-11 的形式化基准覆盖 GCT-T011 至 GCT-T107 的 97 项研究主命题。** 交付说明汇总联合实现、生成相容性、源态恢复、跨层反馈和分支继承的条件及失败见证。三个历史原包已复编译，并保留了历史命题到现有定理的映射。[形式化交付](docs/RESEARCH_DELIVERY.md) · [T107 隔离复验](ResearchLogs/2026-11-25-WP-11-BASELINE-107.md) · [历史证明复验](ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [定理登记册](THEOREM_REGISTER.md)

**快照分叉与层级反馈。** 已验证确定性原线独立性、带日期快照的合法性与后续、随机分叉的联合观测，以及从同一快照干预高层状态时的低层反馈判据。[研究交付](docs/SNAPSHOT_BRANCHING.md) · [三阶段隔离复验](ResearchLogs/2026-11-25-WP-S3-PROBABILISTIC-FORK.md) · [层级反馈与公开证据](ResearchLogs/2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)

## 从这里开始

1. 阅读交付说明，了解可实现条件、正反例与证据范围。[形式化交付](docs/RESEARCH_DELIVERY.md)
2. 查看基础报告和定理登记，定位模型与 Lean 源码。[形式化基础报告](docs/FOUNDATION_REPORT.md) · [定理登记](THEOREM_REGISTER.md)
3. 按固定版本重跑构建、依赖审计和独立验收。[复现命令](docs/FOUNDATION_REPORT.md#隔离复现与证据)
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
