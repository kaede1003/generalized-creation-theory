# Generalized Creation Theory（GCT，广义创世理论）

研究一个数学问题：能否用不局限于空间维数或频率、振幅与相位的统一源态，描述一族层级实现、内部时间、因果反馈与分支？“原初能量”是待澄清的物理解释，不是预设存在的已知物理量。

**WP-11 已隔离复验至 GCT-T101，覆盖 91 项研究主命题。** 共享有限模型覆盖联合读出、生成相容性、延迟控制、守恒和分支合流。三个历史原包已复编译，保留了历史命题到现有定理的映射。后续验收进度见定理登记册。[形式化基础报告](docs/FOUNDATION_REPORT.md) · [历史证明复验](ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [定理登记册](THEOREM_REGISTER.md)

## 从这里开始

1. 阅读 [研究架构总则](docs/RESEARCH_ARCHITECTURE.md)：广义理论优先，应用特例后置。
2. 阅读 [长期工作包](WORK_PACKAGES.md) 中的当前接续顺序。
3. 额度恢复后按 [Codex 长期任务手册](docs/CODEX_LONG_TASK_GUIDE.md) 启动或接续，不要一次领取全部工作。
4. 阅读 [Codex 启动入口](docs/START_HERE_FOR_CODEX.md) 和最新 ResearchLogs。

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
