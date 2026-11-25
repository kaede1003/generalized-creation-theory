# 历史材料与隔离复现

从用户附件恢复的三个原包均已通过固定 Lean 工具链的隔离编译和基础依赖审计。审计与历史索引中的 314 个定理依赖集合逐项一致。WP-00 的 T098 复验基准独立登记了 88 项项目主命题，数学首版当前数量见定理台账。[隔离复现与源码映射](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [原包恢复取证](../ResearchLogs/2026-11-25-WP-00-ARCHIVE-RECOVERY.md) · [当前定理台账](../THEOREM_REGISTER.md)

下表中的 ZIP 曾从 ChatGPT Library 读取。SHA-256 记录的是当时对各完整 ZIP 的计算值。当前附件恢复了登记的前三层，后续使用该附件时可依次取出内嵌版本并按登记值核验。[原始材料来源](https://chatgpt.com/c/6b02fea5-3000-83ea-a5b8-ffb2e843e7b8)

| 编号 | 原始包（保留原名） | SHA-256 | 已核实边界 |
| --- | --- | --- | --- |
| LEG-01 | `Universe_Strict_Lean_Verification.zip` (651,064 B) | `ad3a22f7d6f84e3192c1cd62cef66d5bd583868a062241dcb4d49d51fed5f0a0` | 14 个 `Generalized/` 源模块，另有聚合模块和 Lake 配置，共 16 个 Lean 文件；有锁文件和历史证据，三个禁词的字面扫描无命中。 |
| LEG-02 | `Universe_Research_Revision.zip` (937,717 B) | `c52ef8a60205ec7e448f9e9758a920479f5d4ab25a74098b346707952078b458` | `Extensions/EntropyOrder.lean` 与 `Extensions/Feedback.lean`；内嵌基线 ZIP 的 SHA-256 等于 LEG-01。 |
| LEG-03 | `Universe_Universal_Input_Time_Verification.zip` (1,235,173 B) | `300430265ce10c01824670c04341da60a0a8182e71c094093a0148c739acedc2` | `Time/UniversalInput.lean`、`Time/RelationalClock.lean`、`Time/Reparametrization.lean`；内嵌基线 ZIP 的 SHA-256 等于 LEG-02。 |
| LEG-04 | `Universe_Hypotheses_Lean_Verification.zip` (811,394 B) | `50488513b0c83852f259c372f28424890f44b521ea01ace85040edb4aab1797c` | 较早的核对稿，部分 Lean 文件有禁词字面命中；保留溯源，优先从严格版本重放。字面命中本身不说明有自定义公理。 |
| LEG-05 | `Generalized_Spectral_Lean_Verification.zip` (438,166 B) | `76aa5aa2ce54c980a4d33250b126743144d85956280f02c1a3150965784c887c` | 较早的频谱构造稿，部分 Lean 文件有禁词字面命中；保留溯源，不能当成物理能量本体。 |

同批历史文档包括 `Universe_Strict_Theorem_Register.pdf`、`Universe_Hypotheses_Lean_Audit.pdf` 和 `Universe_Universal_Input_and_Time.pdf`。LEG-01 和 LEG-02 使用 Lean `4.19.0` 与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。LEG-03 证明模块只需 Lean 自带的 `Init` 和同包模块。LEG-04、LEG-05 以及 `Projection_Universe_Verification.zip`、`Seven_Level_Creation_Verification.zip` 仍处于历史追溯范围。

## 重跑与迁移

1. 在已有固定工具链和依赖的工作区，用 `python3 scripts/replay_legacy.py /path/to/Universe_Universal_Input_Time_Verification.zip` 重跑三包。脚本先核对 ZIP 摘要，只将证明模块交给固定 Lean 编译器，并在各自的临时目录进行依赖审计和实例检查。[复现脚本](../scripts/replay_legacy.py)
2. 迁移具体命题时先核对当前定理登记、所需前提和独立反例。LEG-03 的重参数化已在 T101 中得到固定联合读出的精确覆盖条件。闭环接口辨识仍可按所需命题迁移。保留原包摘要和声明名，发布时按需要引用相应的证明与见证。[定理登记册](../THEOREM_REGISTER.md) · [历史与当前对应](../ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md) · [T101 历史对照](../ResearchLogs/2026-11-25-WP-04-REPARAMETRIZATION.md)
