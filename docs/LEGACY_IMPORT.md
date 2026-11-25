# 历史材料待导入清单

**当前状态：LEG-01 至 LEG-03 的原始 ZIP 已从用户上传的外层包和内嵌链确认。** 三份文件均匹配下表的字节数和 SHA-256，成员 CRC 核验通过。历史 Lean 源码尚待隔离重放。[本轮恢复取证](../ResearchLogs/2026-11-25-WP-00-ARCHIVE-RECOVERY.md)

下表中的 ZIP 曾从 ChatGPT Library 读取。SHA-256 记录的是当时对各完整 ZIP 的计算值。当前附件恢复了登记的前三层，后续使用该附件时可依次取出内嵌版本并按登记值核验。[原始材料来源](https://chatgpt.com/c/6b02fea5-3000-83ea-a5b8-ffb2e843e7b8)

| 编号 | 原始包（保留原名） | SHA-256 | 已核实边界 |
| --- | --- | --- | --- |
| LEG-01 | `Universe_Strict_Lean_Verification.zip` (651,064 B) | `ad3a22f7d6f84e3192c1cd62cef66d5bd583868a062241dcb4d49d51fed5f0a0` | 14 个 `Generalized/` 源模块，另有聚合模块和 Lake 配置，共 16 个 Lean 文件；有锁文件和历史证据，三个禁词的字面扫描无命中。 |
| LEG-02 | `Universe_Research_Revision.zip` (937,717 B) | `c52ef8a60205ec7e448f9e9758a920479f5d4ab25a74098b346707952078b458` | `Extensions/EntropyOrder.lean` 与 `Extensions/Feedback.lean`；内嵌基线 ZIP 的 SHA-256 等于 LEG-01。 |
| LEG-03 | `Universe_Universal_Input_Time_Verification.zip` (1,235,173 B) | `300430265ce10c01824670c04341da60a0a8182e71c094093a0148c739acedc2` | `Time/UniversalInput.lean`、`Time/RelationalClock.lean`、`Time/Reparametrization.lean`；内嵌基线 ZIP 的 SHA-256 等于 LEG-02。 |
| LEG-04 | `Universe_Hypotheses_Lean_Verification.zip` (811,394 B) | `50488513b0c83852f259c372f28424890f44b521ea01ace85040edb4aab1797c` | 较早的核对稿，部分 Lean 文件有禁词字面命中；保留溯源，优先从严格版本重放。字面命中本身不说明有自定义公理。 |
| LEG-05 | `Generalized_Spectral_Lean_Verification.zip` (438,166 B) | `76aa5aa2ce54c980a4d33250b126743144d85956280f02c1a3150965784c887c` | 较早的频谱构造稿，部分 Lean 文件有禁词字面命中；保留溯源，不能当成物理能量本体。 |

一并定位到 `Universe_Strict_Theorem_Register.pdf`、`Universe_Hypotheses_Lean_Audit.pdf`、`Universe_Universal_Input_and_Time.pdf` 等历史文档。严格报告称已核验 255 个声明，历史版本为 Lean 4.19.0 + Mathlib v4.19.0；这不是本仓库重新编译的结果。原包配置显示 LEG-01 和 LEG-02 使用的 Mathlib 源提交为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，LEG-03 的外层 Lake 配置则不声明 Mathlib。另一组早期资料 `Projection_Universe_Verification.zip` 与 `Seven_Level_Creation_Verification.zip` 仅核对了目录记录，本次未读包字节。

## 将来如何导入

1. 开单独的导入任务，核对来源和发布范围；首次导入仅针对 LEG-01，保留原目录与文件摘要。不要把旧报告里的表述重写成原 Lean 源码。
2. 只在隔离目录从可信固定工具链复建。查看归档路径、依赖清单、额外脚本及日志范围；不要直接执行归档里的安装、验证或启动脚本。
3. 在原工具链上复编译，独立重做基础依赖审计、存在性与非空性检查、反例复核。复现失败时保留原材料和失败日志，标注差异，不覆盖历史。
4. 映射历史声明到 [定理登记册](../THEOREM_REGISTER.md)，再单独建立迁移提交。先复建 LEG-01，再按 LEG-02、LEG-03 的版本链复核；不要将各版本的同名定理重复计入。
