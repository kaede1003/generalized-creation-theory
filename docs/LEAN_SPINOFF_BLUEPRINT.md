# Lean 4 核心数学资产去壳剥离蓝图（`VerifiedIdent`）

本蓝图将广义创世理论（GCT）仓库中与领域叙事解耦、可直接服务于**形式化因果推断、概率耦合与隐状态系统辨识**的 Lean 4 模块和精确计算脚本，按经过 import 有向无环图（DAG）精确核验的依赖闭包剥离为独立项目 **`VerifiedIdent`**。

---

## 1. 剥离范围与精确依赖核验

截至 `de34688`，核心库 `GCT/` 共 178 个模块（13,734 行）。通过解析全部 `.lean` 文件的 `import` 依赖闭包，可按零残缺依赖切出三个主题清晰的组件套件（共 **111 / 178 个模块，9,167 行**），完整避开 `GCT.Energy`（账本/通量）、`GCT.Time`（因果钟/采样）、`GCT.Realization`（关系实现外层）和 `GCT.Smoke` 等 GCT 语境模块：

| 套件（Barrel 入口） | 依赖闭包规模 | 涉及命名空间 | 核心可复用数学内容 | 配套 Python 精确工具 |
| --- | --- | --- | --- | --- |
| **`VerifiedIdent.CausalBounds`** | **30 模块，2,142 行**（完全自包含，零依赖 `SourceState`/`Hierarchy`/`Time`/`Generator`） | `Causality`(21), `Entropy`(6), `Branching`(3) | 两段中介锐界、Rogan–Gladen 代理错分校准、旁路稳健区间、匹配回放对照、多臂与三臂排除界、普通通道重叠与响应幅度界、单调/区间输入识别、经核验重置重叠界 | `check_mediator_exclusion.py`、`check_transcript_tv.py` |
| **`VerifiedIdent.ProbabilisticCoupling`** | **55 模块，4,853 行** | `Branching`(26), `Entropy`(13), `Hierarchy`(9), `Generator`(3), `SourceState`(2), `Causality`(1), `Time`(1) | 有限观测耦合、受控马尔可夫核耦合、投影初态与 Kolmogorov 完整轨迹扩展、可数/无限迹、快照紧致性、联合记录图森林充要条件、有限样本判别、观测通道贝叶斯风险与统一收缩界、条件 Brier 风险 | — |
| **`VerifiedIdent.SystemIdentifiability`** | **62 模块，4,402 行** | `Causality`(25), `Hierarchy`(14), `Branching`(11), `Entropy`(5), `Generator`(3), `SourceState`(2), `Realization`(1), `Time`(1) | 有限自治轨迹与最小确定自动机下界、二元时间核平方根与共用读出、有限历史时限矩阵秩界、有限状态两两合流与同步动作串、关系/概率细化判定器、二元词与混合分布矩辨识及稳定性 | `check_autonomous_trace.py`（原 `check_gct_autonomous_trace.py`） |

> **合并并集**：三套件去重后共 **111 个核心模块（9,167 行）**，另有 **68 个 `Examples/` 模块**（`causal-bounds` 最小档对应 **18 个 `Examples/` 模块**）的传递依赖完全落在该并集内，可按需一并导出为验证算例与反例集。

---

## 2. 推荐分期发布策略

### 阶段 A · MVP v0.1：最小独立包 `causal-bounds`（最优先）
- **规模**：仅 **30 个 Lean 模块（2,142 行）** + 2 个无第三方依赖的 Python 有理数精确计算器（可选 18 个算例/反例模块）。
- **优势**：
  - 依赖树极浅（仅依赖基础 `Entropy.*` 与 3 个 `Branching.*` 概率引理），完全不含 `SourceState` / `Hierarchy` / `Generator` 抽象外壳；
  - 学术定位非常锐利：**Lean 4 Verified Partial Identification & Mediation Bounds**（面向因果推断、生物统计错分校正、受控试验中介分析与安全审计）；
  - 便于快速做英文文档润色、单元测试与独立 CI 编译发布。

### 阶段 B · Full v1.0：完整三套件 `full`
- **规模**：**111 个 Lean 模块（9,167 行）** + 可选 68 个反例/算例模块 + 3 个 Python 精确工具。
- **结构**：保留单一根命名空间 `VerifiedIdent`，对外提供三个领域标准 Barrel 入口：
  - `import VerifiedIdent.CausalBounds`
  - `import VerifiedIdent.ProbabilisticCoupling`
  - `import VerifiedIdent.SystemIdentifiability`
- **命名空间映射安全性**：经全库静态审计，除 `GCT/Smoke.lean`（不导出）与 `GCT/SourceState/Basic.lean`（`namespace GCT` / `end GCT`）外，其余所有代码引用均为显式前缀 `GCT.<Submodule>`。将根标识符 `GCT` 机械双射替换为 `VerifiedIdent` 不改变任何内部局部符号解析与证明项，可在锁定工具链（Lean `4.19.0` + Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`）下保持证明语义完全等价。

---

## 3. 自动化导出与本地校验工具

本仓库已提供一键导出脚本 [`scripts/export_lean_spinoff.py`](../scripts/export_lean_spinoff.py)，支持两档配置：

```bash
# 导出最小独立包 CausalBounds（30 模块，2,142 行）
python3 -E scripts/export_lean_spinoff.py \
  --profile causal-bounds \
  --include-examples \
  --output /path/to/verified-ident-causal

# 导出完整三套件（111 模块，9,167 行）
python3 -E scripts/export_lean_spinoff.py \
  --profile full \
  --include-examples \
  --output /path/to/verified-ident
```

导出器自动完成以下工作并执行静态一致性检查：
1. 按种子集合实时计算精确传递闭包，保证无遗漏依赖；
2. 将 `GCT` 根命名空间重映射为 `VerifiedIdent`（支持 `--namespace` 自定义）；
3. 复制锁定的 `lean-toolchain`、`lake-manifest.json`，生成新的 `lakefile.lean`、顶层入口模块、三套件 Barrel 模块、适配新命名空间的 `scripts/check_lean_policy.py` 与 `.github/workflows/lean-ci.yml`；
4. 打包对应的 Python 精确校验脚本并生成去壳英文 `README.md`；
5. 自动核验导出目录：**零禁词（`axiom`/`sorry`/`admit`/`native_decide`）、零残留 `GCT` 代码引用、100% 内部 `import` 闭环**。

---

## 4. 后续在独立仓库中的清理清单（发布前）

1. **在带 Lean 4.19.0 环境或 GitHub Actions 中运行一次全量编译与内核公理审计**：
   ```bash
   python3 scripts/check_lean_policy.py --emit-audit /tmp/VerifiedIdentAudit.lean
   lake build
   lake env lean --root=/tmp -DwarningAsError=true /tmp/VerifiedIdentAudit.lean
   ```
2. **术语去壳与接口整理**：将残留的少量内部历史注释统一为标准统计学 / 马尔可夫核 / 自动机英文术语；视社区需求逐步将 `CausalBounds` 内部子目录由 `Causality/` 扁平化或提交可通用引理至 Mathlib。
3. **开源许可与可见性确认**：原 GCT 仓库保持私有封存；`VerifiedIdent` 仅包含纯数学定理与合成算例，不包含任何未公开研究日志、外部资料摘录或个人记录，经确认许可协议（如 Apache-2.0 / MIT）后可独立建库公开。
