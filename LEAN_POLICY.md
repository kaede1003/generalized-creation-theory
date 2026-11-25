# Lean 形式化准入标准

- 固定 Lean `4.19.0`。Mathlib 同代发行版 `v4.19.0` 固定到提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`；根清单同时锁定传递依赖。升级应独立提交，重新编译、审核依赖和历史定理。
- 不得向形式系统添加自定义公理，不得留下未完成证明，不得使用 `native_decide` 或依靠外部计算结果进入可信基础。项目所有 Lean 源码（含注释）禁止出现 `axiom`、`sorry`、`admit`、`native_decide` 字样。说明性文字放在 Markdown。研究假设必须作为定理的显式参数或结构字段；不得用未证断言建立全局事实。
- 只允许标准逻辑依赖 `propext`、`Classical.choice`、`Quot.sound`，不是要求每个定理都依赖它们。CI 根据 Lean 已编译环境逐个收集项目声明的传递基础依赖，拒绝白名单外的依赖；定理的列表写入日志。以编译和依赖审计为必要条件，不能把词面检查当成证明或安全边界。额外导入库和任何信任边界变化仍需独立审查。
- 存在性证明必须在定理登记中说明所涉空间、参数或纤维何以非空：提供显式见证或明确的非空假设并证明该假设在至少一个具体模型可满足。仅对空域成立、仅凭蕴含式前件不可满足、或把结论等价项写成前提的主张不得标为实质证明。
- 每个重要定理必须有独立反例审查，说明去掉哪些条件会失效；至少检查空域、退化投影、非可识别性等相关边界。找不到反例不等于证明，不能把研究计划或数值实验登记为 Lean 定理。
- Lean 内核验证条件性数学命题；不能据此分配任何物理或经验结论的可信度。
- CI 在推送或 PR 时运行词面检查、编译、依赖审计；不接触密钥或真实数据。复验：`python3 scripts/check_lean_policy.py --emit-audit /tmp/GCTAudit.lean`，随后 `lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Analysis.SpecialFunctions.BinaryEntropy`、`lake build`、`lake env lean --root=/tmp -DwarningAsError=true /tmp/GCTAudit.lean`。当前冒烟代码仅用来检查基础设施，不是旧研究成果。

CI 缓存预热也含离散概率质量函数、几何分布和可测随机轨迹，完整列表在工作流。所有项目模块均须编译并审计。[Lean CI](.github/workflows/lean-ci.yml)

Mathlib 缓存域不可达时，可使用 `lake build proofwidgets:release` 获取固定版本的 ProofWidgets 发布产物，再执行 `lake --no-cache build` 从源码构建 Lean 依赖。后续依赖审计命令相同。
