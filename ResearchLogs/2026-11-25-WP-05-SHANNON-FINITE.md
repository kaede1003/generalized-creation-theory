# WP-05 有限多组条件 Shannon 熵（GCT-T030）

## 规格与验收

本地和远端 main 起点为 `2cf9941ec5de51bfffb1592848d03d065e806441`。LEG-01 仍缺，基线构建和 411 项声明审计通过。

固定非零概率的粗观察事件。二值目标 Y 的细分组取任意有限索引集合 I，组权重 w(i) 非负且总和为 1。组内成功概率 p(i)∈[0,1]，合并成功概率 p̄=∑ w(i)p(i)。权重为零的一组可在该区间任取占位概率。条件 Shannon 熵以自然对数为单位。

主命题：加权条件熵 ∑ w(i)h(p(i))≤h(p̄)，且等号当且仅当每个非零权重组的概率 p(i) 等于 p̄。总权重为 1 保证正权重支撑非空，因此也等价于所有正权重组的条件概率彼此相等。复用 Mathlib 的有限 Jensen 不等式和严格凹性等号定理，再将实数标量乘法改写为乘法。这里有限性施加于细分组数量，底层概率样本空间可以更一般。本轮仍只刻画二值目标，不建造一般概率空间。

用三组条件概率 (0,0,1) 展示两种边界。权重均为 1/3 时严格下降，第三组不同概率有正权重；权重为 (1/2,1/2,0) 时等号，第三组概率与正权重组不同也不影响合并结果。

先写两项三组实例，验证缺少多组判据时失败，再实现对既有 Jensen 定理的封装。完整构建、审计和独立审查通过后，在 main 上登记、提交并推送。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例时目标构建因 `finite_refinement` 未定义而失败，加入判据后通过。首次依赖审计拒绝三组样例常量生成的 `Multiset.ndinsert` 编译专用符号。样例索引集改为 `noncomputable` 定义供内核评估，审计方式不变。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.Shannon
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
  git diff --check
)
```

规范检查覆盖 42 文件和 41 模块，完整构建与 418 项声明审计通过。`finite_refinement` 依赖 `propext`、`Quot.sound` 与 `Classical.choice`。依赖和 CI 配置保持既有版本，远端 CI 结果待核。

独立数学与 Lean 审稿复核了归一化下支撑非空、只有非零权重组参与等号条件、概率差异导致严格下降和对原有两组定理的兼容性。两位代理只读，Codex 实现、验证和集成。本轮未因额度中断。结束提交可由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-05-SHANNON-FINITE.md` 定位，直接提交并推送 main。

若历史原包仍缺，下一轮接续有限多类目标，逐个结果检查概率向量在正权重组上是否相同。
