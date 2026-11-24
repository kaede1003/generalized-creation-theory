# WP-05 有限多类条件 Shannon 熵（GCT-T031）

## 规格与验收

本地和远端 main 起点为 `c3f686a043ebe81ec9150b12c574c8a834eb6a3f`。LEG-01 仍缺，基线构建和 418 项声明审计通过。

固定非零概率粗事件，令有限细分组为 I，有限目标结果为 J。组权重 w(i) 在 I 上非负且总和 1。各组条件概率向量 p(i,j) 在 J 上非负且总和 1。混合概率 q(j)=∑ᵢ w(i)p(i,j) 在 J 上也是分布，交换求和并代入各行归一化即可得总和 1。零权重行使用任意归一化的占位分布。

定义 Shannon 熵 H(p)=∑ⱼ −p(j)log p(j)，以 Mathlib 的 `Real.negMulLog` 容纳零概率项，单位为自然对数。主命题：加权细分熵 ∑ᵢ w(i)H(pᵢ)≤H(q)，等号当且仅当每个非零权重组的概率向量在 J 上逐坐标等于 q。逐结果应用 `negMulLog` 的严格凹性和有限 Jensen 判据。交换两重有限求和后，将各坐标的非负差相加。总差为零恰当所有坐标差为零。有正权重的条件分布若在任一结果上不同，熵严格下降。

三个细分组上的条件分布取 δ₀、δ₀、δ₂，目标结果域为 {0,1,2}。等权时混合为 (2/3,0,1/3)，不同分布的第三组产生严格下降。换成权重 (1/2,1/2,0) 后混合仍是 δ₀，等号成立。两例共同验证零概率目标坐标与零权重行。

先写有限实例，验证缺少模块时失败。实现归一化混合和熵判据，完整构建、审计和独立审查通过后提交并推送 main。

## 边界与执行证据

目标结果集与细分组均显式列出。归一化蕴含两者非空，等号只比较列出的坐标。非零权重组可以含零概率坐标。将条件概率域推广到更一般概率空间时，还需证明这里使用的离散分解与该空间的条件分布相容。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例，目标构建因缺少模块失败。实现后样例非负证据中的两层分支逐一拆分，目标构建通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.CategoricalEntropy
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
  git diff --check
)
```

规范检查覆盖 44 个文件及 43 个模块，完整构建和 454 项声明的依赖审计通过。`categorical_refinement` 的基础依赖为 `propext`、`Quot.sound`、`Classical.choice`。复用既有 Mathlib 导入，依赖锁和 CI 配置保持原样。远端 CI 待核。

独立数学及 Lean 审稿复核了混合归一化、非负 Jensen 差、等式的双向推导及零概率坐标。两位代理只读，Codex 完成实现、构建与集成。本轮未因额度中断。结束提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-05-SHANNON-CATEGORICAL.md` 定位，直接提交并推送 main。

若历史原包仍缺，下一轮接续 WP-02 的偏作用，明确序列的实际复合域。
