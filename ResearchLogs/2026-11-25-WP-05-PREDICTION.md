# WP-05 二值条件预测的最优错误计数（GCT-T026）

## 规格与验收

起点 `65b53ebcc75eaaa0592f93279b1f361a88868815`。按用户要求将历史 work 的 16 个提交快进合入并推送到 main，在 main 上继续。LEG-01 原包仍缺。起点完整构建和 299 项声明审计通过。

固定一个有限粗观察样本列表 E，非空时按出现位置均匀抽样。二值目标为 y，新增观测为 b。将 E 按 b 分成两项子列表。对任意固定布尔预测，错误计数是目标值与预测不符的样本项数。粗观察的最优判错计数是对两种常值预测取最小。新增观测后的最优值为两个子列表各自取最小后相加。

主命题：两子列表的最优计数之和不超过粗观察最优计数。等号当且仅当存在一种常值预测在两个子列表上均最优（允许并列及空子列表）。证明每种预测在粗样本上的计数等于两子列表计数之和，再对四个自然数的最小值作算术分析。非空 E 的归一化分母在两侧相同，因而给出经验 0–1 损失的最优风险比较。空 E 只陈述自然数计数。重复项改变权重。本轮不涉及对数型 Shannon 熵。

正例取两个不同布尔目标项并按值分开，最优错误数从 1 降为 0。另取两个非空子样本，目标在其中一组并列，另一组只含 false，共同最优预测为 false，等号成立。相同的两个状态支持可因重数而有不同风险，比对样本 [false,true,true] 与 [false,false,true,true] 的 1/3 和 2/4。

先写实例验证因缺少模块失败，加入计数定理后完整构建、审计和独立复核，登记、提交并直接推送 main。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。目标构建先因缺少预测接口失败，实现后同一目标通过。计数分解按列表归纳，算术等号判据由 Lean 的自然数线性算术验证。两个计数定义标为 `noncomputable`，供内核化简。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.Prediction
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lake-manifest.json
  git diff --check
)
```

规范检查覆盖 36 个文件、35 个模块。完整构建和 306 项声明的依赖审计通过。主命题 `refine_prediction` 仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。锁文件和空白检查通过。GitHub Actions 状态 API 返回 Forbidden，因此远端 CI 结果未核实。

独立数学与 Lean 审稿核对了同一粗纤维内按样本位置等权、条件观测分割、并列、空子样本及同分母归一化。严格改进对应两个子群体的严格多数相反。若两组最优标签相同，目标条件概率仍可以不同，结论只描述 0–1 判错风险。两位代理只读，Codex 实现、集成和验证。本轮未因额度中断。结束提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-05-PREDICTION.md` 定位。

若历史原包仍缺，下一轮接续 WP-07 的层级转换账本，先检查局部变化如何与边界通量配平。
