# WP-08 公开历史反馈与轨迹概率（GCT-T060）

## 规格与验收

从本地和远端 `main` 的 `0e3bea47445f2366994cfdf6c6311252b4dd4599` 接续。状态和动作类型有限，读数可判等。给定归一化的受控后继分布，以及每一步条件于当前公开前缀与源态的动作分布。每一步先选择动作，再依该动作和完整状态作概率转移，记录动作与转移后的读数并接到公开前缀末尾。

- 公开控制器只根据同一公开前缀选择动作分布。对任意固定动作与读数轨迹，反馈下的联合概率等于按这些固定动作得到的轨迹概率，乘上沿该轨迹逐步选择所记动作的概率之积。各步的选择概率在相应前缀上求值。
- 每个动作在所有同读数状态对上保持下一读数分布，当且仅当所有公开控制器都保持这些状态对的有限反馈轨迹同分布。比较从同一个公开前缀开始。必要性取选择指定动作的确定控制器和单步轨迹。
- 正例保留隐藏位，控制器先等概率选择翻转或保持可见位，再依据上一步读数决定是否翻转。可见位为假的两个不同隐藏起点对所有公开反馈轨迹同分布。
- 反例允许控制器直接读取隐藏位，用它选择翻转或保持。两种动作各自保持读数相容，但控制器可以使两个同读数起点具有不同的一步可见结果。

## 定理与对照

[`public_feedback_trace_probability_eq_weight_mul`](../GCT/Causality/ProbabilisticFeedback.lean) 对轨迹长度归纳。在某条给定轨迹上，公开控制器的下一前缀和动作权重对所有可能后继都是相同的，可从后继求和提出。`same_next_reading_probabilities_iff_public_feedback_traces` 复用固定动作轨迹的等价判据。逆向为每个待检验动作选择点质量策略，此时对应单步轨迹的动作权重为一。

[布尔模型](../Examples/ProbabilisticFeedback.lean) 证明保持和翻转各自相容。公开控制器下，从可见位为假的起点出发，先保持再翻转和先翻转再保持两条轨迹各有概率 `1/2`。对前两次动作和第一步读数求和，第二步读到真的概率为一，且隐藏位取任一值结果均相同。隐藏控制器以隐藏位决定动作，对两种动作求和后，两个同读数起点的下一步读到真的概率分别为 `0` 和 `1`。

同一公开控制器也可能不给某些动作轨迹分配权重。在上述模型中，从可见位为假的状态连续指定两次保持，连续读到假的概率为一。该控制器在第一次读到假之后会翻转，因此相同的动作与读数轨迹在反馈下的联合概率为零。由联合轨迹概率恢复固定动作概率时，需要该轨迹的策略乘子非零。乘子为零时，联合轨迹概率为零。公式使用预先指定动作的轨迹概率，动作可能随之前的读数而选择。

比较的两次运行使用同一个控制器和公开前缀，初始读数相等单列为前提。结论采用给定的受控转移与动作条件分布。若动作选择额外依赖隐藏状态或与隐藏状态相关的随机源，需要描述相应的条件分布。本轮核验指定数学模型及概率律。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认公开控制器的验收声明因接口缺失而编译失败，实现后复编同一接口。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-feedback-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.ProbabilisticFeedback Examples.ProbabilisticFeedback \
    Examples.ProbabilisticProjection Examples.Coupling
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 98 个 Lean 文件和 97 个模块，1,695 项项目声明通过依赖审计。两个主定理的依赖在 `propext`、`Classical.choice` 与 `Quot.sound` 范围内。工具链、锁定依赖、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了同一公开前缀、历史递推、乘积因子、点质量逆向证明和隐藏控制反例。另用 Lean 验证策略权重非零时可消去因子，以及权重为零时反馈轨迹概率为零。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-PROBABILISTIC-FEEDBACK.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若历史原包可取得，恢复 WP-00。否则接续 WP-11，以包含 GCT-T011 至 GCT-T060 的提交为新的隔离复建基准。重跑三种有限判定器，核对概率投影、相容分区与反馈的适用范围，保留以往基准的复现记录。
