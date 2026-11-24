# WP-07 状态依赖随机动作与期望守恒（GCT-T063）

## 规格与验收

从本地和远端 `main` 的 `6a9c2340844db99df63c4e48ba365c539544b77b` 接续。状态和动作类型有限。给定归一化的受控转移，每一阶段规则按当前完整状态给出归一化动作分布。将该动作分布与各动作的后继分布混合，得到该阶段的状态转移。阶段规则序列预先给定，各阶段实际选取的动作随当前状态随机变化。

- 每个动作在每个状态保持所给实值量的一步期望，当且仅当从任意状态出发的任意有限阶段规则序列保持终点期望。
- 充分性把阶段混合的后继期望写成各动作期望的加权和，再复用固定序列的期望判据。必要性用只选指定动作的单阶段点质量规则。
- 正例的两个动作是保持及公平分支。两者分别保持期望，因此即使规则根据当前状态改变动作分布，终点期望仍保持。
- 反例从存量一出发，一个动作送到零，另一个送到二，两端吸收。固定等权混合反复应用时保持期望，允许按状态在中间态只选上升动作则一步期望变为二。

## 定理与对照

[`mixed_transition_expectation`](../GCT/Energy/AdaptiveExpectedInvariant.lean) 交换动作和后继的有限求和。若在当前状态每个动作的一步期望都是初值，动作分布归一化后，加权和也等于初值。`expected_after_stage_rules_preserves_iff` 把每个混合规则作为已有有限动作词定理中的一项。反向只需从任何起点使用一阶段、恒选指定动作的规则。

[三状态模型](../Examples/AdaptiveExpectedInvariant.lean) 的正例在中间态对保持和公平分支各赋概率 `1/2`，其余状态选择保持。中间态的后继权重为 `(1/4,1/2,1/4)`，两个动作均单独保持期望。反例的等权规则对每个起点、任意重复次数都守恒，但只在中间态选上升的一阶段规则使期望从一变成二。因此单一动作混合的长期期望数据仍可隐藏各动作各自的偏移。

状态和动作需要有限，阶段规则类型可无限。规则在每阶段可读取当前完整状态，包括原读出未保留的量。阶段规则序列预先指定，结果比较这些条件下的终点期望。应用到实际存量仍需确定被测量、转移和动作选择条件。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认验收声明因阶段规则期望接口缺失而失败，实现后复编同一接口。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-adaptive-invariant-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.AdaptiveExpectedInvariant Examples.AdaptiveExpectedInvariant \
    Examples.ExpectedInvariant Examples.ProbabilisticFeedback
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

用 `lake env lean --stdin -DwarningAsError=true` 核对固定动作序列的特例。把每个动作换成恒定点质量规则后，终点期望与原序列完全相同。

```lean
import GCT.Energy.AdaptiveExpectedInvariant

open GCT.Causality GCT.Energy GCT.Entropy

theorem fixed_word_expected_eq_stage_rules {State Action : Type} [Fintype State] [Fintype Action]
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ)
    (actions : List Action) (start : State) :
    expectedAfterStageRules transition quantity (actions.map fun action _ => pointDistribution action) start =
      expectedAfter transition quantity actions start := by
  unfold expectedAfterStageRules
  induction actions generalizing start with
  | nil => rfl
  | cons action rest ih =>
    simp only [List.map_cons, expectedAfter, mixed_transition_point_rule_mass, ih]
```

定向和全库构建通过。词面检查覆盖 104 个 Lean 文件和 103 个模块，1,796 项项目声明通过依赖审计。主定理和混合期望公式的依赖在 `propext`、`Classical.choice` 与 `Quot.sound` 范围内。工具链、依赖锁定、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了混合求和、局部与全局量词、点质量规则、固定动作序列的特例和固定混合的反例。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-ADAPTIVE-EXPECTED-INVARIANT.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

原包可取得时先恢复 WP-00。其余情况下接续 WP-04，复用有限转移的一步期望守恒，验证有界停止且只依赖当前状态和已发生历史时的读数期望。另检验先观察下一步、再决定选取哪个时间读数的反例。
