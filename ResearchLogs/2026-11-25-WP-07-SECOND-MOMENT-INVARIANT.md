# WP-07 二阶矩与逐分支守恒（GCT-T062）

## 规格与验收

从本地和远端 `main` 的 `c32787c20375d407e55db1a1fbb975f825e673d5` 接续。状态类型有限，动作类型任意。转移权重非负且逐行归一化。令 `Q` 为任意实值状态量，以 `Q(start)` 为起点基准。二阶矩取平方量 `Q²` 的期望。

- 若一步均值等于起点量，则一步二阶矩减去起点量的平方，恰等于一步变化平方的期望，故其差非负。
- 在均值守恒下，二阶矩守恒当且仅当每个正概率后继都保持初值。由一步与固定有限动作序列的期望守恒等价，可得到两种矩在所有有限序列上同时守恒的对应判据。
- 正例在两个布尔位上等概率采取保持或交换。读出两位的真值总数。一个真值的状态有两个不同的正概率后继，二者总数均为一。
- 三状态模型从量值一公平分支到零或二时保持均值，但二阶矩变成二。改为向零概率 `3/4`、向二概率 `1/4` 时，每条有限动作序列保持二阶矩，但中间态一步均值为 `1/2`。两端均吸收，两例的量值均非负。

## 定理与对照

[`second_moment_difference_eq_weighted_square_deviation`](../GCT/Energy/SecondMomentInvariant.lean) 展开每项平方，并用归一化及均值等式化简。非负权重使所有平方差的加权项非负。若总和为零，每个正权重项的平方差都为零。反向逐项为零，再由恒等式得到二阶矩守恒。`expected_moments_preserve_iff_positive_support` 对原量和平方量分别应用已有的一步与多步期望判据。

[两位交换模型](../Examples/SecondMomentInvariant.lean) 的保持与交换是同一个概率转移的两个选择。只有一位为真时，保持和交换得到不同完整状态，概率各为 `1/2`，读数都等于一。[三状态对照](../Examples/ExpectedInvariant.lean) 分别验证只保留均值和只保留二阶矩均无法推出逐条守恒，即使每个量值都非负。

独立检查也去掉了两项权重约束。若把权重二赋给量值 `1/2`，以一为基准，权重和为二，均值求和仍为一，平方量求和却为 `1/2`。若把有符号权重 `(−1/4,7/4,−3/4,1/4)` 赋给量值 `(0,1,2,3)`，权重和、均值和二阶矩都等于一，但量值三有正权重。两项对照分别暴露归一化和非负性在判据中的作用，均用 Lean 的实数算术单独核验。

结论描述给定归一化转移与实值读出。多步陈述量化任意起点和每条固定动作序列。实际应用还需明确读出的量纲和独立检验。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认二阶矩定理和新增反例的验收声明因接口缺失而编译失败，实现后复编。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-second-moment-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.SecondMomentInvariant Examples.SecondMomentInvariant \
    Examples.ExpectedInvariant Examples.Ledger
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 102 个 Lean 文件和 101 个模块，1,765 项项目声明通过依赖审计。主定理和平方差恒等式的依赖在 `propext`、`Classical.choice` 与 `Quot.sound` 范围内。工具链、依赖锁定、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查重验了平方展开、非负项之和等于零、局部与全局量词、随机交换的两个不同后继及两个单项矩反例。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-SECOND-MOMENT-INVARIANT.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

原包可取得时先恢复 WP-00。其余情况下接续 WP-07，验证任意有限阶段的状态依赖随机动作策略如何保持期望量，以及只观测一种动作混合时哪些单动作偏移仍可能被掩盖。
