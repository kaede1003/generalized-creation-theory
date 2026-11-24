# WP-04 有界历史停止与读数期望（GCT-T064）

## 规格与验收

从本地和远端 `main` 的 `7c20acfb143ea10e242521b4226fd2604ce1d91c` 接续。状态和动作类型有限。给定归一化的受控转移、实值读数、自然数步数上限。每一步先检查是否停止；若继续，则根据当前状态和已发生的动作、后继状态记录选取动作分布，再按所选动作转移并添加记录。上限耗尽时取当前读数。

- 每个动作在每个状态保持一步期望，当且仅当从任意历史前缀和状态开始，任意有界、仅依当前状态和已发生历史的动作策略与停止规则都保持停止读数的期望。
- 充分性按剩余步数归纳，停止时直接取当前值，继续时对动作和后继分别取期望。必要性取上限一、恒不提前停止和恒选指定动作的策略。
- 正例从量值一公平分支到量值零和二，两端吸收。若历史中已经到达零则停止，否则至多走两步。两个正概率分支可在不同步数结束，停止读数的期望仍为一。
- 反例先看同一公平模型的下一步。若下一步到零就回选初值一，若到二就选下一步的二。选取的步数最多一，期望为 `3/2`。这一选取使用了决定时点之后的状态信息。

## 定理与对照

[`expected_at_bounded_stop_preserves_of_one_step`](../GCT/Time/BoundedStopping.lean) 归纳时同时推广前缀和当前状态。对继续的情形，带着新增记录的尾部期望化成后继读数。内层后继期望由一步条件化为当前读数，外层动作分布归一化后仍给出当前读数。`expected_at_bounded_stop_preserves_iff` 加上单步点质量逆向证明，并与已有固定序列判据连接。

[三状态模型](../Examples/BoundedStopping.lean) 的策略只选唯一动作。初始历史为空，停止条件为历史中出现过零。下行分支到零后立即停止，上行分支到二后条件仍为假，最终在第二步的上限结束。两条分支都具有正概率，停止读数的期望为一。

回选规则从同一个起点和同一个一步转移分布选取读数。下行的选取值为一，上行的选取值为二，概率各为 `1/2`。`no_bounded_stop_attains_retrospective_expectation` 证明在这个模型和起点，任何符合前提的策略、停止规则、上限和起始历史都不能产生该回选期望。

这里的步数是模型转移的计数，上限为预先给定的自然数。策略与停止规则读取模型提供的完整当前状态及先前实际记录。读数可以是任意指定的实值状态量。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认验收声明因有界停止接口缺失而编译失败，实现后复编同一接口。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-bounded-stopping-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Time.BoundedStopping Examples.BoundedStopping \
    Examples.BranchClocks Examples.AdaptiveExpectedInvariant
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 106 个 Lean 文件和 105 个模块，1,821 项项目声明通过依赖审计。主定理的依赖为 `propext`、`Classical.choice` 与 `Quot.sound`。工具链、依赖锁定、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了抽样之前检查停止、实际动作与后继的记录顺序、剩余步数归纳、点质量策略和事后回选反例。另用 Lean 验证恒选一个动作且走到上限时，终点期望和原重复动作序列的期望相等。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-04-BOUNDED-STOPPING.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若历史原包可取得，恢复 WP-00。其余情况下接续 WP-07，研究有界停止下的期望通量账本。比较一步期望平衡、停止存量与沿途累计通量的期望关系，并检验期望平衡但实际分支账目不平衡的模型。
