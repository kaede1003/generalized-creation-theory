# WP-09 概率投影与有限观测轨迹（GCT-T057）

## 规格与验收

从本地和远端 `main` 的 `ec299ea01e5e84abc8674da6dbf576d3693d5ba8` 接续。取有限状态类型、动作类型、读出函数及指定转移规律。每个动作和当前完整状态确定一个归一化的后继分布。给定一列动作及期待在各动作之后看到的读数，空轨迹概率为一，每一步筛选符合读数的后继，再将该步转移概率与后续轨迹概率相乘求和。

- 对每个动作、每一对同读数状态和每种下一读数，下一读数概率都相同，当且仅当从每一对同读数状态出发，每条有限动作和读数轨迹的概率都相同。
- 必要性用单步轨迹。充分性按轨迹长度归纳。同一读数纤维内，尾部轨迹概率相同，可从带权求和提出。空纤维的概率为零。
- 正例保留不可见的隐藏位，对可见位重新公平抽样。不同隐藏位产生不同的完整后继分布，而读数分布相同，所有有限轨迹概率也相同。
- 反例仍保留隐藏位，两种隐藏位下下一步可见位为真的概率分别为 `1/4`、`3/4`，真假两种读数始终都有正概率。相同后继读数支持无法保证轨迹同分布。

## 定理与前提对照

[`same_next_reading_probabilities_iff_trace_probabilities`](../GCT/Branching/ProbabilisticProjection.lean) 重用指定下一读数的概率定义。续接一项读数时，尾部轨迹概率在该读数纤维上恒定。若读数可实现，任选纤维中一个代表提出对应的尾部概率。若纤维为空，两边求和均为零。反向由 `trace_probability_singleton` 把单步轨迹化为下一读数概率。独立的 `trace_probability_bounds` 证明每条有限轨迹概率均在 `[0,1]`。

[四态模型](../Examples/ProbabilisticProjection.lean) 以布尔对表示可见位和隐藏位。公平转移下，任何初态的「真、假」两步轨迹概率为 `1/4`。起点 `(false,false)` 和 `(false,true)` 读数相同，到达完整状态 `(true,false)` 的一步概率分别为 `1/2` 和 `0`。偏置转移也保持隐藏位，所有初态的两种下一读数都有正概率，但这两个起点的下一步为真概率分别为 `1/4` 和 `3/4`。

`one_step_agreement_for_one_pair_can_fail_later` 使用同一状态和读数接口。可见位为假时，下一步将其设为真。可见位为真时，下一步把隐藏位的值写入可见位。两个可见位为假的起点对每项单步读数给出相同概率，却把「真、真」两步轨迹分别赋予概率 `0` 和 `1`。这核对了主定理对所有同读数状态对的一步条件。

结果适用于给定的有限状态马尔可夫转移和预先指定的动作序列。轨迹记录各动作后的读数，初始读数相等单列为比较前提。若动作随隐藏状态或其他未建模输入变化，需要另给动作选择规律。实际应用也需要独立检验规定的转移与测量过程。

## 复现

Lean 固定为 `4.19.0`（`6caaee842e94`），Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认使用主接口的验收声明因目标定义和定理缺失而编译失败，实现后以同一接口复编。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-projection-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.ProbabilisticProjection Examples.ProbabilisticProjection \
    Examples.ProjectedBranches
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 92 个 Lean 文件和 91 个模块，1,377 项项目声明通过依赖审计。主定理只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。工具链、锁定依赖、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了同读数状态对的全称量词、空纤维、一致的有限轨迹递推及支持与概率的区别。审查还在独立的四状态递减模型中检查仅比较选定起点时的二步反例。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-PROBABILISTIC-PROJECTION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得原包，恢复 WP-00。否则接续 WP-09，从原读数分区逐轮比较进入各类的概率质量，研究保留原读数的最粗相容细化。检查原读数轨迹同分布的状态是否仍可能被该细化区分。
