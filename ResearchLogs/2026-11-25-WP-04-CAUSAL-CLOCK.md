# WP-04 有限因果关系的全局钟（GCT-T081）

## 规格

从 `main` 的 `f65907118be9ab466da0ab242fde12ca2b112742` 接续。给定状态类型及允许转移关系 `step`。用 `Relation.TransGen step` 表示至少执行一步的有限转移路径。无环指每个状态都无法经这类路径返回自身。全局钟是状态到自然数的函数，每条允许边的后态钟值须严格大于前态钟值。充分性证明假定状态集有限。[内部时间范围](../docs/EMERGENT_TIME.md)

## 定理与见证

`strict_causal_clock_transGen` 沿非空路径归纳，证明每条边严格递增就使整条路径严格递增。因此任意状态集上的严格钟都排除回返路径。

有限无环时，`causalPredecessors` 收集能经非空路径到达给定状态的严格前驱。`causalPredecessorClock` 把集合大小作为钟值。对于一条边 `x → y`，到达 `x` 的每个严格前驱都可沿这条边到达 `y`。此外 `x` 属于 `y` 的严格前驱集合，无环性使它不属于自己的严格前驱集合。严格包含推出钟值增加。每个状态都不在自己的严格前驱集合，因此所有钟值都严格小于状态总数。`exists_strict_causal_clock_iff` 汇总有限模型上的两向判据。[全局钟定理与上界](../GCT/Time/CausalClock.lean)

四状态菱形从底分别通向两个不同中间状态，二者再通向顶。严格前驱数按底、左、右、顶排列为 `0, 1, 1, 3`。显式赋值 `0, 1, 1, 2` 也满足严格性。两个中间状态可同时取钟值 `1`。[菱形分支见证](../Examples/CausalClock.lean)

两态交换关系存在从假到真再到假的非空路径，因而无法分配沿每条边严格递增的钟。三状态图的允许边为 `0 → 1`、`1 → 2`、`0 → 2`，状态编号本身是严格钟。如果每边恰加一，两步路径使终点钟值为起点钟值加二，捷径使它为起点钟值加一。[回返路径和逐边加一反例](../Examples/CausalClockBoundary.lean)

有限性的边界由反向自然数链给出。沿 `n+1 → n` 每步严格降低状态编号，所以没有非空回返路径。若某个自然数钟沿这些边严格递增，归纳得任意 `n` 满足 `clock(n) + n ≤ clock(0)`。取 `n = clock(0) + 1` 即矛盾。[无限无环反例](../Examples/CausalClockBoundary.lean)

该钟编码允许转移的方向。不可比较的状态允许共用钟值，固定一步的长度和现实计时的标定另有条件。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。无环性及有界钟验收声明先因模块缺失而失败，实现后通过。独立复核重新检验了前驱集合严格包含、反向自然数链及捷径冲突。另用 Lean 核对 `n` 状态的有限链迫使任意严格自然数钟的最后一个读数至少为 `n−1`。定理和反例的字节一致副本通过覆盖 26 项声明的专项依赖审计。

首轮审计拒绝了菱形见证中自定义事件类型及集合枚举触发的编译器生成依赖。最终见证使用布尔对及现有的积类型有限枚举，把证明用的前驱集合表声明为非计算定义。分支关系和四个钟值重新通过 Lean 验证，使用原审计规则的菱形专项检查覆盖 70 项声明。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-causal-clock-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Time.CausalClock Examples.CausalClock Examples.CausalClockBoundary \
    Examples.Clock Examples.BranchClocks
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 155 个 Lean 文件和 154 个模块，2,941 项项目声明通过依赖审计。无环性判据、前驱数构造与关键反例的依赖均在 `propext`、`Classical.choice` 和 `Quot.sound` 范围内。本地验收累计 71 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三个历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-04-CAUSAL-CLOCK.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-04，考察单根可达模型中恰增一刻的钟。检验从同一根状态到同一终点的路径是否长度一致，并研究在根钟值固定为零时的唯一性。[关系式生成与路径复合](../GCT/Generator/Relational.lean)
