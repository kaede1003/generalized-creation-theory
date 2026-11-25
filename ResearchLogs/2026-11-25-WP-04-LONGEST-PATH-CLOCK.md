# WP-04 最长路径与最小严格自然数钟（GCT-T083）

## 规格

从 `main` 的 `5e8d27b2020c62f5434ba11746ca5b87febe15f3` 接续。给定任意状态和动作类型，以及按动作标记的允许转移关系。全局自然数钟须沿每条允许边严格递增。对一个终点，考虑从任意起点到该终点的所有有限路径。路径长度为所执行动作数。终点到自身的空路径使每个状态至少有长度零。[严格钟接口](../GCT/Time/CausalClock.lean) · [有限路径定义](../GCT/Generator/Relational.lean)

## 定理与见证

`strict_causal_clock_bounds_reaches` 沿路径归纳。设一条路径从 `x` 到 `y`，长度为 `n`。任意严格自然数钟 `c` 都满足 `c(x) + n ≤ c(y)`。因此到达 `y` 的所有路径长度都以 `c(y)` 为上界。

若每个终点的长度集合分别有自然数上界，`longestPathClock` 以 `Nat.findGreatest` 在该终点的上界内找最大可实现长度。空路径保证取到的长度有实际见证。将一条最长路径再沿允许边延长一步，得到后态钟值至少为前态钟值加一。对任意另一个严格钟，把上段的不等式应用于最长路径，即得到最长路径钟逐点不超过该钟。`exists_strict_causal_clock_iff_incoming_paths_bounded` 汇总两向条件。`longest_path_clock_attained`、`longest_path_clock_strict` 和 `longest_path_clock_le` 给出最长路径钟的取到性、严格性和逐点最小性。[Lean 定理](../GCT/Time/LongestPathClock.lean)

四状态菱形的最长路径钟按底、左、右、顶为 `0, 1, 1, 2`。顶点有三个严格前驱，前驱数钟取 `3`。同一个模型可直接比较这两种钟值。独立 Lean 核对还用自然数后继链验证了按终点有界：到达状态 `n` 的路径长度均由 `n` 控制，整个图的钟值可无统一上界。[菱形正例](../Examples/LongestPathClock.lean) · [自然数后继链模型](../Examples/UnitCausalClock.lean)

反例由许多长度有限、彼此独立的分支组成，所有分支终点汇入同一个顶点。编号为 `m` 的分支有层号 `0` 到 `m`，每步降低层号，零层再走一步到共同顶点。沿任意边到顶点的剩余步数严格下降，因此无回返路径。对任意正整数 `n`，可从编号 `n−1` 的分支顶端走恰好 `n` 步到共同顶点。该顶点的路径长度无界，无法赋予有限严格自然数钟值。[有限分支汇入同一顶点的反例](../Examples/LongestPathClockBoundary.lean)

按终点有界的判据允许无限状态与动作以及多个起点。它给出严格增长的离散钟。若要每条边具有固定增量，还需额外的路径一致性条件。[单根固定步长判据](2026-11-25-WP-04-UNIT-CAUSAL-CLOCK.md)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。严格钟存在与逐点最小性的验收声明先因模块缺失而失败，实现后通过。独立复核重新验证了路径长度不等式、实际最大长度、沿边严格性和逐点最小性。专项依赖审计覆盖了正例的 181 项声明，以及定理和反例字节一致副本的 105 项声明。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-longest-path-clock-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Time.LongestPathClock Examples.LongestPathClock \
    Examples.LongestPathClockBoundary Examples.CausalClock Examples.UnitCausalClock
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 161 个 Lean 文件和 160 个模块，3,019 项项目声明通过依赖审计。存在性判据、最长长度取到性、严格性、逐点最小性与反例的依赖均在 `propext`、`Classical.choice` 和 `Quot.sound` 范围内。本地验收累计 73 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-04-LONGEST-PATH-CLOCK.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-11，隔离重建包含 GCT-T083 的主干。复查 GCT-T077 至 GCT-T083 的有限回传与因果钟证据，并更新基础报告的复现基准。
