# WP-04 单根可达模型的逐边加一钟（GCT-T082）

## 规格

从 `main` 的 `01415536230a3dc80a60685676d458c29424437d` 接续。给定状态类型、动作类型、按动作标记的转移关系及一个根状态。假定每个状态都可由某个有限动作词从根到达。空词给出从根到自身的零步路径。求一个全局自然数钟，根读数固定为零，每条允许边的后态读数恰比前态读数大一。状态和动作类型可无限。[关系式生成及复合](../GCT/Generator/Relational.lean) · [严格钟前项](2026-11-25-WP-04-CAUSAL-CLOCK.md)

## 定理与见证

`unit_causal_clock_reaches_length` 沿动作词归纳，证明任一逐边加一钟的终点读数等于起点读数加路径长度。因此，根归零时，同一终点的任意路径都必须同长。

`exists_unique_rooted_unit_causal_clock_iff` 证明逆向也成立。每个状态取一条实际从根到达的路径，将长度赋为钟值。同终点长度一致使取值由状态唯一确定。空路径使根钟值为零。任取允许边，把该边追加到到达它起点的根路径，得到到达后态的路径，长度恰增加一。任一符合要求的钟都给同一状态赋为根路径长度，故整个钟唯一。[充要判据及路径长度定理](../GCT/Time/UnitCausalClock.lean)

四状态菱形以底为根。两个中间状态经不同分支到达，顶部沿任一分支均需两步。唯一逐边加一钟按底、左、右、顶取值 `0, 1, 1, 2`。自然数后继链也满足判据，从零到 `n` 的路径可取 `n` 个单位动作，唯一钟为恒等函数。[有限菱形与无限后继链](../Examples/UnitCausalClock.lean)

带捷径的三状态无环图由根 `0` 可达全部状态。终点 `2` 一条路径走一步，另一条走两步，因此逐边加一条件相互冲突。[同根不同长度反例](../Examples/UnitCausalClockBoundary.lean)

删去根覆盖后，长度一致只能约束根可达的部分。在二状态模型中，根无出边，另一状态有自环。根路径同长，自环仍使全局逐边加一钟无法存在。若两个状态均无边，根值固定为零后，另一状态还可取 `0` 或 `1`，全局钟无法唯一确定。独立 Lean 检查还核对了一条从不可达状态指向根的边。该模型无环，边的前态自然数钟值仍无法比根值零小一。[覆盖条件的边界](../Examples/UnitCausalClockBoundary.lean)

该判据依赖计数单位为一次给定的允许转移。在根路径可比较的域内，它给出离散钟值。联系现实计时需另行规定测量与标定。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。有限路径与唯一钟的验收声明先因模块缺失而失败，实现后通过。独立复核在实际核心上重新证明了无限自然数后继链的唯一性，检查了根覆盖在追加边时的用途，并核对了失去覆盖后的两类反例。专项依赖审计分别覆盖正例的 153 项声明及定理和反例字节一致副本中的 110 项声明。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-unit-causal-clock-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Time.UnitCausalClock Examples.UnitCausalClock \
    Examples.UnitCausalClockBoundary Examples.CausalClock Examples.CausalClockBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 158 个 Lean 文件和 157 个模块，2,973 项项目声明通过依赖审计。路径长度定理只依赖 `propext`，唯一性判据的依赖在 `propext`、`Classical.choice` 与 `Quot.sound` 范围内。本地验收累计 72 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三个历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-04-UNIT-CAUSAL-CLOCK.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-04，研究到达各状态的路径长度分别有界时，最长路径长度能否定义逐点最小的严格自然数钟。用四状态菱形比较最长路径长度和严格前驱数，并检查无限无环、到某终点的有限路径长度无上界的反例。
