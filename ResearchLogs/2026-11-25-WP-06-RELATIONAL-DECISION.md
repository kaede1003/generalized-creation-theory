# WP-06 有限关系判定器（GCT-T054）

## 判定范围

本轮从 `main` 的 `b417033ba72ddb9fb464ec56fa9e265e1b63fce2` 接续。给定完整的源态表和动作表、布尔转移函数、可判等的读数以及两个待比较的源态，第零轮检查两原读数相等。下一轮还逐个检查动作和后继，要求从任一起点出发的每条边，都可从另一起点找到同动作的边，使一对后继通过上一轮检查。

- [`check_relational_round_correct`](../GCT/Hierarchy/RelationalDecision.lean) 证明上述布尔检查在任意给定轮数上与关系迭代等价。状态覆盖既用于枚举需要匹配的后继，也用于枚举可供匹配的后继。
- [`check_branching_equivalence_correct`](../GCT/Hierarchy/RelationalDecision.lean) 证明默认结果为真，当且仅当两个源态属于保留原读出且逐步相容的最粗分区，也就是原读出的最小相容细化。存在待比较的源态便至少有一个初始读数类。若实际状态数为 `n`，初始读数类数为 `c`，表长为 `m`，则 `n ≤ m`、`1 ≤ c`，从而 `n-c ≤ m-1`。因此程序取表长减一作为轮数，无需求状态去重或枚举读数类。动作表与状态表可含重复项。空动作表在动作类型为空时符合覆盖条件，空源域不存在待比较的输入。
- [四状态模型](../Examples/RelationalDecision.lean) 的原读数恒定，转移存在性由启用位决定。完整判定在全部 16 对输入上恰等价于启用位相同。同样启用的两个不同源态仍合并。有死锁差异的输入在深度零或漏掉唯一动作时误合并。另取只允许转向一个启用状态的转移表，保留两个被查询的起点和完整动作表，只移除关键后继。在同一轮数下，完整状态表能区分，删减的状态表误合并。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。接口先以最小布尔检查声明验证定义缺失时的构建失败。实现复用完整列表的基数界和有限关系迭代定理。定向及全库构建通过。词面检查覆盖 85 个 Lean 文件和 84 个模块，1216 项项目声明通过依赖审计。逐轮正确性只依赖 `propext` 与 `Quot.sound`，最终判据还依赖 `Classical.choice`。工具链、依赖锁定、项目构建和 CI 配置核对通过。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.RelationalDecision Examples.RelationalDecision \
    Examples.FiniteDistinguisher Examples.RelationalRounds
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  lake env lean --stdin -DwarningAsError=true <<'LEAN'
import Examples.RelationalDecision
open GCT.Hierarchy GCT.Examples.RelationalDecision

def restrictedEdge (action : Unit) (start finish : State) := edge action start finish && finish.2

#eval checkBranchingEquivalence actions states edge observe (false, false) (true, false)
#eval checkBranchingEquivalence actions states edge observe (true, false) (true, true)
#eval checkRelationalRound actions states edge observe 0 (false, false) (true, false)
#eval checkRelationalRound actions [(false, false), (true, false)] restrictedEdge observe
  (states.length - 1) (false, false) (true, false)
#eval checkRelationalRound actions states restrictedEdge observe
  (states.length - 1) (false, false) (true, false)
#eval checkBranchingEquivalence [] states edge observe (false, false) (true, false)
LEAN
  git diff --check
)
```

执行输出依次为 `false`、`true`、`true`、`true`、`false`、`true`。独立审查分别核验双向匹配、完整枚举的量词与表长上界。对照还验证了重排或重复完整表不影响判定，以及保留两个查询状态仍可能因缺后继而误判。在[原七状态反例](../Examples/RelationalRefinement.lean)中，独立复算将布尔边表逐点对照既有关系，两个起点在第 0 至 3 轮的结果依次为 `true`、`true`、`false`、`false`，默认判定为 `false`。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RELATIONAL-DECISION.md` 定位。

若历史原包仍缺，接续 WP-11，从最新主线隔离复现，把确定动作与关系动作的可执行判据连同正反例纳入综合验收。
