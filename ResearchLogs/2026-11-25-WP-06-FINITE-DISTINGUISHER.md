# WP-06 有限区分器与实际响应比较（GCT-T051）

## 规格与验收

本轮本地和远端 `main` 起点为 `bd709dcc39f3f5418b4be7504dc9b3faee0f1f4f`。输入包括一份动作列表、自然数搜索长度及两份可计算响应。读数等性可判定。搜索取一份有界动作词列表，并返回其中首个读数不同的动作词。

- 枚举恰好覆盖长度不超过给定上界、所有动作均在输入列表中的动作词，包括空词。动作列表可为空，重复项只会重复候选。命中的动作词具有相应长度，并确实产生不同读数。
- 返回空结果，当且仅当两份响应对搜索范围内的所有动作词一致。若动作列表覆盖模型的动作类型，合法状态有限且搜索长度至少为状态数减二，则返回空结果当且仅当两份完整响应相等。
- 合法状态列表若覆盖所有合法状态，可直接用其长度减二作为自然数搜索长度。证明利用状态数至多为列表长度。这允许状态列表重复，也无需判定状态等性。
- 布尔对模型用 `false` 表示恒等动作，`true` 表示交换两位，读出第一位。两起点 `(false,false)` 和 `(false,true)` 的空词响应相同，执行交换后读数不同。长度不足或动作列表漏掉交换都会返回空结果。完整动作表并给足长度时返回区分词。

该程序按枚举顺序搜索并可能生成大量候选，结论只保证返回词有效且在给定长度内。作用与读出需要能执行，完备性证明中的有限性和列表覆盖条件需要由具体模型提供。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译返回词的验收声明时因缺少搜索和枚举定义而失败。实现后定向构建通过。全库审计检出状态子类型构造及候选枚举闭包的编译器依赖。证明用模型采用 `noncomputable` 定义，并证明其响应等于可执行的布尔响应。候选列表以显式递归生成，另证其与列表映射及拼接的结果一致。[搜索模块](../GCT/Hierarchy/FiniteDistinguisher.lean) · [运行模型](../Examples/FiniteDistinguisher.lean)

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.FiniteDistinguisher Examples.FiniteDistinguisher
  lake env lean --stdin <<'LEAN'
import Examples.FiniteDistinguisher
open GCT.Hierarchy GCT.Examples.FiniteDistinguisher
#eval findDifference [false, true] 2 (swapResponse (false, false)) (swapResponse (false, true))
#eval findDifference [false, true] 0 (swapResponse (false, false)) (swapResponse (false, true))
#eval findDifference [false] 2 (swapResponse (false, false)) (swapResponse (false, true))
#eval findDifference [false, true] 2 (swapResponse (false, false)) (swapResponse (false, false))
LEAN
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

四项运行对照依次返回 `some [false, true]`、`none`、`none` 和 `none`。其中前两项空结果分别来自长度不足与动作缺失，末项在完整输入下比较同一响应。词面检查覆盖 78 个文件、77 个模块。全库构建与 1035 项声明的依赖审计通过。主要定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。锁文件、CI 配置及空白检查通过。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

独立数学与 Lean 审查核对了动作词枚举、状态列表的基数上界，以及运行模型与形式化模型的全动作词一致性。补充复验了空动作列表仍测试空词、重复动作与状态保留正确性，以及有界搜索可以先返回较长的有效区分词。两位审查代理只读。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-FINITE-DISTINGUISHER.md` 定位。

若历史原包仍缺，接续 WP-06 的关系式最小动态细化，考察终点读数等价与分支结构等价的边界。
