# WP-09 精确有理数联合通量判定器（GCT-T069）

## 规格

从 `main` 的 `06f1c4d5519c15b8a25dabde407119aaec23d304` 接续。状态和动作由完整的 `Fin` 索引给出。输入包括有理数转移权重、可判等的读数与按动作、前态、后继指定的可判等通量标签。正确性要求每行权重非负且归一。执行时可以直接比较表项，其充足性依赖上述输入前提。

联合通量判定使用 `List.finRange` 遍历完整状态与动作。每轮缓存前一轮的状态对关系，按动作比较进入每个后继类且带各通量标签的精确有理概率和。候选标签由比较的两行通过有限后继枚举自动给出。标签重复只会重复同一项检查，两行都没有出现的标签的概率均为零。因此标签类型可以无限，这一步判定只用标签相等性。

## 定理与见证

`check_flux_probability_round_correct` 证明对应的实数转移模型与可执行判定器在任意给定轮数上同值。证明对轮数归纳，依据上轮布尔表刻画求和筛选条件，并通过有理数到实数的保和单射化约精确比较。对于存在查询状态的模型，初始读数类数至少为一。因此 `check_flux_probability_equivalence_correct` 结合 T068，证明 `n−1` 的默认深度足以判定最粗相容划分。[判定器与正确性定理](../GCT/Branching/FluxProbabilityDecision.lean)

两种概率判定器共用逐轮缓存和有理数筛选求和的证明。同一状态对的最终判定可以用 T068 的商类与停止结果定理解释，后者另有关于通量累加的条件。[共用判定模块](../GCT/Branching/ProbabilityTable.lean) · [T059 无通量判定器](../GCT/Branching/ProbabilityDecision.lean) · [T068 商类与停止结果](2026-11-25-WP-09-FLUX-PROBABILITY-REFINEMENT.md)

三状态倒数模型的状态 `1` 和 `2` 在第零、第一、第二轮依次返回 `[true, true, false]`。Lean 还核对有理数转移权重逐项等于 T068 模型的对应实数权重。[运行见证](../Examples/FluxProbabilityDecision.lean)

四状态模型的目标状态分别给出联合结果 `(false,0)`、`(false,1)`、`(true,0)`、`(true,1)`。第一行均匀，第二行在两个对角结果各加 `10⁻²⁰`，另两个结果各减 `10⁻²⁰`。每个联合结果仍有正概率，原读数为真和通量为一的概率均为 `1/2`。联合结果 `(true,1)` 的概率相差恰好 `10⁻²⁰`。忽略通量的判定器合并起点 `0` 和 `1`，联合判定器在第一轮分开它们，并合并确实联合等价的起点 `2` 和 `3`。两套模型的权重行均通过非负和归一化证明。[运行见证](../Examples/FluxProbabilityDecision.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因新接口缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-flux-decision-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.FluxProbabilityDecision \
    Examples.FluxProbabilityDecision Examples.ProbabilityDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 117 个 Lean 文件和 116 个模块，2,161 项项目声明通过基础依赖审计。两个判定正确性定理和近差联合概率的定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 59 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

定向构建运行新例中的九项 `#guard`，包含无通量与联合判定的对照。另用 `#eval` 得到倒数的逐轮结果 `[true, true, false]`，以及近差例中无通量合并、联合分开、同类合并的 `(true, false, true)`。

独立复核检查标签覆盖、逐轮缓存和有理数到实数的比较证明，重跑了原无通量判定用例。另验证有符号标签的判定、两行都未出现的标签的零质量、零动作模型，以及四状态例在恒定标签时各轮与无通量判定的一致性。新旧判定用例及依赖的独立审计覆盖 604 项声明。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-DECISION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-11，隔离复验最新已推送基准，核对新增定理、构建、依赖审计及四种判定器。
