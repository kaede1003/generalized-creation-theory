# WP-09 最粗联合通量相容细化（GCT-T068）

## 规格

从 `main` 的 `09dbf080018d4006a3e46d231cc5e80e334aa6b8` 接续。状态集有限。给定每个动作的非负归一化转移、原读数，以及每次实际执行的转移所带的通量标签。动作、原读数和标签的类型可以无限。划分相容是指任意同类起点在每个动作下，对所有「后继类、标签」的联合概率都相同。

从原读数的等值类出发，每轮按上轮的后继类和通量标签汇总转移概率，再用完整汇总结果与原读数划分状态。设状态数为 `n`，初始读数类数为 `c`。至多 `n−c` 轮得到保留原读数的最粗相容划分，继续迭代保持同一划分。任何保留原读数且相容的候选划分都细化该结果。

## 定理与见证

[`classFluxProbability`](../GCT/Branching/FluxProbabilityRefinement.lean) 汇总到指定后继类且携带指定通量标签的概率。证明更新单调时，在固定标签下把多个细类合计为一个粗类。合计只遍历有限的细商类，标签类型本身无需有限。每次严格细分都会增加类数，一旦相邻两轮相同，后续结果不变。使用[通用有限划分迭代定理](../GCT/Hierarchy/FinitePartition.lean) 给出 `n−c` 轮不动点与最粗性的证明。原无标签概率细化 T058 的轮数界和不动点证明也复用该定理。

`flux_probability_stable_iff_joint_readout` 将后继类的联合质量条件等价地改写为 [T067](2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md) 对商类读数的条件。动作有限、通量可从零逐步相加且联合结果可判等时，`flux_probability_stable_iff_stopped_probabilities` 把相容性等价地表为任意共同公开规则下有界停止的「商类读数、累计通量」同分布。商类保留原读数，同一类内的状态仍可不同。

[三状态倒数模型](../Examples/FluxProbabilityRefinement.lean) 只有一个动作，后继是 `2 → 1 → 0 → 0`，原读数恒定。零态的自环标签为 `1`，其余转移标签为 `0`。只看原读数时，唯一一类已经相容。计入通量后，第一轮区分零态和两个正数状态，但状态 `1` 和 `2` 仍同类。第二轮按是否到达上一轮的零态类区分这两个状态。Lean 验证 `n−c = 3−1 = 2`，故该模型实际达到轮数界，一轮不足以给出相容划分。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因新接口缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-flux-refinement-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.FluxProbabilityRefinement Examples.FluxProbabilityRefinement \
    Examples.ProbabilityDecision Examples.ProbabilityRefinement Examples.StoppedFluxProjection
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 114 个 Lean 文件和 113 个模块，2,000 项项目声明通过基础依赖审计。最粗性、停止分布桥接及达到上界的见证均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 58 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核另用 T067 的公平重抽模型验证非离散相容划分。若通量标签就是新可见位，原来的两个读数类已经相容，细化后仍会把隐藏位不同的同读数状态归在同一类，并保持从这些状态开始的有界停止联合结果。另用 Lean 验证，若标签类型为单元素，则新细化的每一轮都与 T058 的对应轮数得到相同划分。独立依赖审计覆盖新见证和两个细化模块的 174 项声明。

用 T067 的终点概率直接计算倒数模型的一步与两步结果。起点 `1` 和 `2` 一步后都以概率一累计通量零。走两步后，累计通量为一的概率分别为一和零，终点原读数仍相同。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-REFINEMENT.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-09，验证精确有理数的联合通量细化判定器，核对后继类与通量标签的联合概率比较和实数模型对应。
