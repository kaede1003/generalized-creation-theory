# WP-09 概率相容细化与稳定轮数（GCT-T058）

## 规格与验收

从本地和远端 `main` 的 `7b5c8471bc6aebaf4dad9d4b5bbdf2f55489c6bb` 接续。给定有限状态类型、任意动作与读数类型，以及每个动作和当前状态的归一化转移分布。一个分区与转移相容，指同类状态在同一动作下流入每一类的总概率相同。

- 第零轮按原读数分组。后一轮保留原读数相等，并比较每个动作进入上一轮各类的概率。这一过程只细分。将细类的概率加总得到粗类概率，因此细类概率相同保证粗类概率相同。
- 若状态数为 `n`，初始读数类数为 `c`，至迟在第 `n-c` 轮达到保留原读出的最粗相容分区。每个严格细化都会增加类数。任一相容细化蕴含各轮等价，因而在稳定后也蕴含所得分区的等价。
- 正例沿用保持隐藏位、每步公平抽取可见位的四状态模型。按可见位分组已足以承载读数转移。
- 七状态对照中，一个根等概率进入两个同读数中间态，它们分别确定地到达两种终点。另一个根确定地进入第三个同读数中间态，再等概率到达两种终点。两终点各自吸收。两根的所有有限原读数轨迹概率相同，逐步相容细化仍应在第二轮区分它们。

## 定理与前提对照

[`probability_round_coarsest_stable`](../GCT/Branching/ProbabilityRefinement.lean) 使用分区商之间的降级映射。一个粗类的质量是其所有细类质量之和，由此得到后继分区算子的单调性。相邻两轮相同后，继续迭代保持该分区。定理复用有限分区停止论证，并以归纳证明任何保留原读出的相容分区都细化每一轮。状态类型有限，动作和读数类型无需另加有限性。

[正反例](../Examples/ProbabilityRefinement.lean) 中的公平模型复用一步读数概率相等的结果。原读数分区已相容，因而最粗相容细化就是原读数分区。隐藏位保持且可不同。

七状态模型的三个中间态初始同类。它们去同一终点的概率分别为 `1`、`0`、`1/2`，所以第一轮已能区分这些中间态。两个根在第一轮都将全部质量送入原来的中间类，第二轮去第一个中间态所属细类的概率分别为 `1/2` 和 `0`。第三个中间态对任意尾部轨迹的概率恰是前两个的平均值，两根因而对任意有限原读数轨迹给出相同概率。`stable_refinements_separate_roots` 进一步证明，保留原读数的任何相容分区都必须将这两个根分开。

## 复现

Lean 固定为 `4.19.0`（`6caaee842e94`），Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认验收声明因概率细化接口缺失而编译失败，随后复编同一接口。早期示例审计在枚举类型及其编译产物中发现了 `lcProof` 与 `lcUnreachable`。示例改用标准类型 `Fin 7` 和逐行边权，有限读数用于内核化简。重写后用 Lean 逐项核对 49 个转移概率，与预定概率表全部一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-probability-refine-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.ProbabilityRefinement Examples.ProbabilityRefinement \
    Examples.ProbabilisticProjection Examples.RelationalRounds
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 94 个 Lean 文件和 93 个模块，1,430 项项目声明通过依赖审计。主定理只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。工具链、锁定依赖、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了粗类概率加总、细化方向、停止阈值和七状态模型的混合关系。额外用 Lean 核对了常值读数在归一化转移下已相容，以及空动作类型时任一分区均满足转移相容。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-PROBABILITY-REFINEMENT.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得原包，恢复 WP-00。否则接续 WP-09，验证显式编号的有限状态和动作上的精确有理数判定器，与实数概率细化逐轮对照。
