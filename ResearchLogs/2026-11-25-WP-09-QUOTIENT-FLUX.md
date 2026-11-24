# WP-09 联合通量商转移与公开停止重放（GCT-T070）

## 规格

从 `main` 的 `7800eab433232278370648cf1c2584eeaa294d1e` 接续。给定有限源状态、非负归一化转移、状态划分，以及每个实际动作与前态、后继所带的通量标签。一次商转移共同给出后继类和通量。精确性要求商核对每个这样的联合结果赋予的概率，都等于原状态下能产生这个结果的概率和。

恰在划分满足一步联合通量相容时，具有上述全部联合结果质量的商核存在且唯一。构造每个动作的有限候选集合时，汇集所有原状态对可能赋予的后继类与标签。这个集合可以包含概率为零的候选对，集合外的质量为零另有证明。商核构造允许无限动作和无限标签类型，只要求商类与通量可判等。

## 定理与见证

`flux_probability_stable_iff_exists_unique_quotient_flux_kernel` 把精确商核的存在性和唯一性等价地归结为相容性。先按原状态的一步结果分组求和，得到在有限候选集上非负且归一的转移行。相容性使同类原状态的行逐项相同，因而可在商上定义该行。逆向由任何精确候选核在同一商类只能给出同一行得到。分组求和证明也供原公开停止定理复用。[精确商核](../GCT/Branching/QuotientFlux.lean) · [观测概率分组](../GCT/Branching/ObservationLaw.lean)

`expected_at_quotient_flux_stop_eq` 对有限步数上限归纳。继续时，先按共同的公开策略选择动作，再按后继类和通量的联合核分组。组内共享下一读数、公开记录和累计值，停止时直接应用终点函数。商模型与原模型使用相同的公开策略、停止规则、初始记录和累计值。公开读数可取商类本身或商类的任意函数，通量按时间顺序相加。重放要求动作有限以及通量有零和加法。当公开读数为商类且从零累计开始时，存在能对所有有界公开规则重放终点联合概率的商核，也等价于相容性。[停止重放定理](../GCT/Branching/QuotientFlux.lean)

四状态模型均匀抽取两个布尔位，以第一位为读数，以隐藏位是否发生改变作为通量。到达读数为真的后继类且通量为零、到达同一类且通量为一，这两个联合事件的概率各为 `1/4`。给这条商边只赋一个确定通量会遗漏一个事件。首次通量为零时停止，至多两步时，终点读数为真且累计通量为二的概率是 `1/8`，从对应原状态和商类计算一致。[正例与确定标记反例](../Examples/QuotientFlux.lean)

在 T067 的隐藏位决定通量配对的模型中，只保留第一位的划分失去联合相容。不存在商核能对所有公开有界规则重放原模型的联合结果。该边界使用原读数的合并类，保留更多状态信息仍可重新检查相容性。[重放失败见证](../Examples/QuotientFlux.lean) · [原联合投影对照](2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因精确商核模块缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-quotient-flux-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.QuotientFlux Examples.QuotientFlux \
    Examples.StoppedFluxProjection Examples.FluxProbabilityDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 119 个 Lean 文件和 118 个模块，2,240 项项目声明通过基础依赖审计。精确商核的存在唯一性、停止重放定理以及重放失败反例均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 60 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核验证了一条零权重的边可以让通量标签进入某个原转移行的候选集合，而其商概率仍为零。又用带符号整数通量检查了初始累计值 `5` 的重放。执行通量为 `−2` 的一步后停止，累计值为 `3`。给定已触发停止的公开历史，立即返回累计值 `5`。修正后的核心与见证单独通过了 265 项声明的依赖审计。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-09，核对两级相容商的复合与直接做商何时给出相同的联合转移和停止结果。
