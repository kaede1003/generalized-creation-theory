# WP-09 状态与通量标签的同步映射（GCT-T072）

## 规格

从 `main` 的 `76851a82487bf1b6100fc9fcb5ffd57db9d20fb2` 接续。每个动作有有限的候选「后继状态、通量标签」集合，每次联合转移在该集合上给出非负归一化分布。给定状态映射 `π` 和标签映射 `m`，将每个后继结果 `(s,g)` 映到 `(π(s),m(g))`。同一个映射结果的质量相加。状态及通量的类型允许无限。

在粗状态均有细状态原像的范围内，存在唯一的精确粗核，恰当任意两个映入同一粗状态的细状态在每个动作下给出同一映射联合行。这是一步转移的判据，目标联合结果需要可判等，标签映射可任意。给定已经精确对应的两个核，停止重放直接从对应的起点开始。

## 定理与见证

`joint_flux_projection_compatible_iff_exists_unique` 验证粗核的存在性和唯一性。构造复用有限分布推前，汇总标签映射后的整个联合行。粗核可通过选择细状态代表来定义，同一粗类的映射行相同保证代表选择不影响结果。满射保证每个粗状态都受到匹配条件约束。[核的判据](../GCT/Branching/JointFluxProjection.lean)

`expected_at_joint_flux_projection_eq_of_add_on_support` 在精确转移之外检查累计更新。细模型的控制器使用 `π` 给出的公开读数和逐项经 `m` 映射的历史。两边共用策略、停止规则和有限步数上限，起始累计值分别是 `b` 与 `m(b)`。选择包含初始状态及累计值、且在每条所列正概率转移下闭合的条件。只需对该条件内的当前值 `b` 及转移标签 `g` 验证 `m(b+g) = m(b)+m(g)`。归纳时用这个等式匹配续值，零概率项由非负性消去。所有终点函数的期望相同。全局保持加法是充分条件。若两边均从零累计，还需初值满足 `m(0)=0`。[累计重放定理](../GCT/Branching/JointFluxProjection.lean)

两通道正例有两个细状态。在细模型里，一步翻转状态，通量的第一个分量固定为一，第二个分量随出发状态取零或一。合并两个状态并用第一分量作为新通量后，两个出发行相同。取第一分量保持加法。Lean 验证，从零开始走两步，映射后的细累计量与粗累计量均为二。改保留第二分量时，映射仍保持加法，但两个出发行在通量为零的质量上分别为一与零，从而无法合并这两个状态为精确粗核。[双通道见证](../Examples/JointFluxProjection.lean)

单状态反例的每步通量为一，标签映射为平方。该映射保持零，且每一步映射后的转移都精确，仍然只给出通量一。两步后，先累计再平方得到 `4`，逐步平方再累计得到 `2`。因此一步联合概率相同可以与累计读数失配并存。[平方映射反例](../Examples/JointFluxProjection.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因同步映射模块缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-joint-flux-projection-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.JointFluxProjection Examples.JointFluxProjection \
    Examples.QuotientFluxComposition Examples.QuotientFlux Examples.FluxProbabilityDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 123 个 Lean 文件和 122 个模块，2,368 项项目声明通过基础依赖审计。粗核存在唯一性、局部加性重放和平方见证均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 62 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核另用一个在偶数处取一半、在奇数处保持原值的自然数标签映射。候选转移列有通量一和二，通量一的权重为零。从偶数累计值开始，正概率转移保持偶性且满足局部加法律，因而尽管全局加法律不成立，任意共同规则的有界结果仍可重放。独立复核重建了核心和见证的字节一致副本，专项依赖审计覆盖 240 项项目声明。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-JOINT-FLUX-PROJECTION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-07，研究从粗状态与粗通量读数恢复账目残差的条件，以及粗账平衡时哪些细层失衡可以被隐藏。
