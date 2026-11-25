# WP-08 同状态下成对二值回传的先验识别（GCT-T085）

## 规格

从 `main` 的 `7a2f5993edcbec70678a3d16da44f72249e1059e` 接续。先从未知先验抽取一个高层状态，再固定该状态，用同一个已知二值通道作两次条件独立读取。令 `b(x)` 为高层状态 `x` 的条件真值概率。目标是从完整的低层成对分布识别先验。主判据限定三个高层状态，矩公式适用于任意有限高层状态。[单次有限回传](2026-11-25-WP-08-FINITE-RETURN.md)

## 定理与见证

`independentBinaryPair` 将两个二值分布相乘。`pairedBinaryChannel` 对给定高层状态的通道行作乘积，再按先验混合这些成对行。由 `paired_binary_return_first_true`，第一位为真的概率为 `E[b]`。由 `paired_binary_return_both_true`，两位同时为真的概率为 `E[b²]`。两次读取共用高层状态决定了这里的二阶矩。[乘积通道与矩公式](../GCT/Causality/BinaryPairReturn.lean)

`paired_binary_return_injective_iff` 证明，三个高层状态的先验可由成对分布唯一确定，恰当三个条件真值概率两两不同。若两组先验产生同一成对分布，令 `d` 为它们的逐项概率差。归一化及两个矩公式给出 `∑d = ∑db = ∑db² = 0`。对任一状态的偏置 `bᵢ`，用另外两个偏置构造多项式 `(b−bⱼ)(b−bₖ)`。将它与概率差相乘并求和，只留下 `dᵢ(bᵢ−bⱼ)(bᵢ−bₖ)`。因偏置两两不同，`dᵢ` 为零。反向如果有相同偏置，相应的状态点分布有相同的完整成对分布。[三状态充要条件](../GCT/Causality/RepeatedBinaryReturn.lean)

三状态正例复用真值概率 `1/4, 1/2, 3/4` 的通道。集中在中间状态的先验与等权混合两个端点的先验都给出同一个单次返回分布，真值概率均为 `1/2`。保留高层状态作两次条件独立读取时，两位同时为真的概率分别为 `1/4` 和 `5/16`。该通道的成对分布可识别整个三状态先验。[正例](../Examples/RepeatedBinaryReturn.lean)

复制第一次的结果时，成对分布是单次分布沿 `b ↦ (b,b)` 的推送。若每次读取前独立重抽高层状态，则成对分布为两个单次低层分布的乘积。中间点先验和端点混合先验在这两种模型中均有同一完整成对分布。另一个反例保留同一高层状态和条件独立读取，让两个状态共用一个偏置，以核对两两不同的必要性。[复制、重抽和重合偏置反例](../Examples/RepeatedBinaryReturnBoundary.lean)

识别判据使用完整成对分布与固定通道。用有限成对样本估计概率，或验证两次操作确实读取同一状态，需要额外的统计和实验前提。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。三状态判据与二阶矩的验收声明先因新模块缺失而失败，实现后通过。独立复核用未排序且含区间端点的真值概率 `1, 0, 1/2` 验证了判据。定理和反例的字节一致副本通过覆盖 196 项声明的专项依赖审计。

全库构建通过。源码规则检查覆盖 169 个文件、168 个模块，依赖审计通过全部 3,104 项本项目声明。三状态判据、两个矩公式及复制和重抽反例仅使用 Lean 允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后核对六个新增或更新的 Lean 源文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-repeated-binary-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryPairReturn GCT.Causality.RepeatedBinaryReturn \
    Examples.RepeatedBinaryReturn Examples.RepeatedBinaryReturnBoundary Examples.FiniteReturnBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-REPEATED-BINARY-RETURN.md` 定位本轮源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-08，对同一个高层状态作任意有限次数的条件独立二值读取，研究完整联合分布与同次数以内的偏置矩如何互相确定。以此准备后续核验有限多个不同偏置的最小识别次数。
