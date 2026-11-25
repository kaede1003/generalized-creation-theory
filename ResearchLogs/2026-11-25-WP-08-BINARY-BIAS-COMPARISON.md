# WP-08 不同通道的加权偏置分布比较（GCT-T089）

## 规格

从 `main` 的 `359b800b913900319c292819f5b105042c66c96e` 接续。两个候选模型各有有限隐藏状态域、二值通道和归一化先验，状态域和通道都可以不同。每个模型先抽取并保留一个隐藏状态，再用自己的同一通道作 `m` 次条件独立读取。偏置指给定隐藏状态的条件真值概率。对比的量是每个偏置上的先验总概率。[固定通道内的类质量识别](2026-11-25-WP-08-BINARY-BIAS-IDENTIFICATION.md)

## 定理与边界

`commonBinaryBiases` 取两个通道在各自整个状态域上的偏置并集。`binaryBiasPriorOn` 把一个模型的先验推到该共同偏置域，同一偏置的质量相加，该模型没有的偏置质量为零。共同通道在偏置 `p` 上的真值概率就是 `p`。两个模型的原始读数分布分别等于用其推送先验与共同通道生成的读数分布。[共同偏置域与分解](../GCT/Causality/CommonBinaryBias.lean) · [通用推送引理](../GCT/Causality/BinaryWordPushforward.lean)

`binary_word_return_eq_of_same_common_bias_prior` 证明，加权偏置分布相同时，各个有限读取长度的完整分布都相同。`binary_word_return_eq_iff_common_bias_prior` 给出反向的充分条件，若偏置并集大小 `r ≤ m+1`，共同通道可用 GCT-T087 识别整个推送先验。两种分布相等此时等价。由并集基数不超过两侧基数之和，若每个候选模型都至多有 `d≥1` 个偏置，`2d−1` 次是统一的充分上界。[跨通道比较定理](../GCT/Causality/BinaryBiasComparison.lean)

此界允许通道中有先验质量为零的偏置。比较具体两组先验时，并集计数条件可以保守。结果描述精确分布可区分性，有限样本估计和模型校准误差需要额外分析。

正例的两个通道分别有偏置 `(1/4,1/4,3/4)` 和 `(1/4,1/2,3/4)`，先验权重分别为 `(1/4,1/4,1/2)` 和 `(1/2,0,1/2)`。两个模型各自在偏置 `1/4` 和 `3/4` 上有质量 `1/2`，共同偏置 `1/2` 的质量为零。直接对每个读数序列求和可验证任意长度的分布相等；也已通过共同偏置域的判据验证。[不同通道的正例](../Examples/BinaryBiasComparison.lean)

反例的两个模型各有两个状态，偏置分别为 `1/8,5/8` 和 `3/8,7/8`，权重分别为 `(1/4,3/4)` 和 `(3/4,1/4)`。完整成对分布相同，第一、二阶矩为 `1/2` 和 `19/64`。在共同偏置域的 `1/8` 上，两者的质量分别为 `1/4` 和 `0`。三次都为真的概率分别为 `47/256` 和 `53/256`，从而区分这两个模型。这个例子验证每侧只有两个偏置时，两次读取仍可能不足。[不同偏置集合的反例](../Examples/BinaryBiasComparisonBoundary.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。跨通道主判据的验收文件先因模块缺失而失败，实现后通过。独立复核使用不同状态类型 `Unit` 和 `Fin 2`、端点偏置 `0` 和 `1` 以及一个零质量的附加偏置，核验一次读取足以判定其类分布相等，并推出任意长度的分布相等。另行复核了反例中的一、二阶矩和质量不同的偏置确为 `1/8`。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 189 个文件、188 个模块，依赖审计通过全部 3,309 项本项目声明。跨通道判据、推送分解和直接验证的正例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-bias-comparison-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryBiasComparison Examples.BinaryBiasComparison \
    Examples.BinaryBiasComparisonBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-COMPARISON.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究每个模型至多含 `d` 个偏置时，统一充分上界 `2d−1` 是否对每个正整数 `d` 都能达到。可在 `2d` 个等距偏置上用交错的二项式系数构造两组先验，再按奇偶符号移动到两个不同模型中。
