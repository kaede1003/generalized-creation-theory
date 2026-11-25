# WP-08 最少读取时的间隔放大指数下界（GCT-T094）

## 规格

从 `main` 的 `e8fd4f711d75034659c027bd55d5856b71453df1` 接续。每次比较都固定同一个已知通道，按两个不同先验抽取并保留隐藏状态，再用该通道作条件独立读取。令偏置类数为 `d=n+1≥2`，读取长度恰为 `n`。把最小偏置间隔 `γ` 作为参数，检验总变差到类质量误差的统一放大系数需要怎样依赖 `γ`。[T093 间隔上界](2026-11-25-WP-08-BINARY-BIAS-GAP-STABILITY.md)

## 总变差恒等式与下界

对一条长度 `n` 的二值读数序列，给定偏置 `p` 时的概率是 `p` 和 `1−p` 的 `n` 个因子之积。`binary_word_mass_eq_sum_powers_with_top_abs_one` 证明其次数恰为 `n`，最高阶系数的绝对值为 `1`。两先验的低阶矩若都相等，每个序列的有符号概率差仅剩最高阶矩差乘以该系数。共有 `2^n` 个序列，因而 `binary_word_total_variation_eq_top_moment_of_lower_eq` 得出总变差恰为 `(2^n/2)|Mₙ−M'ₙ|`。零次读取也纳入等式。[最高阶系数](../GCT/Causality/BinaryWordTopCoefficient.lean) · [总变差恒等式](../GCT/Causality/BinaryWordMomentTotalVariation.lean)

在 `0<γ`、`nγ≤1` 时，取共同校准偏置 `0,γ,…,nγ`。这些偏置彼此不同，相邻两点的距离为 `γ`，偏置类数恰是 `n+1`。令 `vᵢ=(−1)^i choose(n,i)`，两个先验取质量 `(|vᵢ|+vᵢ)/2^n` 和 `(|vᵢ|−vᵢ)/2^n`。交错和的零阶恒等式和绝对权重和 `2^n` 保证两组质量都归一。交错和也使所有低于 `n` 阶的偏置矩相同。偏置 `0` 的类质量误差恒为 `2/2^n`。[先验构造](../GCT/Causality/ScaledGridBinaryPriors.lean) · [等距通道](../GCT/Causality/BinaryBiasGapSharpness.lean)

最高阶矩都落在 `[0,(nγ)^n]`，故 `n` 次读取的总变差至多为 `(2n)^n γ^n`。`no_smaller_inverse_bias_gap_power` 证明，对每个非负整数 `p<n` 和固定系数 `C≥0`，可选一个足够小的合法间隔，使 `C γ^(−p)` 乘以该总变差严格小于实际类质量误差。结合 T093 的上界，`n=d−1` 是在最少读取长度下可统一使用的最小整数指数。定理允许系数依赖固定的 `d`。最优常数和更多读取时的误差控制仍待研究。[读数总变差界与反例族](../GCT/Causality/BinaryBiasGapSharpness.lean)

独立三偏置对照用 `0,γ,2γ`（`0<γ≤1/2`），比较两端点等权先验与集中在中间的先验。两者一阶矩相同，二阶矩相差 `γ²`。直接核对四个有序成对读数，得到总变差 `2γ²`、端点类质量差 `1/2`。在 `γ=1/4` 时总变差为 `1/8`，误差与总变差之比为 `4`。[三偏置对照](../Examples/BinaryBiasGapSharpness.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。指数下界的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖两偏置下常数系数失败、三偏置下一次幂系数失败、系数 `C=0` 的边界及零次读取的总变差恒等式。另在 T086 的四状态对照中核验了三次读取的总变差 `3/32`。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 215 个文件、214 个模块，依赖审计通过全部 3,521 项本项目声明。最高阶系数、总变差恒等式、等距先验和指数下界仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-bias-gap-sharpness-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryBiasGapSharpness Examples.BinaryBiasGapSharpness
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-SHARPNESS.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究两个通道的状态可以逐一对齐时，已知逐状态偏置校准误差如何传播到完整读数分布。可从逐位替换二值核并控制总变差入手。
