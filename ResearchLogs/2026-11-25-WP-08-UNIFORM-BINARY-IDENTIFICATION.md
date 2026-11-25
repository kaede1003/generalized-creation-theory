# WP-08 跨通道比较的统一最少读取次数（GCT-T090）

## 规格

从 `main` 的 `c1267a0d12ba897a264e38d64862fd3f910ae285` 接续。每个模型有有限隐藏状态域、已给出的二值通道和归一化先验。每个模型按自己的先验抽取并保留一个状态，用同一通道作 `m` 次条件独立读取。令 `d` 为每个模型允许的不同偏置个数上界，偏置指给定状态的条件真值概率。要找到统一的最短长度，使任意两个符合上界的模型只要完整分布相同，其加权偏置分布也相同。[跨通道并集判据](2026-11-25-WP-08-BINARY-BIAS-COMPARISON.md)

## 统一阈值

`uniform_binary_bias_identification_iff` 证明，统一比较保证等价于 `2d ≤ m+1`。对 `d≥1`，最小长度是 `2d−1`。充分性来自两个通道的并集至多有 `2d` 个偏置，使用 GCT-T089。统一量词使用 Lean 的 `Type`，充分界也单独证明，允许两侧有限状态类型分别位于任意宇宙。`d=0` 时无合格的归一化模型，比较保证真空成立。[主定理和充分界](../GCT/Causality/UniformBinaryIdentification.lean)

必要性为每个 `d=r+1` 构造模型。令 `N=2r+1`，在 `i/N`（`0≤i≤N`）构成的等距网格上，将偶数索引给第一个模型，奇数索引给第二个模型。每个网格点的未归一化权重为 `N.choose i`。所有权重都为正，两组总和由零阶恒等式相等，从而可以用同一正数归一化。这两个模型各有 `d` 个不同偏置，偏置集合不相交，所以在共同偏置域上的先验不同。[交错模型](../GCT/Causality/InterleavedBinaryMixtures.lean)

对每个 `k<N`，整数节点的 `k` 次幂满足交错二项式和为零。证明使用 `N` 次前向差分，差分每次降低多项式次数。将交错和拆成奇偶两组，缩放网格与权重即得两模型对应阶数的矩相等。共同偏置通道的推送使跨通道矩相等和完整读数分布相等仍等价。因此长度小于 `N` 时读数无法区分这组模型。长度为 `N` 时由充分性可区分，先验不同已由偏置集合不相交验证。[交错和](../GCT/Causality/AlternatingBinomialMoments.lean) · [奇偶拆分](../GCT/Causality/EvenOddBinomialMoments.lean) · [跨通道矩等价](../GCT/Causality/CrossBinaryMoments.lean)

`d=1` 时，两个端点偏置在零次读取时相同，一次读取就区分。`d=3` 时，两个模型的偏置为 `(0,2/5,4/5)` 和 `(1/5,3/5,1)`，权重分别是 `(1,10,5)/16` 和 `(5,10,1)/16`。直到四次读取，完整分布都相同。第五次读取时，全真的概率分别是 `68/625` 和 `139/1250`。[小规模实例](../Examples/UniformBinaryIdentification.lean)

统一阈值描述所有符合偏置个数上界的模型对。具体模型对可以用更短长度区分。实验若只能估计分布或矩，需要另行给出误差界。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。主判据与三偏置实例的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖 `d=0`、`d=1` 与 `d=3` 的统一判据，并另行计算三偏置的第五阶矩与全真概率差 `3/1250`。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 195 个文件、194 个模块，依赖审计通过全部 3,384 项本项目声明。统一判据、交错和、跨通道矩等价、同分布与区分见证仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的八个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-uniform-binary-identification-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.UniformBinaryIdentification Examples.UniformBinaryIdentification
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-UNIFORM-BINARY-IDENTIFICATION.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究已知有限偏置集合上的矩反演稳定性。用拉格朗日多项式把类质量差写成矩差的线性组合，核验绝对系数和给出的误差上界，并对可任意接近的偏置独立构造不稳定例子。
