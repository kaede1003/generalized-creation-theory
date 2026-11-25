# WP-08 识别整个先验所需的最少读取次数（GCT-T087）

## 规格

从 `main` 的 `3d6e26b13abe2da6d6a3d7d87d97414994001147` 接续。先按未知先验抽取一个有限高层状态 `x`，保留该状态，用同一已知二值通道作 `m` 次条件独立读取。记状态数为 `n`，状态 `x` 下读到真的概率为 `b(x)`。识别的对象是整个先验，给定的信息是完整的有序联合分布。[多次读取与矩等价](2026-11-25-WP-08-BINARY-WORD-RETURN.md)

## 定理与边界

`binary_word_return_injective_iff` 证明，从联合读数分布到先验的唯一确定性，等价于 `b` 为单射且 `n ≤ m+1`。对非空状态域，若偏置两两不同，最少读取次数为 `n−1`。单状态域只容许一个先验，零次读取即满足判据。空状态域没有归一化先验，单射条件在此为真空结论。[主定理](../GCT/Causality/BinaryWordIdentification.lean)

充分性使用插值。两个先验若给出相同读数分布，它们的逐状态质量差 `v` 满足从第 `0` 到第 `m` 阶的矩约束。对每个目标状态 `y`，多项式 `∏_{x≠y}(t−b(x))` 的次数至多为 `n−1`，在别的状态偏置上取零，在目标偏置上非零。按质量差加权求和给出 `v(y)` 乘以这个非零值等于零，因此所有质量差均为零。[插值](../GCT/Causality/BinaryMomentInterpolation.lean)

次数下界来自维数。若 `m+1<n`，从 `n` 维实值质量扰动到 `m+1` 个矩的线性映射有非零核。零阶约束令该扰动的总质量为零。把正部和负部分别按总质量归一化，得到两个不同先验，其各阶矩相同，故完整联合分布相同。此下界不要求偏置两两不同。[矩映射的核](../GCT/Causality/BinaryMomentDimension.lean) · [扰动归一化](../GCT/Entropy/SignedDifference.lean)

若两个不同状态共享一个偏置，集中在这两个状态上的点先验各阶矩都相同。三状态反例保留一个偏置不同的第三状态，独立从 GCT-T086 验证了前两个点先验在任意读取长度下返回同一完整分布。[重合偏置反例](../Examples/BinaryWordIdentificationBoundary.lean)

四状态正例的偏置为 `1/8`、`3/8`、`5/8`、`7/8`。三次读取足以识别所有先验。T086 的两组具体先验在两次读取时仍返回同一分布，可直接验证次数下界确实达到。[四状态阈值](../Examples/BinaryWordIdentification.lean)

读取次数指单次联合分布内的序列长度。从有限样本估计该分布的精度，以及偏置接近时的数值稳定性，需要另行分析。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。主判据和零次读取边界的验收文件先因模块缺失而失败，实现后通过。独立复核验证了偏置 `0,1` 恰需一次读取，未排序的偏置 `1,0,1/2` 恰需两次读取，空状态域的单射结论在任意长度下都成立。确定性两状态通道的零次读取反例也直接由 GCT-T086 验证。下列命令重跑目标模块、全库构建与依赖审计。

全库构建通过。源码规则检查覆盖 179 个文件、178 个模块，依赖审计通过全部 3,185 项本项目声明。主判据、插值、维数下界和重合偏置见证的依赖仅含允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-identification-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryWordIdentification Examples.BinaryWordIdentification \
    Examples.BinaryWordIdentificationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-WORD-IDENTIFICATION.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，验证偏置可以重合时读取可识别的是哪些偏置类的总质量，并检验识别所有此类质量的读取次数是否只取决于不同偏置的个数。
