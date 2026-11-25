# WP-08 前缀频率的无偏性与方差（GCT-T097）

## 规格

从 `main` 的 `01ddb28be77643dc8ab40f479bb0a5c3023c6c9a` 接续。固定有限状态域、归一化先验和二值通道。每条长度 `m` 的读数序列先抽取一个隐藏状态，再保留该状态作条件独立读取。抽取 `N>0` 条独立同分布的完整序列，每条重新抽取隐藏状态。记 `Mₖ` 为条件真值概率的第 `k` 阶矩，其中 `0≤k≤m`。以样本中前 `k` 位全真的比例估计 `Mₖ`。[完整读数分布与矩](2026-11-25-WP-08-BINARY-WORD-RETURN.md)

## 定理与边界

`independentSamples` 把任意有限总体分布扩为 `N` 条独立样本的乘积分布。单个坐标的期望等于原总体期望；不同坐标的分数乘积期望等于两个总体期望之积。`sampleMean` 对每条样本的分数取算术平均。对 `N>0`，其期望等于总体均值，以此为中心的均方误差等于总体方差除以 `N`。展开中心化分数和的平方后，不同样本的交叉项期望为零。[独立样本](../GCT/Entropy/IndependentSamples.lean) · [样本均值](../GCT/Entropy/SampleMean.lean)

前 `k` 位全真的指示量期望为 `Mₖ`，取值为零或一，平方仍为自身。`expectation_binary_prefix_frequency_eq_moment` 证明前缀频率无偏。`expectation_binary_prefix_frequency_centered_square_eq` 给出精确方差 `Mₖ(1−Mₖ)/N`；另证统一上界 `1/(4N)`。若 `k=0`，前缀条件恒真，频率恒为一且方差为零。[估计量与方差](../GCT/Causality/BinaryPrefixMomentSampling.lean)

正例使用偏置 `1/4`、`3/4` 的等权两状态先验。每条样本读取两次，两位全真的概率为 `5/16`。四条独立完整序列中，两位全真的样本频率期望为 `5/16`，方差为 `55/1024`。[四样本正例](../Examples/BinaryPrefixMomentSampling.lean)

反例先以等概率抽取偏置为 `0` 或 `1` 的单个隐藏状态，然后所有样本共享该状态，取 `k=m=1`。各序列的边缘分布仍等于参考通道混合，但所有序列总是同为全真或同为全假。前缀频率无偏，方差对任意 `N>0` 都为 `1/4`，且 `N≥2` 时严格大于独立抽样的结果。这个例子核验了跨样本独立性的作用。[共享隐藏状态反例](../Examples/BinaryPrefixMomentSamplingBoundary.lean)

方差公式适用于固定前缀长度。对同一批序列形成的多个前缀频率可以相关；同时概率界需要进一步分析。零样本时平均公式没有一般的无偏保证。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。无偏性和方差的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖空前缀的恒等频率一、零长度序列的零方差、公平单样本的方差 `1/4`、取值 `−1,3` 的等权分数的方差 `4/N`，以及零样本时平均公式返回零。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 229 个文件、228 个模块，依赖审计通过全部 3,721 项本项目声明。样本均值、前缀频率的无偏性和方差、共享状态反例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-prefix-moment-sampling-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryPrefixMomentSampling Examples.BinaryPrefixMomentSampling \
    Examples.BinaryPrefixMomentSamplingBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean LEAN_POLICY.md \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-SAMPLING.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究有限样本下各阶偏置矩的同时误差界。可先用 Chebyshev 不等式与有限并集界控制多个前缀频率的联合失败概率，再将矩误差传到目标偏置类的质量。
