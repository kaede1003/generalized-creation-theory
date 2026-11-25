# WP-08 多个前缀矩的同时误差保证（GCT-T098）

## 规格

从 `main` 的 `4c22fb6c93338fc1d4c113c3de043932048b2c52` 接续。固定有限隐藏状态、先验和二值通道。每条长度 `m` 的读数序列重新抽取一个状态，在该条序列内保留状态并条件独立读取。`N>0` 条完整序列独立同分布。用同一批样本计算前 `k` 位全真的频率 `M̂ₖ`，估计真实偏置矩 `Mₖ`。对 `K≤m` 和 `τ>0`，目标事件是第 `1` 至第 `K` 阶均满足 `|M̂ₖ−Mₖ|≤τ`。[独立样本与方差](2026-11-25-WP-08-BINARY-PREFIX-MOMENT-SAMPLING.md)

## 定理与边界

`predicateProbability` 以有限载体上满足谓词的概率质量之和表示事件概率。有限 Chebyshev 不等式以任意中心 `a` 和正容许量 `τ` 为参数。在事件 `|X−a|>τ` 上，平方误差至少为 `τ²`；事件外仍有非负平方误差。由此将该事件概率界定为中心平方误差的期望除以 `τ²`。[有限事件](../GCT/Entropy/PredicateProbability.lean) · [Chebyshev 不等式](../GCT/Entropy/FiniteChebyshev.lean)

`predicate_probability_binary_prefix_moment_error_le` 代入 T097 的 `1/(4N)` 方差上界，得到每个阶数的失败概率至多 `1/(4Nτ²)`。有限并集界逐点比较任一失败的指示量和各失败指示量之和。对各阶失败事件取并集，再取补事件，`predicate_probability_all_binary_prefix_moments_within_ge` 给出同时成功概率至少 `1−K/(4Nτ²)`。同一批样本内不同阶数的频率可以相关，合并失败事件无需它们独立。零阶矩由归一化固定为一，正样本数下空前缀频率恒为一，因此只计入第 `1` 至第 `K` 阶。[单阶与同时界](../GCT/Causality/BinaryPrefixMomentConfidence.lean)

数值正例复用偏置 `1/4,3/4` 的等权先验。取 `m=K=2`、`N=64` 和 `τ=1/4`，两个矩估计同时满足容许量的概率至少为 `7/8`。这个推论用定理和实数算术核验，无需枚举样本全集。另证 `K=0` 时没有需要检查的阶数，事件概率恰为一。[数值和空事件索引](../Examples/BinaryPrefixMomentConfidence.lean)

反例复用 T097 的公平确定性隐藏状态。取 `m=K=1`、`N=16`、`τ=1/4`。若每份样本都保留同一个抽得的状态，所有读数要么都真要么都假，频率必为零或一，距离目标 `1/2` 都是 `1/2`。成功概率恰为零，而相同边缘、跨样本独立的版本至少有 `3/4` 的保证。[共享状态反例](../Examples/BinaryPrefixMomentConfidenceBoundary.lean)

该概率保证针对上述独立抽样模型和给定容许量。它适用于实际重复抽取完整序列的设计。要将这些矩直接转成各偏置类质量估计，还需给出相应重建和误差传播。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。单阶和同时误差界的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖三个前缀阶数在 `N=48`、`τ=1/4` 时至少 `3/4` 的保证，以及空事件族、重合失败事件和误差恰等于容许量的严格尾部边界。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 234 个文件、233 个模块，依赖审计通过全部 3,738 项本项目声明。有限并集界、Chebyshev 不等式、同时误差界和依赖抽样对照均只使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-prefix-moment-confidence-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryPrefixMomentConfidence Examples.BinaryPrefixMomentConfidence \
    Examples.BinaryPrefixMomentConfidenceBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean LEAN_POLICY.md \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

开始本轮时的资料目录检查未找到历史原包。随后用户上传的外层 ZIP 和内嵌版本匹配 LEG-01 至 LEG-03 的登记摘要。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-CONFIDENCE.md` 定位本轮提交。[本轮档案恢复](2026-11-25-WP-00-ARCHIVE-RECOVERY.md)

## 接续

原包恢复后接续 WP-00。历史复核的断点之后，研究用拉格朗日多项式将前缀矩的同时误差传播到各偏置类的有限样本质量估计。核验估计总和、可能出现负值的边界，以及非负化步骤的误差和偏差性质。
