# WP-08 由总变差控制读数矩与偏置类质量（GCT-T092）

## 规格

从 `main` 的 `21c74eab658a2669ebab5f72918e6da2d1734c29` 接续。固定有限隐藏状态域和已知二值通道。比较两个归一化先验生成的完整读数分布，每次先按先验抽取一个隐藏状态，再保留它作 `m` 次条件独立读取。令 `d` 为通道可能出现的不同条件真值概率个数。目标是直接从完整读数分布的总变差控制各阶矩与偏置类总质量的误差。[矩到类质量](2026-11-25-WP-08-BINARY-MOMENT-STABILITY.md)

## 定理与边界

`totalVariation` 定义为有限支持上逐点概率差绝对值之和的一半。若事件内的有符号质量差为 `s`，归一化使补事件的质量差为 `−s`。对两边分别取绝对值并使用三角不等式，就得到任意事件的概率差不超过总变差。[有限总变差](../GCT/Entropy/TotalVariation.lean)

`abs_binary_word_moment_sub_le_total_variation` 选择前 `k` 位都为真的事件。对每个 `k≤m`，其概率正是第 `k` 阶偏置矩，因此矩误差不超过完整分布的总变差。一次读取时，两个可能读数的有符号概率差互为相反数，总变差恰好等于一阶矩差的绝对值。[前缀矩和一次读取等式](../GCT/Causality/BinaryWordTotalVariation.lean)

若 `d≤m+1`，就有足够的前缀控制零阶至第 `d−1` 阶矩。`abs_binary_bias_prior_mass_sub_le_word_total_variation` 代入 GCT-T091，给出每个偏置类的质量误差上界，即总变差乘以该类拉格朗日多项式的绝对系数和。多个状态共享一个偏置时，界适用于它们的合计质量。若所有状态的偏置两两不同，也给出了逐状态的质量误差界。[类质量误差界](../GCT/Causality/BinaryWordStability.lean)

正例采用偏置 `0` 和 `1/2` 的两个状态，两先验分别集中于其中一个状态。一次读取的总变差等于一阶矩误差 `1/2`。目标偏置 `1/2` 的多项式是 `2t`，绝对系数和为 `2`，目标质量误差为 `1`，因此乘积界达到等号。[取等正例](../Examples/BinaryWordStability.lean)

长度不足的反例复用四个不同偏置的两组先验。完整的两次读数分布相同，总变差为零，但共同偏置 `1/8` 的类质量分别为 `1/4` 和 `0`。另一个反例在达到长度阈值时仍保留校准敏感性。对任意 `ε>0`，令同一通道的两个不同偏置足够接近，一次读取的总变差不超过 `ε`，而两点先验有一个偏置类的质量差为一。[长度与校准反例](../Examples/BinaryWordStabilityBoundary.lean)

本界比较已知通道上两个完整模型分布。要用有限样本分布给出概率保证，需要另行控制采样误差。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。逐状态和偏置类误差界的验收文件先因模块缺失而失败，实现后通过。独立复核检查了支持为真子集时的补事件、带有支持外元素的事件、三状态两偏置通道的一次读取及单偏置类的零次读取。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 205 个文件、204 个模块，依赖审计通过全部 3,440 项本项目声明。事件概率界、矩误差界、类质量误差界和正反例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-word-stability-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryWordStability Examples.BinaryWordStability Examples.BinaryWordStabilityBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-WORD-STABILITY.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究各偏置差的绝对值有共同正下界时，如何由间隔直接控制拉格朗日多项式的绝对系数和，并将该界代入完整读数分布的稳定性定理。可用乘以 `t−b` 的系数递推控制分子，每一步至多乘以 `1+|b|`，再用间隔下界控制归一化分母的各个因子。
