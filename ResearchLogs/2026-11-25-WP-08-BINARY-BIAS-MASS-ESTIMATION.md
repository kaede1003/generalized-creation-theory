# WP-08 有限样本下的偏置类质量估计（GCT-T099）

从 `main` 的 `c8f98d0c3267b25a8cc502db68eb55b83ba9333b` 接续。固定有限二值通道与先验。同条长 `m` 的序列保留同一隐藏状态并在给定状态后独立读取，`N>0` 条完整序列之间独立抽样。把条件真值概率相同的状态合为一类，记已知偏置数为 `d`。保证要求 `m≥d−1`，恢复目标是各类的总质量。[偏置类](../GCT/Causality/BinaryBiasClasses.lean) · [前缀矩的同时误差](2026-11-25-WP-08-BINARY-PREFIX-MOMENT-CONFIDENCE.md)

## 估计与保证

用 `L_j(x)` 表示在第 `j` 个偏置处取一、其余偏置处取零的拉格朗日多项式，记其第 `k` 项系数为 `c_{jk}`。定义 `M̂₀=1`，对已读取的 `k≥1` 用全真前缀频率 `M̂ₖ`。类质量估计为 `∑_{k=0}^{d−1} c_{jk} M̂ₖ`。定义在缺失的阶数补零，满足读取长度前提时公式只使用已观察的阶数。真实类质量等于对真实矩应用同一线性公式。[线性反演](../GCT/Causality/BinaryMomentReconstruction.lean) · [有限样本估计](../GCT/Causality/BinaryBiasMassEstimation.lean)

令 `C_j=∑_{k=1}^{d−1}|c_{jk}|`。当同一批样本的各阶矩误差都不超过 `τ>0` 时，零阶误差消去，逐类质量误差至多 `τC_j`。该矩事件蕴含所有类同时满足各自的界，因此概率至少为 `1−(d−1)/(4Nτ²)`。若偏置类非空，各 `L_j` 之和为一。零阶固定为一遂保证所有线性估计之和恒为一。只有一个偏置时，零次读取就足以精确给出该类的全部质量。[选择多项式之和](../GCT/Causality/BiasSelectorPolynomial.lean) · [同时质量保证](../GCT/Causality/BinaryBiasMassEstimation.lean)

## 模型与反例

偏置 `1/4,3/4` 的等权模型中，两个 `C_j` 都等于 `2`。用 64 条独立的一位序列，取 `τ=1/8`，两类误差同时不超过 `1/4` 的概率至少为 `3/4`。同一模型中，只要每条序列至少一位，整批全真就使经验一阶矩为一，线性估计给出 `−1/2,3/2`。全真样本的概率为 `(((1/4)^m+(3/4)^m)/2)^N`，严格为正。质量总和为一与出现负估计可以同时成立。[数值正例与反例](../Examples/BinaryBiasMassEstimation.lean)

若删去读取长度前提，在同一双偏置模型中取零位序列，定义使用的前两个经验矩固定为 `1,0`。高偏置类估计为 `−1/2`，与真实质量 `1/2` 相差一，任何这样的样本都无法同时满足 `1/4` 的类质量误差界。原有总体识别判据给出更一般的边界：在阈值以下，不同类先验可产生同一完整序列分布，重复抽取这些序列仍会产生相同的样本分布。[长度反例](../Examples/BinaryBiasMassEstimation.lean) · [总体识别阈值](../GCT/Causality/BinaryBiasIdentification.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立审查验证了非空前提、零读取单类的精确恢复、零阶误差消去和事件包含方向。新增的 `Polynomial.Roots` 导入已从锁定 Mathlib 源码编译。全库构建通过，审查了 236 个 Lean 文件和 235 个模块，3,793 项声明的逻辑依赖均符合白名单。审计前后七个相关 Lean 文件摘要一致。以下命令可重跑检查。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-bias-mass-estimation-audit.XXXXXXXX)
  lake --no-cache build GCT.Causality.BinaryBiasMassEstimation Examples.BinaryBiasMassEstimation
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
