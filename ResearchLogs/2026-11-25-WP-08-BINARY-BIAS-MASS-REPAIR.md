# WP-08 有限样本分布修正的误差与偏差（GCT-T100）

从 `main` 的 `d268c0e52d94371e55f94939ecbf8583432b05fc` 接续。T099 的有限样本线性估计总和为一，部分坐标可能为负。本轮验证将它修正为合法分布后，哪些误差保证仍成立，以及均值何时改变。[线性估计和负质量反例](2026-11-25-WP-08-BINARY-BIAS-MASS-ESTIMATION.md)

## 确定性保证

在有限载体上设有符号权重为 `w`，并满足 `∑wᵢ=1`。记 `x₊=max(x,0)`，`S=∑(wᵢ)₊=1+∑(−wᵢ)₊`。因此 `S≥1`。`clipNormalize` 给出概率分布 `qᵢ=(wᵢ)₊/S`。对于同一载体上的任意真实分布 `p`，修正后的误差满足 `∑|qᵢ−pᵢ|≤∑|wᵢ−pᵢ|/S`。[构造及误差定理](../GCT/Entropy/ClipNormalize.lean)

两组差向量 `w−p` 和 `q−p` 的总和均为零，故总绝对误差各等于正部之和的两倍。逐坐标有 `S(qᵢ−pᵢ)₊=(wᵢ−Spᵢ)₊≤(wᵢ−pᵢ)₊`，求和即得结论。有负权重时 `S>1`，且原误差为正，因此修正后总误差严格减小。对任意 `δ>0`，取 `w=(1+δ,−δ)`、`p=(0,1)`，总误差恰从 `2+2δ` 降为 `2`，达到 `1/S` 的界。[取等实例](../Examples/ClipNormalize.lean)

删除 `∑wᵢ=1` 时，`w=(1/2,1)` 和 `p=(0,1)` 的原误差为 `1/2`，修正后为 `2/3`。此时 `S=3/2`，修正误差也超过原误差除以 `S` 所得的 `1/3`。[去前提反例](../Examples/ClipNormalize.lean)

总误差可以缩小而某一类误差增加。取 `w=(−1/2,1/2,1)`、`p=(0,1/2,1/2)`，第二个坐标的误差由零增至 `1/6`。[坐标误差反例](../Examples/ClipNormalize.lean)

## 有限样本保证与偏差

在 T099 的固定校准模型中，记已知偏置数为 `d`。每条序列至少读取 `d−1` 位，同一序列在给定抽得的状态后独立读取，`N>0` 条完整序列独立同分布。记 `C_j` 为第 `j` 类选择多项式的非恒定系数绝对值之和。对 `τ>0`，T099 的同一个事件保证修正分布与真实类先验的总变差至多 `τ∑C_j/(2S)`，其概率至少为 `1−(d−1)/(4Nτ²)`。分母的 `S` 可由该批样本直接计算。同一上界还限制任意一组偏置类总质量的误差。等权双偏置实例中，64 条一位序列使总变差不超过 `1/(4S)` 的概率至少为 `3/4`。[总变差定理](../GCT/Causality/BinaryBiasMassRepair.lean) · [有限事件误差](../GCT/Entropy/TotalVariation.lean) · [数值实例](../Examples/BinaryBiasMassRepair.lean)

偏差对照使用偏置 `1/4,3/4`，高偏置类真实质量 `1/4`。一个真读数出现的概率为 `3/8`。高偏置类未修正的估计在真、假读数时分别为 `3/2`、`−1/2`，均值为 `1/4`。截零归一化后对应值为 `1`、`0`，均值为 `3/8`，偏差为 `+1/8`。同一模型中两个原始类估计均无偏。总误差缩小和修正后有偏可以同时成立。[期望与偏差反例](../Examples/BinaryBiasMassRepair.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立检查核对了有负权重时的严格改进、同一事件上的任意类集合误差、去掉总和为一的前提及偏差对照。首次全库审计在一位样本的等价构造中发现 Lean 编译器产生的运行时辅助项。该等价只用于期望求和证明，改作非计算定义后按原规则重跑审计。

全库构建通过。源码规则检查覆盖 240 个 Lean 文件及 239 个模块，3,856 项项目声明通过基础依赖审计。审计前后七个相关 Lean 文件的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-bias-mass-repair-audit.XXXXXXXX)
  lake --no-cache build GCT.Entropy.ClipNormalize GCT.Causality.BinaryBiasMassRepair \
    Examples.ClipNormalize Examples.BinaryBiasMassRepair
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
