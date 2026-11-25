# WP-08 有限次二值回传的矩等价（GCT-T086）

## 规格

从 `main` 的 `6720be0d25685d87189e56dedd04d14007a66009` 接续。固定一个有限高层状态域和一个已知的二值通道。先按未知先验抽取一个状态 `x`，保留该状态并重复读取 `m` 次。每次读取都用同一通道，读数在给定 `x` 后独立。令 `b(x)` 为给定状态的真值概率，`Mₖ = E[b(x)^k]`。比较两个先验产生的完整有序读数分布，也允许 `m = 0`，此时读数序列为空。[两次读取](2026-11-25-WP-08-REPEATED-BINARY-RETURN.md)

## 定理与范围

`binaryWordChannel` 将给定状态的 `m` 个读数分布相乘，随后才按高层先验混合。`binary_word_return_all_true_prefix` 证明，对每个 `k ≤ m`，前 `k` 位全真的事件概率为 `Mₖ`。因此相同完整分布产生相同的 `M₀` 至 `Mₘ`。零阶矩等于归一化后的总质量一。[构造与边缘事件](../GCT/Causality/BinaryWordLaw.lean)

反向，对任一完整读数序列，设其中有 `j` 个真值。这个序列的条件概率为 `b(x)^j(1−b(x))^(m−j)`，是关于 `b(x)` 的次数不超过 `m` 的多项式。按先验混合后，每项都由同阶矩给出。当 `M₀` 至 `Mₘ` 都相等，每个序列的概率都相等。`binary_word_return_eq_iff_moments` 形式化了两个方向。[多项式展开](../GCT/Causality/BinaryWordPolynomial.lean) · [主定理](../GCT/Causality/BinaryWordReturn.lean)

正例采用四个状态，偏置依次为 `1/8`、`3/8`、`5/8`、`7/8`。两个先验的权重分别为 `(1/4, 0, 3/4, 0)` 和 `(0, 3/4, 0, 1/4)`。两者的第 `0`、`1`、`2` 阶矩都是 `1`、`1/2`、`19/64`，所以长度至多二的完整分布都相等。三位全真的概率分别是 `47/256` 和 `53/256`，因此长度三的完整分布不同。这个例子展示了具体先验对的最短区分长度。[四状态正例](../Examples/BinaryWordReturn.lean)

独立反例复用偏置 `1/4`、`1/2`、`3/4`。若状态偏置为 `p`，将成对结果 `11`、`10`、`01`、`00` 的概率依次设为 `p−1/4`、`1/4`、`1/4`、`3/4−p`。两个坐标各自的条件边缘仍等于原通道。集中在中间状态的先验与等权混合两个端点的先验给出相同的完整成对分布，但其二阶矩分别为 `1/4` 和 `5/16`。这验证了仅凭相同条件边缘无法得到矩等价。[条件依赖反例](../Examples/BinaryWordReturnBoundary.lean) · [复制与重抽的边界](../Examples/RepeatedBinaryReturnBoundary.lean)

结论使用完整分布。由有限样本估计矩的误差，以及实际读数是否满足共用状态和条件独立，需要额外的统计或实验依据。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。主判据与零次读取的验收文件先因模块缺失而失败，实现后通过。独立复核验证了任意先验在零次读取时分布相同、空状态域不存在归一化先验，以及偏置取端点 `0` 和 `1` 时四次读取的前三位事件。常数通道下任意先验的完整返回分布相同，也已独立核验。下列命令重跑正反例、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 174 个文件、173 个模块，依赖审计通过全部 3,169 项本项目声明。主定理、前缀公式、多项式展开和正反例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-word-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryWordReturn Examples.BinaryWordReturn Examples.BinaryWordReturnBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录及可达 Git 历史，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-WORD-RETURN.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下，以矩判据为基础，验证有限个两两不同偏置下识别整个先验所需的最少读取次数。可用拉格朗日插值检验充分性，并用矩约束的零和扰动检验次数不足时的必要性。
