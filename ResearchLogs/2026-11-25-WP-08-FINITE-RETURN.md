# WP-08 有限概率回传的分布识别（GCT-T078）

## 规格

从 `main` 的 `537cd79bd527b1d1e27f3722ed4c178cf54dcd2b` 接续。固定有限高层状态集合与有限低层读数集合。每个高层状态有一条非负归一化的回传概率行。把干预表示为选择高层分布 `p`，各干预使用同一通道 `K`。低层读数分布是这些行按 `p` 的混合。考察已知通道和精确低层分布是否足以识别任意高层分布。[有限分布与混合](../GCT/Entropy/Categorical.lean) · [二值基准](2026-11-25-WP-08-BINARY-RETURN.md)

## 定理与见证

对实值有符号扰动 `d`，`finiteChannelEffect` 将它在低层读数 `y` 的结果定义为 `∑ₓ d(x)K(x,y)`。归一化保证输出总和等于输入总和，因而每个映为零的扰动都自动零和。取两组高层分布的逐项差，低层分布相同恰当该差被映为零。

`finite_return_injective_iff` 证明完整高层分布可唯一恢复，恰当通道只能把零向量这一种零和扰动映成零。若出现非零零和扰动，它的正部和负部有同一个严格为正的总量。各自除以该总量便得到两个有效高层分布，其差为原扰动除以总量。若原扰动被通道消去，两组分布的低层输出完全相同。[有限回传判据](../GCT/Causality/FiniteReturn.lean) · [正负部分归一化](../GCT/Entropy/SignedDifference.lean)

三输入、三输出的正例中，通道对角项为 `2/3`，其他项均为 `1/6`。每行均有全支持。零和扰动逐项缩小到原来的 `1/2`，只有零扰动能被消去。每个输出概率 `q(y)` 都可用来恢复对应高层概率 `p(y) = 2(q(y)−1/6)`。[三值带噪见证](../Examples/FiniteReturn.lean)

三输入、二输出的反例中，三行的低层真值概率为 `1/4`、`1/2`、`3/4`。每项低层读数在每一行均有正概率，三行两两不同。集中在中间状态的分布和等概率分到两个端点的分布都给出低层真值概率 `1/2`。有符号扰动 `(1,−2,1)` 在两个低层读数上的通道结果均为零。[不同通道行的混合碰撞](../Examples/FiniteReturnBoundary.lean)

单射判据量化整个高层概率单纯形。对于指定的可行干预族，可直接用逐项差的判据，只检查该族内的分布对。判据处理固定通道下的精确分布识别，有限样本误差和通道随干预变化要另加条件。[通道随干预变化的对照](../Examples/BinaryReturnBoundary.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。总量恒等式与单射判据的验收声明先因新模块缺失而失败，实现后通过。独立复核核对了非零零和扰动的正部和负部均能归一化，以及两种显式高层分布的完整低层分布等式。另一项 Lean 检查从反例的扰动 `(1,−2,1)` 直接用通用充要判据推出非单射，并从通道行归一化推出所有映为零的扰动都必须零和。归一化引理、有限回传定理和反例的字节一致副本通过 133 项声明的专项依赖审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-finite-return-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Entropy.SignedDifference GCT.Causality.FiniteReturn \
    Examples.FiniteReturn Examples.FiniteReturnBoundary Examples.BinaryReturn Examples.BinaryReturnBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 144 个 Lean 文件和 143 个模块，2,781 项项目声明通过基础依赖审计。单射判据、总量恒等式、正负部分归一化与反例仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 68 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-FINITE-RETURN.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-08，刻画指定高层量的期望是否能在给定通道上恢复。检查该期望是否在每个由通道消去的有符号方向上保持相同，并用只可恢复一部分高层概率的模型验证。
