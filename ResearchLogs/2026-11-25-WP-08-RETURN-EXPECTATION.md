# WP-08 固定回传下的高层期望识别（GCT-T079）

## 规格

从 `main` 的 `96d8a436e6eae54ac024939711aa3c89caf5deaf` 接续。给定有限高层状态集、低层读数集和一个固定的回传通道 `K`。每行非负且归一。干预只改变高层分布 `p`，低层分布为 `q(y) = ∑ₓ p(x)K(x,y)`。给定实值高层量 `g(x)`，考察能否仅从实际产生的低层分布恢复 `∑ₓ p(x)g(x)`。判据覆盖所有归一化高层分布。[完整分布判据](2026-11-25-WP-08-FINITE-RETURN.md) · [有限期望](../GCT/Entropy/Expectation.lean)

## 定理与见证

`finite_return_expectation_eq_iff` 证明，同一低层分布的任意两个高层分布有同样的目标期望，恰当对每个零和有符号扰动 `d`，如果 `∑ₓ d(x)K(x,y) = 0` 对每个低层读数 `y` 都成立，则 `∑ₓ d(x)g(x) = 0`。回传通道的归一化已保证所有被消去的扰动都零和。

两个高层分布的期望差等于其有符号概率差对 `g` 的加权和。证明反向约束时，将任一非零的零和扰动表示成两个低层分布相同的高层分布之差的正倍数，共用 T078 的见证构造。`finite_return_expectation_decode_iff` 用实际读数上的唯一解码定理，将纤维上期望相等改写为生成出的低层分布上存在唯一解码。[识别判据与解码](../GCT/Causality/ReturnExpectation.lean) · [同返回分布的构造](../GCT/Causality/FiniteReturn.lean) · [实际读数解码](../GCT/Time/Clock.lean)

三状态模型编号为 `0, 1, 2`，低层读数为布尔值。各状态的返回真值概率依次为 `1/4, 1/4, 3/4`。取 `g` 为第三个状态的指示函数时，其期望就是该状态的概率 `p(2)`。从低层真值概率 `q` 可算出 `p(2) = 2(q−1/4)`。把低层读数假、真分别赋值 `−1/2` 和 `3/2`，其低层期望也给出同一高层概率。[可识别目标及低层评分](../Examples/ReturnExpectation.lean)

在同一个通道上，两个高层点分布分别集中在状态 `0`、`1`，产生完全相同的低层分布。第一个状态的指示函数在这两个分布下期望分别为 `1`、`0`。概率差 `(1,−1,0)` 在每种低层读数上的通道结果均为零，与该指示函数的加权和却为 `1`。因此第一个状态的概率在完整的实际低层分布上也无法解码。[同通道不可识别目标](../Examples/ReturnExpectationBoundary.lean)

解码的唯一性作用域由实际生成的低层分布组成。回传标定、有限样本的估计误差和物理解释需要分别给出条件与证据。[通道变化对照](../Examples/BinaryReturnBoundary.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。期望识别验收声明先因模块缺失而失败，实现后通过。独立复核在任意有限输入、输出上，从给定低层评分的条件期望出发，经混合期望恒等式和新判据推导了零扰动约束与实际低层分布上的唯一解码。定理和正反例的字节一致副本通过了覆盖 158 项声明的专项依赖审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-return-expectation-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Entropy.Expectation GCT.Causality.FiniteReturn \
    GCT.Causality.ReturnExpectation Examples.ReturnExpectation Examples.ReturnExpectationBoundary \
    Examples.FiniteReturn Examples.FiniteReturnBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 148 个 Lean 文件和 147 个模块，2,826 项声明通过基础依赖审计。期望识别、唯一解码、原有限通道单射判据及新反例仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 69 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录与仓库，三个历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-RETURN-EXPECTATION.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-08，研究任一可识别的高层期望能否写成低层读数评分的期望，以及评分值域受约束时可能发生的失效。
