# WP-08 可识别期望的低层评分表示（GCT-T080）

## 规格

从 `main` 的 `859336e4bb1cbf911e0183cb6b1ae9f4f529b838` 接续。固定有限高层状态、低层读数及归一化概率通道 `K`。对任意高层分布 `p`，记生成的低层分布为 `q`。给定一个实值高层量 `g`，研究能否用同一个低层评分函数 `s(y)` 表示它的期望，使 `∑ᵧ q(y)s(y) = ∑ₓ p(x)g(x)` 对所有 `p` 成立。[前一轮可识别性判据](2026-11-25-WP-08-RETURN-EXPECTATION.md)

## 定理与见证

`finite_return_expectation_eq_iff_score` 证明，所有低层分布相同的高层分布都有相同的目标期望，恰当存在一个实值评分 `s`，使每个高层状态的条件评分期望 `∑ᵧ K(x,y)s(y)` 等于 `g(x)`。若存在评分，`expectation_return_score` 交换有限混合与期望的求和次序，得出任意干预分布下的目标期望都等于生成的低层评分期望。

反向证明把通道写成从高层有符号权重到低层有符号权重的线性映射。通道行归一化使所有被映为零的权重都零和。由 T079，可识别的高层量定义的线性泛函在这些方向上为零。于是该泛函经过通道的像分解，并可线性延拓到整个低层权重空间。延拓在各低层坐标基向量的取值就是所求评分。`finite_return_expectation_decode_iff_score` 把评分的存在性等价为实际低层分布上的唯一解码。[低层评分表示](../GCT/Causality/ReturnScore.lean) · [线性分解及坐标表示](../GCT/Realization/LinearFactorization.lean)

正反例共用 T079 的三状态通道，返回真值概率为 `1/4, 1/4, 3/4`。若高层目标依次为 `3/8, 3/8, 5/8`，可以把假、真读数分别赋值 `1/4`、`3/4`。这些评分在 `[0,1]` 内，满足每个高层状态的条件期望，并可用生成的低层分布恢复目标期望。[有界评分正例](../Examples/ReturnScore.lean)

若高层目标改为第三个状态的指示函数，把假、真评分分别记为 `u` 和 `v`。前两行迫使 `3u + v = 0`，第三行迫使 `u + 3v = 4`，因此唯一评分是假 `−1/2`、真 `3/2`。高层概率仍可唯一恢复，且在实际低层分布上解出的值都在 `[0,1]`。对单次读数的评分施加同样的值域限制，就无法给出这个精确表示。[区间约束反例](../Examples/ReturnScoreBoundary.lean) · [原概率恢复公式](../Examples/ReturnExpectation.lean)

识别与表示均以固定通道和精确分布为前提。评分用于估计样本期望时，还需对样本和通道的标定误差给出统计条件。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。期望识别等价评分存在的验收声明先因模块缺失而失败，实现后通过。独立复核把原三状态模型的实际解码器代入新定理，验证每个正确解码器在实际分布上都等于该评分的期望，且输出在 `[0,1]`。新定理和反例的字节一致副本经过覆盖 110 项声明的专项依赖审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-return-score-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Realization.LinearFactorization GCT.Causality.ReturnScore \
    Examples.ReturnScore Examples.ReturnScoreBoundary \
    Examples.ReturnExpectation Examples.ReturnExpectationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 152 个 Lean 文件和 151 个模块，2,856 项项目声明通过依赖审计。线性分解、评分存在、唯一解码与区间约束反例仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 70 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三个历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-RETURN-SCORE.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-04，研究给定有限因果转移关系何时存在沿每条边严格递增的全局自然数钟。检验无环时按严格前驱数构造钟，并比较有环的失败例与无环但无法固定每边一刻的例子。[内部时间范围](../docs/EMERGENT_TIME.md)
