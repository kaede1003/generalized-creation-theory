# WP-08 正概率读数后的高层后验期望（GCT-T084）

## 规格

从 `main` 的 `d20fe195a78f05ae1d64458ff74aa351a97756f9` 接续。给定固定有限通道 `K` 和实值高层量 `g`。一个高层先验 `p` 生成完整低层分布 `q`。固定所给读数 `y`，只对满足 `q(y)>0` 的先验定义后验分布。高层状态 `x` 的后验质量为 `p(x)K(x,y)/q(y)`。考察对同一完整低层分布，后验目标期望是否由该分布唯一确定。[概率混合与期望](../GCT/Entropy/Expectation.lean) · [原评分判据](2026-11-25-WP-08-RETURN-SCORE.md)

## 定理与见证

`returnPosterior` 从正概率读数构造归一化后验分布。`return_posterior_expectation_eq_div` 证明后验期望等于高层先验下似然加权目标 `K(x,y)g(x)` 的期望除以 `q(y)`。完整返回分布相同的两个先验具有同一个分母。若分母为正，后验期望相同等价于分子相同。若分母为零，每个非负乘积 `p(x)K(x,y)` 都为零，加权分子因而为零，即使目标可取负值。[后验构造与零概率引理](../GCT/Causality/ReturnConditioning.lean)

`return_posterior_expectation_eq_iff_score` 将后验识别等价于似然加权目标的 T080 评分表示。条件是存在一个实值低层评分 `s`，使每个高层状态 `x` 的条件评分期望等于 `K(x,y)g(x)`。`expectation_return_posterior_eq_score_div` 验证，在正概率域上可以用低层评分期望 `E_q[s]` 除以 `q(y)` 来恢复目标。[识别充要判据与恢复公式](../GCT/Causality/ReturnPosterior.lean)

四状态正例使用三个低层读数 `0, 1, 2`，条件读数是 `1`。高层状态 `0, 1` 总返回 `0`。状态 `2` 等概率返回 `1, 2`，状态 `3` 等概率返回 `0, 1`。取高层目标为状态集合 `{0, 2}` 的指示函数。似然加权目标等于低层读数 `2` 的条件概率，所以后验期望为 `q(2)/q(1)`。集中在状态 `2` 与 `3` 的点分布都给读数 `1` 概率 `1/2`，其后验期望分别为 `1` 和 `0`。只知道该读数出现的概率仍无法推回目标。

若两个先验分别把一半质量放在状态 `2`，另一半放在状态 `0` 或 `1`，它们给出同一完整低层分布，条件读数的概率均为 `1/4`，但其未条件化的高层目标期望为 `1` 和 `1/2`。同一目标在给定该读数后可识别。[完整低层分布与正例](../Examples/ReturnPosterior.lean)

三状态反例复用两个相同的噪声返回行。集中在状态 `0` 或状态 `1` 的点分布给出同一完整低层分布，真值读数均有概率 `1/4`。以状态 `0` 为目标，条件化后仍得到期望 `1` 与 `0`，所以不存在匹配似然加权目标的评分。[正概率条件化后的失效](../Examples/ReturnPosteriorBoundary.lean)

定理以完整低层分布和固定通道为输入。对只有一份记录的观测，估计其生成分布仍需采样与标定条件。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。后验识别验收声明先因新模块缺失而失败，实现后通过。独立复核以任意实值目标检查了每个通道行都给读数零概率的情形。在该情形，所有先验的证据概率与加权分子都是零，零评分逐行满足判据。正例通过覆盖 179 项声明的专项依赖审计，定理和反例的字节一致副本通过覆盖 187 项声明的专项审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-return-posterior-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.ReturnConditioning GCT.Causality.ReturnPosterior \
    Examples.ReturnPosterior Examples.ReturnPosteriorBoundary Examples.ReturnExpectationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 165 个 Lean 文件和 164 个模块，3,076 项项目声明通过依赖审计。后验评分判据、恢复公式、零概率引理及边界见证的依赖均在 `propext`、`Classical.choice` 和 `Quot.sound` 范围内。本地验收累计 74 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按登记名称复核资料目录、共享目录、临时工作目录及仓库，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-RETURN-POSTERIOR.md` 定位本轮源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-08，对同一个三值高层状态作两次条件独立的二值读取，检验三个不同返回概率能否使联合分布识别高层先验。对照单次读取、复制同一读数，以及两次读取前分别重抽高层状态时的可识别性。
