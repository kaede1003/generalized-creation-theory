# WP-07 公开转移格的矩匹配与有界停止重放（GCT-T076）

## 规格

从 `main` 的 `33cffe67e4637c072c1be7bb3b03d579ed118885` 接续。上一项证明用完整的「后继粗类、公开通量标签、残差」联合转移重放终点联合分布。本项固定有限细状态与动作，考察只要求复现关于累计残差的二次终点函数时的条件。[完整联合转移重放](2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md)

针对每个动作与细起点，以「粗后态、公开标签」给转移分格。在格内对每条边的概率乘以残差的 `k` 次方再求和，令 `k = 0, 1, 2`。三项分别为格的概率质量、加权残差和加权残差平方。空格给零，无需按格概率归一化。终点函数可为 `c(o) + l(o)b + q(o)b²`，其中 `o` 是当前公开读数，`b` 是累计残差。控制器和停止规则只读公开历史及当前读数，该读数可以由粗状态进一步降级。

## 定理与见证

`reward_moments_eq_iff_quadratic_tests` 证明两个概率行在每个格的这三个量相同，恰当所有按格选择三个系数的单步二次测试有相同期望。充分性按格合并求和，必要性用格指示函数分别选取常数、一次、二次项。[单步行判据](../GCT/Branching/RewardMoments.lean)

`expected_at_joint_hidden_reward_stop_eq_of_moments` 按剩余步数归纳。每个给定公开后继与标签的粗层后续期望仍是初始累计值的二次式。把累计值替换为原累计值加单步残差后，按格比较零至二阶矩即保持该步期望。共享公开规则、初始历史和累计值，且在对应起点出发时，有限上界内的停止期望相同。若同一粗类内的细起点满足矩相容，`representativeLedgerRewardKernel` 使用某个类内代表的联合转移，`expected_at_quotient_ledger_stop_eq_of_moments` 验证该构造满足重放。[有界停止重放](../GCT/Branching/StoppedRewardMoments.lean) · [代表元粗核](../GCT/Energy/StoppedLedgerMoments.lean)

三状态正例的公开读出和标签均恒定。细层两个起点分别产生等权的 `−1`、`+1`，以及按 `1/8`、`3/4`、`1/8` 加权的 `−2`、`0`、`+2`。第三个起点使用第一种转移行。存量恒为零，通量取所需残差的相反数。唯一公开格上的三个量都是 `1`、`0`、`1`。用第一种转移行作粗核，可重放任意公开有界停止的二次期望。两个起点的残差 `+1` 概率分别为 `1/2` 和 `0`，一步四阶矩分别为 `1` 和 `4`。[严格放宽联合行条件的见证](../Examples/StoppedRewardMomentReplay.lean)

四状态反例的同类起点各公平地到两个公开后态相同的中间状态。标签 `0` 和 `1` 各出现一半，两起点交换与标签关联的 `−1` 和 `+1` 残差。每个公开格的概率质量和二阶矩一致，整体残差边际也一致。见到标签 `1` 即停，否则再走一步加上残差 `+1`，总步数上界为二。继续格的加权一阶矩分别为 `−1/2` 与 `+1/2`。起始累计值为零时，同一规则的平方期望分别为 `1/2` 和 `5/2`。[删去各格一阶矩条件的反例](../Examples/StoppedRewardMomentBoundary.lean)

充要性针对能够在单步逐格选择系数的测试。如果终点函数只读取终点读数且无法区分标签，某些按格矩差异可能始终不可见。多步重放定理给出充分条件。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。单步加权测试和代表元重放的验收声明先因相应模块缺失而失败，实现后通过。四状态反例由独立复核者构造并验证，字节一致的副本通过 252 项声明的专项依赖审计。独立复核还将三状态模型的矩相容证明代入代表元重放定理，核对非空初始历史、按历史长度停止、初始累计值 `5` 和二次终点函数 `2 + 3b + 4b²` 下的期望等式。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-stopped-ledger-moments.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.RewardMoments GCT.Branching.StoppedRewardMoments \
    GCT.Energy.StoppedLedgerMoments Examples.StoppedRewardMomentReplay \
    Examples.StoppedRewardMomentBoundary Examples.HiddenRewardReplay
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 137 个 Lean 文件和 136 个模块，2,672 项项目声明通过基础依赖审计。单步等价、两个停止重放定理和关键正反例仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 66 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按文档名称复查资料目录、共享目录、临时工作目录及仓库，三个历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-MOMENTS.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-11，从包含 GCT-T076 的主干提交隔离重建，更新基础报告的复现基准。
