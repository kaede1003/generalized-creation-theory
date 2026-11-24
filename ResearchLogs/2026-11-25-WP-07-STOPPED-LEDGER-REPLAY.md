# WP-07 在精确粗核上重放有界停止账目（GCT-T074）

## 规格

从 `main` 的 `42608feea5c2cbe99eeb6b106fa9a30a426c51e9` 接续。给定有限细状态和有限动作，每个动作和起点的转移行均归一化。每条边生成一个公开通量标签和一个实值账目残差。粗核的每个动作有一个有限的「粗后态、标签」取值集，覆盖细层投影。粗核在每个投影起点上须逐项等于细层联合投影的概率。

在所有正概率细边上，残差由「动作、粗前态、粗后态、标签」准确解码。策略及停止规则共享公开读出以及「动作、后态读出、通量标签」的历史，两个过程从对应起点、同一既往历史和同一初始累计值开始。读出可以进一步隐藏部分粗状态，解码仍可使用完整粗边。标签类型无需加法。终点函数可以是当前公开读数和累计残差的任意实值函数，包含累计残差本身与平方。[一般奖励重放](../GCT/Branching/StoppedReward.lean) · [边残差恢复判据](2026-11-25-WP-07-LEDGER-RECOVERY.md)

## 定理与见证

`expected_at_joint_reward_stop_eq_of_projection` 以剩余步数归纳。未停止时，用正支持上的等式替换细奖励，再按粗后态和标签合并求和，使用精确联合转移行。零概率项的贡献为零。`expected_at_decoded_ledger_stop_eq` 将该结论用于账目残差。`expected_at_quotient_decoded_ledger_stop_eq` 对满足标签转移相容性的划分使用现有商核。等式适用于给定的有限步数上界、公开策略和停止规则。[重放定理](../GCT/Energy/StoppedLedgerReplay.lean) · [精确商核](2026-11-25-WP-09-QUOTIENT-FLUX.md)

三状态正例从存量 `1` 的中间态等概率走向存量 `0` 或 `4` 的吸收端点。退出时申报通量分别为 `−2` 与 `+2`，在端点循环时申报 `−1`。公开标签为通量的绝对值，每条正概率边的残差均为 `1`。粗核只记录是否已离开中间态，其退出标签为 `2`，吸收循环标签为 `1`。步数上界为二，初始累计残差为零。读到标签 `2` 后停止时，平方期望为 `1`。走满两步时，平方期望为 `4`。[正例](../Examples/StoppedLedgerReplay.lean)

对照沿用相同的三个状态与转移，将两条退出边均记录为通量 `1`。它们投影成同一粗边，真实残差为等权的 `−2` 和 `+2`。其均值为零，二阶矩为 `4`。给这条粗边指定一个确定残差时，匹配均值迫使该值为零，因而无法同时匹配二阶矩。只匹配平方这一项的条件更弱。这一对照检验了逐边可解码的边界。[双矩失配](../Examples/StoppedLedgerReplay.lean) · [细账反例](../Examples/LedgerRecovery.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时平方重放验收声明先因模块缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-stopped-ledger-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.StoppedReward GCT.Energy.StoppedLedgerReplay \
    Examples.StoppedLedgerReplay Examples.LedgerRecovery Examples.JointFluxProjection
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 128 个 Lean 文件和 127 个模块，2,495 项项目声明通过基础依赖审计。两个账目重放定理和双矩失配见证均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 64 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核重新编译与入库源文件字节一致的副本，并通过了专项依赖审计中的 413 项声明。另用 `String` 标签、非空初始历史、初始累计残差 `3` 和单步残差 `2`，验证读到指定标签后停止的平方期望为 `25`。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-REPLAY.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-07，研究残差无法逐边解码时，增加随机残差通道的精确粗核及其相容条件。
