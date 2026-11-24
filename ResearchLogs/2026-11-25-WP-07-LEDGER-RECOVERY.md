# WP-07 粗边记录与账目残差恢复（GCT-T073）

## 规格

从 `main` 的 `d372241d8273bdf24a2cdf527be721005ea78183` 接续。指定可发生的转移，以及每条转移的实值存量变化与申报通量。粗边记录含动作、粗前态、粗后态及通量标签。实际残差为后态存量减前态存量再减申报通量。

残差在已实现的粗记录上存在唯一解码，恰当每对同记录转移的存量变化之差等于两条转移的通量之差。该静态判据适用于任意可发生关系。在有限概率模型中，可以将可发生关系取为所有正概率边。

## 定理与见证

`ledger_residual_decode_iff` 对可发生边的类型使用已有的实际读数解码定理，并把同记录的残差相等重写为两个差值相等。`ledger_residual_eq_coarse_iff_hidden_balance` 刻画指定粗存量和标签通量读数时，直接使用粗账公式何时准确。条件是隐藏存量的增量等于原通量减标签解出的通量。逐条恢复这两个原始分量是更强的充分条件。[恢复与校准定理](../GCT/Energy/LedgerRecovery.lean) · [实际读数解码](../GCT/Time/Clock.lean)

有界停止时，可在所有正概率边用记录解出的残差替换实际残差。解码器在已实现的记录上准确，在无实现的记录上取零只是总函数的延拓。按剩余步数归纳，比较原模型上的同一转移、策略、停止规则和起始累计值，得到停止累计残差平方期望相等。零概率边在求和中没有贡献。把计算移到单独的粗核时，还需验证粗转移和公开控制的对应。[停止平方重放](../GCT/Energy/LedgerRecovery.lean) · [正支持替换](../GCT/Energy/BoundedResidual.lean) · [联合投影](2026-11-25-WP-09-JOINT-FLUX-PROJECTION.md)

正例有三个存量为 `0`、`1`、`4` 的状态。中间态以相同概率到两个吸收端点，粗状态只区分是否已离开中间态。两个退出分支的存量变化为 `−1`、`3`，申报通量为 `−2`、`2`。报出通量的绝对值时，两条边的记录相同，残差均为 `1`。吸收转移的残差为零，所以可用粗前态把残差唯一解出。解码后从中间态走一步，累计残差的平方期望为 `1`。[差值抵消正例](../Examples/LedgerRecovery.lean)

反例共用三个状态和转移，但两条退出边均申报通量 `1`，并原值记录通量。粗读数与原通量的联合转移在同读数起点间一致。粗账将退出前后的存量分别记为 `1` 和 `2`，每条正概率边都平衡。细账在每个起点满足期望平衡，但两条同记录边的实际残差分别为 `−2` 和 `2`。因此不存在有符号残差解码器，公平一步的细层平方残差期望为 `4`。[平衡掩盖失衡的反例](../Examples/LedgerRecovery.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因恢复模块缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-ledger-recovery-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.LedgerRecovery Examples.LedgerRecovery \
    Examples.BoundedResidual Examples.QuotientFlux Examples.JointFluxProjection
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 125 个 Lean 文件和 124 个模块，2,435 项项目声明通过基础依赖审计。恢复判据、解码残差平方重放与同记录残差不可恢复的见证均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 63 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核检查了无实现记录的零延拓。零概率转移若产生与正概率边相同的记录，也可读取同一解码值，该转移仍在期望中权重为零。另从带有既往历史、起始累计残差为 `3` 的中间态出发，使用正例解码器走一步后得到的累计平方为 `16`，与原残差计算一致。核心与见证的字节一致副本通过了 297 项声明的专项依赖审计。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-LEDGER-RECOVERY.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-07，研究如何在相容粗核上逐边累计可恢复的残差，并重放公开停止规则下的残差二阶矩。
