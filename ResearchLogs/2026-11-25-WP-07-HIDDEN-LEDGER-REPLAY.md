# WP-07 带随机残差的精确商核（GCT-T075）

## 规格

从 `main` 的 `aee25a745179d29c7edbcac412ddfa952ff2c3fd` 接续。模型含有限细状态和有限动作，每个状态与动作给出归一化的转移概率。指定细状态划分、存量和逐边申报通量。每步的公开标签来自通量编码，实际残差为存量变化减去申报通量。同一粗边可以对应多个实际残差。

给每个动作和细起点汇总「粗后态、公开标签、残差」联合概率。固定的商划分上，精确核存在且唯一，当且仅当同一粗类内所有细起点的这些联合概率在每个动作下相同。每个动作在细模型上只有有限个联合格，标签类型只需可判等。将残差边际化后，所得「粗后态、公开标签」行等于原模型的公开投影。[精确核与公开投影](../GCT/Energy/HiddenLedgerReplay.lean)

## 重放与见证

每步联合抽取粗后态、标签和残差。策略与停止规则读取当前公开读数和「动作、后态读数、标签」历史。抽到的残差进入实值累加器。按剩余步数归纳，未停止时，对具有相同三项结果的细转移分组，精确联合行保持了每组的期望。给定共同策略、停止规则、有限步数上界、历史和初始累计值，从细起点及其商类出发，停止时「公开读数、累计残差」的任意实值函数期望相同。取事件指示函数得到终点联合分布相同。[一般重放](../GCT/Branching/HiddenReward.lean) · [账目重放](../GCT/Energy/HiddenLedgerReplay.lean)

三状态正例从存量 `1` 出发，以相同概率到存量 `0` 与 `4` 的吸收端点。两条退出边都申报通量 `1`，实际残差分别为 `−2` 与 `+2`。商核以各 `1/2` 的概率抽出这两个残差，公开标签以概率 `1` 等于 `1`。规则在步数上界为二时读到标签 `1` 即停止。若初始累计值为 `b`，停止时均值为 `b`，二阶矩为 `b² + 4`。初始为零时，单一确定残差无法同时复现这两项。[随机重放见证](../Examples/HiddenRewardReplay.lean) · [确定残差的双矩失配](../Examples/StoppedLedgerReplay.lean)

四状态反例使用两个布尔位，公开第一位，后继对四种状态均匀抽样，存量恒为零。申报通量的绝对值仅由后继第二位决定。通量符号由后继第一位与起点第二位是否相等决定。每个起点的公开联合转移在「后继第一位、通量绝对值」的四格上均为 `1/4`。残差 `−2`、`−1`、`+1`、`+2` 的四项边际概率也各为 `1/4`。两个同粗类起点对「后继第一位为假、标签为 `1`、残差为 `+1`」却分别给出 `1/4` 和 `0`。该划分无法定义同时覆盖这两个起点的一个精确联合粗核。[边际相同的反例](../Examples/HiddenRewardIncompatibility.lean)

同一反例还给出一步终点函数对照。终点公开读数为假时取累计残差，为真时取零。初始累计值为零时，两个同粗类起点的期望分别为 `3/4` 与 `−3/4`。[终点期望失配](../Examples/HiddenRewardIncompatibility.lean)

充要判据针对同一粗类上的精确逐行投影。重放结果以固定公开读出、规则可见的历史、同一初始累计值和有限上界为前提。只检验某些终点函数或只检验若干矩，可能无法区分不同联合转移。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。对 `String` 标签及任意初始累计值声明平方重放，验收声明先因重放模块未实现而编译失败，实现后通过。独立复核另从公开历史已含 `seed` 和初始累计值 `5` 出发，用两步上界、公开标签 `public` 和隐含残差 `3`，验证读到指定历史后停止的平方期望为 `64`。四状态反例的字节一致副本重新构建通过，315 项声明通过专项依赖审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-hidden-ledger-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.HiddenReward GCT.Energy.HiddenLedgerReplay \
    Examples.HiddenRewardReplay Examples.HiddenRewardIncompatibility Examples.StoppedLedgerReplay
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 132 个 Lean 文件和 131 个模块，2,571 项项目声明通过基础依赖审计。精确核判据、公开投影、停止重放及关键正反例均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 65 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

按文档名称重新检查资料目录、共享目录、临时工作目录和仓库，三个历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-07，研究只重放累计残差均值与二阶矩时，各公开转移格上的矩匹配条件。
