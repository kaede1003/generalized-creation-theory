# WP-09 有界停止读数与累计通量的联合投影（GCT-T067）

## 规格

从 `main` 的 `af29448f4cf5fcaa01d9cd50a6d32ae480fce359` 接续。在有限状态、有限动作的受控随机模型中，指定状态读数及按动作、前态和后继赋值的单步通量。累计通量从零开始按时间顺序相加，读数和通量类型可以无限。形式化用可判等的读数和通量来比较单个联合结果，并用 `AddZeroClass` 给出通量的零与加法。

共同策略和停止规则只读取当前读数、先前公开的动作、后继读数与单步通量。停止判断先于下一次抽样。提供的共同历史只作为决策上下文，通量从另行给定的累计值继续计算。对所有同读数状态对，若在每个动作下的「下一读数、该步通量」联合分布相同，当且仅当从零通量开始，任何共同的公开策略和有界停止规则都给出相同的「停止读数、累计通量」联合分布。

## 定理与对照

[`expected_at_observed_flux_stop_eq_of_same_next`](../GCT/Branching/StoppedFluxProjection.lean) 推广到共同的任意初始累计值与终点联合结果的任意实值函数。对剩余步数归纳。继续时，固定公开动作并按后继读数与该步通量的联合标签分组。同标签共用递归所需的公开历史和累计通量，后继状态有相同读数，因此组内可使用同一续值。分组只需两行转移标签的有限像。区间界由动作与后继的非负归一化分布两次传播。

`same_next_readout_flux_iff_stopped_probabilities` 用联合结果的指示函数取出单点概率。逆向取一步上限、抽样前继续、零累计值和只选择指定动作的策略，直接得到一步联合分布。因为固定上限内每次分支有限，每个策略的终点分布具有有限支持。

[四状态模型](../Examples/StoppedFluxProjection.lean) 的可见位每次在零和一之间公平重抽，隐藏位保持不变。若单步通量始终等于新可见位，则投影满足一步联合条件。以首次通量为零触发停止、最多两步时，终点为 `(true, 2)` 恰需两次都抽到真，概率为 `1/4`，与隐藏位无关。

若隐藏位决定登记新可见位还是它的反值，同读数初态仍有相同的原读数反馈轨迹分布，也有相同的单步通量边际。两种登记方式的配对不同。在一步上限下，联合结果 `(true, 1)` 的概率分别为 `1/2` 和 `0`。因此即使分别保留原读数轨迹和一步通量边际，也可能失去解释两者关联所需的隐藏状态信息。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因新接口缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-stopped-flux-projection-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.StoppedFluxProjection Examples.StoppedFluxProjection \
    Examples.ProbabilisticFeedback Examples.BoundedFlux
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 112 个 Lean 文件和 111 个模块，1,954 项项目声明通过基础依赖审计。主等价、终点函数期望定理及联合事件反例均依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 57 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

两位复核者独立检查了定义与见证。数学复核在隐藏通量模型中，另取首次出现 `(true, 1)` 即停止的两步规则，验证使用通量信息作决定时，终点可见位为真的概率也可分别变成 `3/4` 与 `1/2`。Lean 复核使用非零累计值 `3` 验证立即停止保留累计值，并核对提供的历史不会再次计入通量。新例及其依赖的独立审计覆盖 151 项项目声明。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-09，研究保留原读数的最粗一步联合通量相容细化及其有限轮数界。
