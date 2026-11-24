# WP-07 有界停止时的账目残差平方（GCT-T066）

## 规格

从 `main` 的 `e80ec1cdd9855d8044a4d7a47a4d2c0133f41542` 接续。复用有限状态、有限动作、非负归一化转移权重及有界历史策略。每次停止判断在当步抽样前作出。每次真实执行的转移，账目残差等于后继存量减前态存量，再减该步申报的有符号通量。初始历史仅供策略读取，另给定起始累计值 `b`。

如果每个动作在每个状态下的一步残差期望为零，则停止时累计残差的平方期望，等于 `b²` 加上逐步残差平方之和的期望。一步零均值恰好对应 [T065 的一步期望账目平衡](2026-11-25-WP-07-BOUNDED-FLUX.md)。从 `b = 0` 开始，在任意起点、前缀及有界规则下累计残差平方期望都为零，当且仅当每条正概率转移的账目残差为零。统一零值判据无需另加一步均值假设。

## 定理与对照

[`expectedSquaredResidualAtBoundedStop`](../GCT/Energy/BoundedResidual.lean) 在实际转移后更新历史及累计残差，一旦停止即对累计值取平方。右侧复用通量账本，把每次实际转移的残差平方计入。主定理 `expected_squared_residual_at_bounded_stop_eq` 按剩余步数归纳并推广累计值。固定动作和前态时，累计值与新增残差的交叉项由一步零均值抵消，再对策略分布求和。逆向检测使用 `expected_squared_residual_at_bounded_stop_zero_iff` 的一步上限和点质量动作。每个带权平方项非负，和为零时任何正权重项的残差都为零。

[公平重抽模型](../Examples/BoundedResidual.lean) 的存量恒为零，每一步等概率到达标签零或二，申报通量为一减后继标签。因此一步残差取 `−1` 或 `+1`，均值为零。第一次到达零就停止，否则至多走两步。累计残差分别以概率 `1/2`、`1/4`、`1/4` 取 `−1`、`0`、`2`，其平方期望及逐步残差平方和的期望均为 `3/2`。另复用偏置模型中两笔有符号非零通量均和存量变化一致的实例，验证所有有界规则下的累计残差平方期望为零。

在移除一步零均值的对照中，固定路径 `0 → 1 → 2` 的申报通量为零。存量读出取 `(0, 1, 2)` 时，真实残差为 `(+1, +1)`，累计平方为 `4`，逐步平方和为 `2`。读出取 `(0, 1, 0)` 时，残差为 `(+1, −1)`，累计平方为 `0`，逐步平方和仍为 `2`。只检查该固定路径的末端残差可漏掉两笔失衡。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因新接口缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-bounded-residual-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.BoundedResidual Examples.BoundedResidual \
    Examples.SecondMomentInvariant Examples.BoundedFlux
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 110 个 Lean 文件和 109 个模块，1,882 项项目声明通过基础依赖审计。两个主定理的基础依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 56 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

两位复核者独立检查了定义与见证。数学复核核对了公平重抽的路径权重、逐条平衡实例和两种符号的交叉项。Lean 复核从累计值 `−2` 开始，分别用直接求和及平方恒等式得到 `11/2`。在确定性异号模型中，一步上限时累计残差平方为 `1`，两步上限时为零，统一零值判据仍可定位第一步失衡。新例及其依赖的独立审计覆盖 220 项项目声明。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-BOUNDED-RESIDUAL.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-09，研究哪些观测投影保留累计通量与停止存量的联合分布，并检验原读数轨迹相同而通量仍可区分的模型。
