# WP-07 有界停止下的期望通量账本（GCT-T065）

## 规格

从 `main` 的 `9d52fde753d487153d0a91836cc401abc9d3941f` 接续。状态和动作类型有限，受控转移和动作策略均给出非负归一化分布。每次抽样前，停止规则读取当前状态及已经发生的动作和后继记录。每次实际执行的转移按动作、前态和后继计入一个有符号实值通量。步数上限耗尽或在抽样前停止时，之后的通量为零。提供的历史前缀只作为决策上下文，账本从当前状态开始累计。

从任意当前状态和历史前缀开始，在任意有界历史策略及停止规则下，停止存量期望等于起始存量加累计通量期望，当且仅当每个动作在每个状态都满足一步期望平衡。一步期望平衡要求按该动作的后继分布求期望时，后继存量期望等于前态存量加该步通量期望。逐条正概率转移的实际存量变化等于申报通量是充分条件。存量和通量均可带符号，结论限于规定的有限模型。

## 定理与见证

[`expectedBoundaryFluxAtBoundedStop`](../GCT/Energy/BoundedFlux.lean) 复用有界停止的策略与历史接口。在继续分支中，每个实际后继对应本步通量与该后继下未来通量期望的和。即使到达后继后立即停止，导致到达的那一步仍记入账本。主定理 `expected_bounded_stop_balance_iff` 对剩余步数归纳，展开后继求和应用一步平衡，再由策略归一化提取当前存量。逆向取一步上限、抽样前继续和指定动作的点质量策略。

[三状态见证](../Examples/BoundedFlux.lean) 从存量 `1` 出发，以 `1/4` 的概率到达 `0`，以 `3/4` 的概率到达 `2`。两端吸收。到达零触发停止，上行分支走到第二步上限。申报通量在两条退出分支分别为 `−1` 和 `+1`，吸收转移通量为零，逐条正概率转移均平衡。累计通量期望为 `1/2`，停止存量期望为 `3/2`。

移除一步期望平衡时，偏置模型申报零通量，从同一起点只允许走一步就使期望账本失衡。公平模型以相同的概率支持、各 `1/2` 的权重转移，申报零通量时所有有界规则的期望账本都平衡，但两条正概率退出分支分别有 `−1` 和 `+1` 的未记账存量变化。这个反例检验了逐分支平衡与期望平衡的区别。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因新接口缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-bounded-flux-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.BoundedFlux Examples.BoundedFlux \
    Examples.Ledger Examples.BoundedStopping
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 108 个 Lean 文件和 107 个模块，1,844 项项目声明通过依赖审计。主定理和非零通量见证的基础依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 55 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

两位复核者独立检查了定义与见证。数学复核保持偏置模型的上限二和停止规则，单独把申报通量替换为零，验证期望账本仍然失衡。Lean 复核使用两次确定转移，验证两笔通量 `2` 与 `5` 在上限二下累计为 `7`，按历史在第一次到达后停止时累计为 `2`，首次抽样前即停止时累计为 `0`。对新模块及其依赖单独审计了 178 项项目声明。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-BOUNDED-FLUX.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-07，研究一步账目残差平方的期望如何累积，以及补偿后存量的二阶矩能否识别正概率分支的账目失衡。
