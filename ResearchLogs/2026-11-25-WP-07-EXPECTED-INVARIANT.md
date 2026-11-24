# WP-07 有限概率转移中的期望守恒（GCT-T061）

## 规格与验收

从本地和远端 `main` 的 `b526d70f28869a94d4b658ba53c4559dcfbfa7db` 接续。状态类型有限，动作类型任意。每个动作和当前完整状态确定一个归一化的非负后继分布。给定实值状态量和预先指定的有限动作序列，递归计算序列末端的期望量。空序列直接取初值。

- 每个动作在每个状态上的一步期望等于初值，当且仅当从每个状态出发的每条固定有限动作序列都保持期望。以单动作序列推出一步判据，以序列归纳推出整体判据。
- 若每条正概率转移都保持所给量，则一步期望守恒，进而沿所有固定序列守恒。证明中零质量项贡献为零，归一化保证起点的量被原样保留。
- 三状态模型的量值依次为 `0,1,2`。两端吸收，中间态公平分支到两端，期望始终为初值，中间态每个正概率后继的量却都变化。改用向下 `1/4`、向上 `3/4` 的权重，后继支持相同，一步期望变为 `3/2`。

## 定理与对照

[`expected_after_preserves_iff`](../GCT/Energy/ExpectedInvariant.lean) 在归纳时保留起始状态的全称量词。应用到每个后继状态后，尾部期望化为该状态的量，再用一步判据。`expected_after_preserves_of_positive_support` 先用非负性将其余权重化为零，再利用归一化提出统一的初值。

[三状态模型](../Examples/ExpectedInvariant.lean) 给出了所有起点与所有固定有限序列的期望守恒证明，以及偏置版本在每一行与公平版本共享同样正概率后继的证明。另在 Lean 中核对了一个单起点限制的反例。把吸收端点改为每步互换，中心仍公平分支到两端。对任意长度，两端的期望相加始终是二，中心起点的期望始终是一。一端起点的一步期望则从零变成二。全局判据需要量化每个状态。

量值是指定的实值读出，适用范围是有限状态、非负归一化转移和预先指定的有限动作序列。物理能量解释还需要单位、可测读出和独立检验。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认验收声明因期望接口缺失而编译失败，随后复编同一接口。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-expected-invariant-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Energy.ExpectedInvariant Examples.ExpectedInvariant \
    Examples.Ledger Examples.ProbabilisticProjection
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

用 `lake env lean --stdin -DwarningAsError=true` 核对确定模型的特例。动作的后继分布取实际后继上的点质量时，期望递推恰好得到原动作序列的终点读数。

```lean
import GCT.Energy.ExpectedInvariant
import GCT.Energy.Invariant
import GCT.Causality.ProbabilisticFeedback

open GCT GCT.Causality GCT.Energy

theorem point_expected_after_eq_run (model : SourceModel Raw Action Observation)
    [Fintype model.State] (quantity : model.State → ℝ)
    (actions : List Action) (start : model.State) :
    expectedAfter (fun action state => pointDistribution (model.act action state)) quantity actions start =
      quantity (model.run actions start) := by
  induction actions generalizing start with
  | nil => rfl
  | cons action rest ih =>
    simp only [expectedAfter, SourceModel.run]
    rw [Finset.sum_eq_single_of_mem (model.act action start) (Finset.mem_univ _)]
    · rw [point_distribution_mass_self, one_mul, ih]
    · intro finish _ different
      rw [point_distribution_mass_of_ne _ _ different, zero_mul]
```

定向和全库构建通过。词面检查覆盖 100 个 Lean 文件和 99 个模块，1,735 项项目声明通过依赖审计。主定理及正概率充分条件的依赖在 `propext`、`Classical.choice` 与 `Quot.sound` 范围内。工具链、依赖锁定、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了一步与固定序列的全称量词、正概率分支的充分条件、相同支持下的不同期望和单起点的限制。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-07-EXPECTED-INVARIANT.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若历史原包可取得，恢复 WP-00。否则接续 WP-07，检验均值和二阶矩共同守恒何时等价于每条正概率转移都守恒，并以同量的不同后继和公平分支的二阶矩变化作对照。
