# WP-09 精确有理数概率判定器（GCT-T059）

## 规格与验收

从本地和远端 `main` 的 `c5f49bb13d116d3fc6d51c5450d84155051785a9` 接续。状态与动作分别用 `Fin n`、`Fin m` 完整编号，转移表给出有理数，读数可判等。原实数模型使用同一个表经精确强制转换得到的转移质量。正确性定理要求各转移行非负且总和为一。

- 第零轮比较原读数。后一轮保留原读数相等，对每个动作及每个上一轮类代表，分别累加流入该类的有理数质量，再比较两和。状态编号各遍历一次。逐轮缓存已经计算的等价关系。
- 每轮布尔结果为真，当且仅当两状态在对应实数模型中属于该轮同一类。对任一查询对，原读出至少有一个类，因此取 `n−1` 轮足以达到最粗相容细化。
- 公平模型检查隐藏位不同但可见位相同的两个状态仍合并，同时比较可见位不同的状态。七状态模型检查两个根通过第一轮、第二轮分开，并验证默认判定。

## 定理与适用范围

[`check_probability_round_correct`](../GCT/Branching/ProbabilityDecision.lean) 按深度归纳布尔表项的正确性。逐状态求出的有理类质量强制转换到实数后，恰等于上一轮对应类的实数质量。转换保留求和并且是单射，因此两边判等给出同一结果。

[`check_probability_equivalence_correct`](../GCT/Branching/ProbabilityDecision.lean) 复用稳定分区的上界。若两个输入状态可取，初始商有元素，类数 `c ≥ 1`，所以 `n−1 ≥ n−c`。超过稳定轮数后的分区保持稳定。空状态类型没有可输入的状态对。动作编号为空时，动作比较恒成立，判定退化为原读数判等。

判定器接受的是可计算的有理转移函数。将结果解释为概率模型时，需满足转移质量非负且逐行归一化的前提。状态和动作的编号由类型保证覆盖。该接口针对精确有理输入，实数模型通过保和的数值转换获得。

[运行实例](../Examples/ProbabilityDecision.lean) 给出七状态有理表与上一工作包的实数转移逐项相等的证明，并核对读数的编号。两个根原读数轨迹始终同分布，按细化类概率则在第二轮可以区分。公平模型中，隐藏位不同且原读数相同的两个状态合并，原读数不同的状态分开。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认验收声明因判定接口和稳定轮数延续定理缺失而编译失败，再补齐定义并复编。初次审计定位到编译专化及有理数常量生成的辅助依赖。运行辅助函数保留通用定义，示例常量用 `Rat.divInt` 表示并验证数值相同。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-probability-decision-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.ProbabilityDecision Examples.ProbabilityDecision \
    Examples.ProbabilityRefinement Examples.RelationalDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

在仓库根运行 `lake env lean --stdin -DwarningAsError=true`，输入以下对照。前三个输出分别是七状态根的前几轮、默认判定，以及公平模型的两个查询。后两个输出核对空动作类型和极接近的有理数。

```lean
import Examples.ProbabilityDecision

open GCT.Branching GCT.Examples.ProbabilityDecision
open scoped BigOperators

#eval [0, 1, 2].map fun depth => checkProbabilityRound sevenWeights sevenObserve depth 0 1
#eval checkProbabilityEquivalence sevenWeights sevenObserve 0 1
#eval [checkProbabilityEquivalence fairWeights fairObserve 0 1,
  checkProbabilityEquivalence fairWeights fairObserve 0 2]

def noActions (action : Fin 0) (_ _ : Fin 2) : ℚ := action.elim0

def nearbyWeights (_ : Fin 1) (start finish : Fin 3) : ℚ :=
  let hit : ℚ := if start.val = 1 then 1 / 2 + 1 / (10 ^ 20) else 1 / 2
  if start.val = 2 then if finish.val = 2 then 1 else 0
  else if finish.val = 2 then hit else if finish.val = 0 then 1 - hit else 0

theorem nearby_nonnegative (action : Fin 1) (start finish : Fin 3) :
    0 ≤ nearbyWeights action start finish := by
  fin_cases start <;> fin_cases finish <;> norm_num [nearbyWeights, Fin.coe_ofNat_eq_mod]

theorem nearby_normalized (action : Fin 1) (start : Fin 3) :
    ∑ finish : Fin 3, nearbyWeights action start finish = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases start <;> norm_num [nearbyWeights, Fin.coe_ofNat_eq_mod]

def nearbyObserve (state : Fin 3) := state.val == 2

#eval [checkProbabilityEquivalence noActions (fun _ => ()) 0 1,
  checkProbabilityEquivalence noActions Fin.val 0 1]
#eval [checkProbabilityRound nearbyWeights nearbyObserve 0 0 1,
  checkProbabilityRound nearbyWeights nearbyObserve 1 0 1,
  checkProbabilityEquivalence nearbyWeights nearbyObserve 0 1]
```

实际输出依次是 `[true, true, false]`、`false`、`[true, false]`、`[true, false]`、`[true, false, false]`。最后一组的两个输入原读数相同，进入真读数类的精确概率只相差 `10⁻²⁰`，第一轮已区分。

定向和全库构建通过。词面检查覆盖 96 个 Lean 文件和 95 个模块，1,623 项项目声明通过依赖审计。两个主正确性定理只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。工具链、锁定依赖、构建和 CI 配置核对通过。GitHub Actions 查询受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了等价对表、编号覆盖、实数转换、默认轮数上界和有理权重的归一化。也检查了零状态的空表、零动作等价于原读数比较及单状态查询。历史原包仍缺，源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-PROBABILITY-DECISION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得原包，恢复 WP-00。否则接续 WP-08，研究只依赖公开的动作和读数历史的随机控制器何时保持轨迹同分布。比较仅使用公开读数的控制器与可识别隐藏位的控制器。
