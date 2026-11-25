# WP-C1 给定背景的条件预测增益（GCT-T122）

从 `538eeef36ccea60c96b8af9d81131102f8d6af9e` 接续。本包把已有平方损失推导纳入锁定的 Lean 有限概率接口。此前的实测资料核查指出，背景遗漏和样本内拟合都可能产生表面增益。这里比较给定有限联合律下的信息与最佳风险。[确认的设计](../docs/superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c1-给定背景的条件预测增益) · [原推导与精确算例](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#从符号准确率转向背景之外的预测信息) · [经验评分的适用范围](2026-11-25-WP-E1-EMPIRICAL-SCORING-READINESS.md)

## 定义与精确判据

使用仓库已有的归一非负 `Distribution`，载体为所有有限三元组 `(C,Z,Y)`，其中 `Y` 是布尔结果。令格总质量为 \(w_{cz}\)，真结果的质量为 \(a_{cz}\)。粗格用按读出 \(z\) 的和 \(w_c,a_c\)。细读出的后验为 \(a_{cz}/w_{cz}\)，粗读出的后验为 \(a_c/w_c\)。零质量格约定后验为零，且其风险项为零。两种后验都位于 \([0,1]\)，分别在各自可见信息下达到最小平方概率损失。[定义与证明](../GCT/Entropy/ConditionalBrier.lean)

`gain_eq_sum` 给出精确等式

\[
R(C)-R(C,Z) = \sum_{c,z} w_{cz}\bigl(p_{cz}-p_c\bigr)^2.
\]

`gain_eq_zero_iff` 说明当且仅当每个正质量细格的后验与粗格后验一致时，两种风险相同。如果指定读出由背景确定，所有质量集中在对应的细格上，增益为零。对随机输入 \(R\)，用乘积等式 \(a_{cr}w_c=a_cw_{cr}\) 表示给定背景下的条件独立。对任意依赖背景的映射 \(Z=f(C,R)\)，把这个等式在每个编码纤维内求和，可以保留粗格的两项质量并证明零增益。形式化同时覆盖多对一、零质量纤维和任意有限类型。[确定及随机读出证明](../GCT/Entropy/ConditionalBrier.lean)

## 精确对照

| 例子 | 直接验收 |
| --- | --- |
| 背景代理 | 有背景时两类风险均为 `3/16`。省略背景后，从无读出到只用符号的风险由 `1/4` 降至 `15/64`，表面增益为 `1/64`。 |
| 带噪异或 | 单个读出的最佳风险为 `1/4`，联合读出的增益为 `1/16`。两读出边缘独立，符号与目标边缘独立，给定背景的独立等式有显式反例。 |
| 置信度细化 | 粗和细 Brier 风险分别为 `3/16` 与 `11/64`。依照背景预测合适的标签即可达到 `1/4` 分类误判率，所有依赖联合读出的分类器都无法低于该误判率。 |
| 零质量格及多对一编码 | 零质量格后验可与粗格不同，对增益的贡献为零。固定读出零增益。对给定背景独立的输入做依赖背景的多对一编码后，仍为零增益。 |

另一份验收使用 `Unit × Fin 3 × Bool`。两个正质量格完美预测，第三格无质量。粗风险 `1/4`，细风险 `0`，平方差增益 `1/4`。同时检查正质量格的后验分歧、零格的零贡献，以及独立均匀三值输入经多对一编码仍零增益。数学增益是联合律的性质。把它估计到现实协议时，需要同一解释目标、适当对照以及在独立资料上的检验。[正式算例](../Examples/ConditionalBrier.lean) · [经验资料边界](2026-11-25-WP-E1-EMPIRICAL-SCORING-READINESS.md)

## 独立 Lean 验收输入

三份输入可分别送入 `lake env lean --stdin -DwarningAsError=true`。第一份在新增模块前因找不到该模块而失败。

### 核心等式和确定读出

```lean
import GCT.Entropy.ConditionalBrier

namespace WP_C1_Acceptance

open GCT.Entropy.ConditionalBrier
open scoped BigOperators

example {C Z : Type} [Fintype C] [Fintype Z] (law : JointLaw C Z) :
    coarseRisk law - fineRisk law =
      ∑ c, ∑ z, cellMass law c z * (finePosterior law c z - coarsePosterior law c) ^ 2 :=
  gain_eq_sum law

example {C Z : Type} [Fintype C] [Fintype Z] (law : JointLaw C Z) :
    coarseRisk law - fineRisk law = 0 ↔
      ∀ c z, 0 < cellMass law c z → finePosterior law c z = coarsePosterior law c :=
  gain_eq_zero_iff law

example {C Z : Type} [Fintype C] [Fintype Z] (law : JointLaw C Z) (encode : C → Z)
    (outside : ∀ c z, z ≠ encode c → cellMass law c z = 0) :
    coarseRisk law - fineRisk law = 0 :=
  gain_eq_zero_of_deterministic law encode outside

end WP_C1_Acceptance
```

### 最优性、概率界及随机编码

```lean
import GCT.Entropy.ConditionalBrier

open GCT.Entropy.ConditionalBrier

section

variable {C R Z : Type*} [Fintype C] [Fintype R] [Fintype Z]

example (law : JointLaw C Z) (c : C) (z : Z) :
    finePosterior law c z ∈ Set.Icc (0 : ℝ) 1 :=
  finePosterior_bounds law c z

example (law : JointLaw C Z) (c : C) : coarsePosterior law c ∈ Set.Icc (0 : ℝ) 1 :=
  coarsePosterior_bounds law c

example (law : JointLaw C Z) (score : C → Z → ℝ) : fineRisk law ≤ expectedLoss law score :=
  fineRisk_optimal law score

example (law : JointLaw C Z) (score : C → ℝ) :
    coarseRisk law ≤ expectedLoss law (fun c _ => score c) :=
  coarseRisk_optimal law score

example (law : JointLaw C R) (encode : C → R → Z)
    (independent : ∀ c r, positiveMass law c r * contextMass law c =
      contextPositiveMass law c * cellMass law c r) :
    coarseRisk (recodeLaw law encode) - fineRisk (recodeLaw law encode) = 0 :=
  gain_eq_zero_of_conditional_independence law encode independent

end
```

### 三值读出正反例

```lean
import GCT.Entropy.ConditionalBrier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open GCT.Entropy.ConditionalBrier
open scoped BigOperators

namespace WP_C1_Independent

private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private noncomputable def perfectMass (z : Fin 3) (y : Bool) : ℝ :=
  if (z = 0 ∧ y = false) ∨ (z = 1 ∧ y = true) then 1 / 2 else 0

private noncomputable def perfectLaw : JointLaw Unit (Fin 3) where
  mass point := perfectMass point.2.1 point.2.2
  nonnegative := by
    intro point _
    unfold perfectMass
    split <;> norm_num
  normalized := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, perfectMass, two_ne_zero, two_ne_one]

theorem perfect_risks :
    coarseRisk perfectLaw = 1 / 4 ∧ fineRisk perfectLaw = 0 := by
  norm_num [coarseRisk, fineRisk, expectedLoss, coarsePosterior, finePosterior,
    contextMass, contextPositiveMass, cellMass, positiveMass, perfectLaw, perfectMass,
    Fin.sum_univ_three, two_ne_zero, two_ne_one]

theorem perfect_gain_by_squared_changes :
    coarseRisk perfectLaw - fineRisk perfectLaw = 1 / 4 := by
  rw [gain_eq_sum]
  norm_num [coarsePosterior, finePosterior, contextMass, contextPositiveMass,
    cellMass, positiveMass, perfectLaw, perfectMass, Fin.sum_univ_three, two_ne_zero, two_ne_one]

theorem null_cell_contributes_zero :
    cellMass perfectLaw () 2 = 0 ∧
    finePosterior perfectLaw () 2 ≠ coarsePosterior perfectLaw () ∧
    cellMass perfectLaw () 2 *
      (finePosterior perfectLaw () 2 - coarsePosterior perfectLaw ()) ^ 2 = 0 := by
  norm_num [coarsePosterior, finePosterior, contextMass, contextPositiveMass,
    cellMass, positiveMass, perfectLaw, perfectMass, Fin.sum_univ_three, two_ne_zero, two_ne_one]

theorem positive_cell_disagrees :
    ∃ c z, 0 < cellMass perfectLaw c z ∧
      finePosterior perfectLaw c z ≠ coarsePosterior perfectLaw c := by
  by_contra no_difference
  have zero_gain := (gain_eq_zero_iff perfectLaw).2 (by
    intro c z active
    by_contra differs
    exact no_difference ⟨c, z, active, differs⟩)
  rw [perfect_gain_by_squared_changes] at zero_gain
  norm_num at zero_gain

private noncomputable def independentLaw : JointLaw Unit (Fin 3) where
  mass _ := 1 / 6
  nonnegative := by
    intro _ _
    norm_num
  normalized := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]

private def mergeSignals (_ : Unit) (z : Fin 3) : Fin 3 := if z = 2 then 1 else 0

theorem independent_many_to_one_recoding :
    coarseRisk (recodeLaw independentLaw mergeSignals) -
      fineRisk (recodeLaw independentLaw mergeSignals) = 0 := by
  apply gain_eq_zero_of_conditional_independence
  intro c z
  norm_num [contextMass, contextPositiveMass, cellMass, positiveMass, independentLaw,
    Fin.sum_univ_three]

end WP_C1_Independent
```

## 构建、审计与独立复验

固定 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。词面检查通过 298 个 Lean 文件和 297 个项目模块。完整项目构建成功。另从暂存 Git 树 `86ecb0c0a1e38cd6253604e55693eaba77a18d04` 展开隔离源码，核对九个依赖提交和受跟踪源码，从空项目构建目录生成新模块并重放上述三份输入。13 项独立断言均以警告即错误通过。对两个新增模块执行既有白名单依赖审计，通过 124 项声明。项目入口、两份新源码以及工具链、构建和审计配置的摘要在复验前后一致。独立审查通过证明范围、反例与代码质量检查。[审计规范](../LEAN_POLICY.md)

三份 Lean 输入的 SHA-256 按顺序如下。

- `Acceptance.lean` · `c8f7d6dc4f0c0358e7629123d2575a2bc312d5bc2de63588ba8c311470f5efac`
- `Task1AdditionalAcceptance.lean` · `f455b8d255a0d5ae64395873c7f25f07419468bbe6565f17b02298ccb71c222f`
- `Independent.lean` · `17c7619fcbd292c29ca98baacd16033ddeb682a8d514d42446b7fed5919a1396`

在采用固定依赖的仓库根目录运行以下命令，可重跑全库构建与独立验收。

```bash
set -euo pipefail
folder=$(mktemp -d /tmp/gct-c1-acceptance.XXXXXXXX)
python3 -E - "$folder" <<'PY'
from pathlib import Path
import re
import sys
log = Path("ResearchLogs/2026-11-25-WP-C1-CONDITIONAL-BRIER.md").read_bytes()
blocks = re.findall(rb"^```lean\n(.*?)^```\n", log, re.M | re.S)
assert len(blocks) == 3
for i, block in enumerate(blocks, 1):
    (Path(sys.argv[1]) / f"C1-{i}.lean").write_bytes(block)
PY
lake --no-cache build
for input in "$folder"/C1-*.lean; do
  lake env lean --stdin -DwarningAsError=true < "$input"
done
```
