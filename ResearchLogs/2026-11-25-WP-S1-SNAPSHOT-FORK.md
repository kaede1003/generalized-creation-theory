# WP-S1 快照分叉后的原线独立性（GCT-T109）

从 `main` 的 `c7079f7fd8b4ed767fc2b1b3ad67312c1e6cd3c7` 接续。首轮使用一个联合的确定性 `SourceModel`。每步输入为 `(原线指令, 分支指令)`。从快照初始化新分支后，保留原线当前状态。比较两次运行时，固定原线的初始投影，以及全部原线指令及其顺序。[三阶段研究设计](../docs/SNAPSHOT_BRANCHING.md) · [T107 基准](2026-11-25-WP-11-BASELINE-107.md)

## 原线何时不随分支改动

设 `o` 为所关心的原线状态或读数。`OriginalStepIndependent` 要求，对任意两个合法联合状态 `s,t`，若 `o(s)=o(t)`，给两者相同的原线指令 `a` 后，无论各自收到的分支指令 `b,b′` 如何，新一步的原线投影都相同。

```text
o(s) = o(t)  ⇒  o(F((a,b),s)) = o(F((a,b′),t))
```

这个条件等价于对任意两条有限联合输入历史，只要两条历史的原线指令序列相同，且初始原线投影相同，原线终态投影就相同。正向沿输入词归纳，反向取一步历史。再取任意相同长度的前缀，得到整个原线记录逐步一致。原线指令可以逐步变化，要求是两次比较中的原线序列对应一致。[任意时域与前缀判据](../GCT/Branching/ForkIndependence.lean)

给定一个可用的分支指令作为见证，单步条件等价于在实际出现的原线读数上存在只依赖原线指令和当前原线读数的更新。这个结论复用了已有的读出下降定理。`o` 取完整原线状态时，结论覆盖原线完整历史。`o` 只取可见部分时，结论只覆盖所选读数。[自主更新判据](../GCT/Branching/ForkIndependence.lean) · [读出下降](../GCT/Hierarchy/Dynamics.lean)

独立检查也覆盖了单向依赖。让分支的新状态等于旧原线位与分支指令的布尔合取，原线仍只按自己的指令更新。此时同一个分支指令可以因原线状态不同而产生不同分支结果，同时原线满足单步独立性。

## 快照正例与延迟回传

| 对照 | Lean 验证结果 |
| --- | --- |
| 从同一快照启动分支 | 保存的分支位为 `true`，原线当前位为 `true`。初始化得到 `(true,true)`。原线指令固定为翻转。分支分别保持与翻转，输出为 `(false,true)` 与 `(false,false)`。分支读数不同，原线读数相同。 |
| 固定原线指令是必要的比较条件 | 保持分支指令不变，改变原线指令，可以让原线输出从 `true` 变成 `false`。 |
| 分支改动延迟影响原线 | 从同一个 `(false,false)` 起点出发，只改变第一步的分支指令。第一步原线同为 `false`，分支位已有差异。第二步两次运行使用完全相同的指令，原线读取先前分支位，原线因而分别为 `false` 与 `true`。 |

延迟反例的第一步没有显出干扰。对任意合法状态对的单步检查会检查到两个不同的分支位，并发现相同原线指令产生不同的下一步原线读数。这两个状态都能从同一个快照到达。一般定理刻画所有合法起点的保证，若只研究一个固定快照，可以进一步限制到允许指令下的可达域。独立验收用原线指令 `[true,false,true]` 和两套不同分支历史检查了每个前缀，对应原线读数为 `[false,true,true,false]`。它还通过一般定理构造了原线读数的自主更新，并用反例否定了单步条件。[同快照正例](../Examples/SnapshotBranching.lean) · [延迟回传反例](../Examples/SnapshotBranchingBoundary.lean)

此处把快照初始化后的分支作为数学模型处理。若分支创建或离开原线的事件改变原线状态，比较时要固定该事件或纳入原线假设。跨尺度快照是否足以恢复合法状态、内在日期怎样定位，以及现实身份或物理转移的对应，分别需要额外定义和证据。[多尺度快照与合法复建](../docs/SNAPSHOT_BRANCHING.md#第二阶段-多尺度快照与合法复建)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过。源码检查覆盖 269 个 Lean 文件和 268 个模块。新增模块的专项审计覆盖 23 项声明，全库审计覆盖 4,178 项声明，均符合基础依赖白名单。五个相关 Lean 文件在核验前后的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-snapshot-fork-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.ForkIndependence Examples.SnapshotBranching Examples.SnapshotBranchingBoundary
  lake --no-cache build
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```

### 独立验收输入

目标模块构建后，可用 `lake env lean --stdin -DwarningAsError=true` 复验以下输入。

```lean
import GCT.Branching.ForkIndependence
import Examples.SnapshotBranchingBoundary

namespace SnapshotForkAcceptance

open GCT GCT.Branching GCT.Clock

private noncomputable def quietModel : SourceModel (Bool × Bool) (Bool × Bool) Unit where
  admissible := fun _ => True
  act command state := ⟨(if command.1 then !state.val.1 else state.val.1, command.2), True.intro⟩
  observe _ := ()

private def originalBit (state : quietModel.State) : Bool := state.val.1

private theorem quietStable : OriginalStepIndependent quietModel originalBit := by
  intro input leftBranch rightBranch state other same
  change state.val.1 = other.val.1 at same
  change (if input then !state.val.1 else state.val.1) = (if input then !other.val.1 else other.val.1)
  rw [same]

example (depth : Nat) :
    originalBit (quietModel.run ([(true, false), (false, true), (true, false)].take depth) ⟨(false, false), trivial⟩) =
      originalBit (quietModel.run ([(true, true), (false, false), (true, true)].take depth) ⟨(false, true), trivial⟩) :=
  original_prefix_states_agree quietModel originalBit quietStable
    [(true, false), (false, true), (true, false)] [(true, true), (false, false), (true, true)] rfl
    ⟨(false, false), trivial⟩ ⟨(false, true), trivial⟩ rfl depth

example :
    [0, 1, 2, 3].map (fun depth =>
      originalBit (quietModel.run ([(true, true), (false, false), (true, true)].take depth) ⟨(false, true), trivial⟩)) =
      [false, true, true, false] := rfl

example :
    let initial : quietModel.State := ⟨(false, false), trivial⟩
    ∃ update : Bool → Reading originalBit → Reading originalBit,
      (∀ input branch state, update input (read originalBit state) = read originalBit (quietModel.act (input, branch) state)) ∧
      (update true (read originalBit initial)).val = true ∧ (update false (read originalBit initial)).val = false := by
  intro initial
  obtain ⟨update, correct⟩ := (original_step_independent_iff_update quietModel originalBit false).mp quietStable
  exact ⟨update, correct, congrArg Subtype.val (correct true true initial),
    congrArg Subtype.val (correct false true initial)⟩

open GCT.Examples.SnapshotBranchingBoundary (copiedSnapshot delayed_original_interference)

local notation "boundary" => GCT.Examples.SnapshotBranchingBoundary.model

example : ¬ OriginalStepIndependent boundary (boundary).observe := by
  intro independent
  have counter := delayed_original_interference
  dsimp only at counter
  obtain ⟨sameInputs, _, _, _, differs⟩ := counter
  exact differs ((original_run_noninterference_iff boundary (boundary).observe).mpr independent
    [(false, false), (false, false)] [(false, true), (false, false)] sameInputs copiedSnapshot copiedSnapshot rfl)

end SnapshotForkAcceptance
```
