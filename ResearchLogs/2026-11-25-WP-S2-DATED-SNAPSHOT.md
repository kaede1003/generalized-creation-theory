# WP-S2 带日期的多尺度快照与后续响应（GCT-T110）

从 `main` 的 `25020e1ebaa62ccccdf9aef8ae8a1569aebab92d` 接续。快照由分支内的日期和一族来自同一状态的读数组成。每个尺度可使用不同类型。比较后续时使用固定的确定性 `SourceModel`、全部合法初态与允许的有限动作词。T109 已处理固定原线输入下的分支独立性，本轮核对什么样的快照足以启动一个确定的可见后续。[T109 原线独立判据](2026-11-25-WP-S1-SNAPSHOT-FORK.md) · [三阶段设计](../docs/SNAPSHOT_BRANCHING.md)

## 如何核对联合快照

写 `capture(s)=(date(s), i ↦ observe_i(s))`。一份快照有合法完成，要求同一个合法状态同时实现日期和每项读数。如果选定的尺度确实能确定日期和其他尺度的读数，则合法性恰等价于两个检查都通过。该尺度的请求值能由某个合法状态实现，且从该值推得的日期与其他读数全部吻合请求。这里的推导关系必须在每个合法状态上成立。[日期和基准读数判据](../GCT/Branching/SnapshotInitialization.lean) · [联合读出](../GCT/Hierarchy/ObservationOrder.lean)

## 何时足以确定后续

一个快照对应唯一完整响应，当且仅当它确实有合法完成，且任意两个完成在所有允许动作词上的观测响应相同。响应函数给出每个有限动作词结束时的读数，取该动作词的各前缀也就确定了途中读数。唯一的是所选接口上的响应函数，是否能恢复完整状态取决于读出是否区分候选状态。[任意时域的响应判据](../GCT/Branching/SnapshotInitialization.lean)

若模型有 `n` 个合法状态，只需核对长度至多 `n−2` 的动作词，其中减法为自然数减法。证明复用已有的有限区分界，若两个合法完成会在某个动作词下分歧，就有一个不超过该长度的见证。`n` 统计整个模型的合法状态，后续行动可以离开初始快照的完成集合。这个界只限制动作词的长度。动作类型若是无限的，长度一的词也可能有无限多个。[有限长度判据](../GCT/Branching/SnapshotInitialization.lean) · [区分词长上界](../GCT/Hierarchy/FiniteHorizon.lean)

## 正例和边界

| 对照 | Lean 验证结果 |
| --- | --- |
| 1750 年档案与 3100 年候选 | 三阶段模型经合法动作从 `1750` 走到当前的 `2026`，再生成 `3100` 候选。两次分叉都保留当前原线状态，各自从所选合法状态读取同一个日期和两个尺度的读数。相同的后续动作让原线都到达 `3100`，较早的分支进入 `2026`，较晚的分支留在 `3100`。 |
| 分支内日期与创建顺序 | 创建事件 `1` 选择 `3100`。创建事件 `2` 选择 `1750`。事件编号递增，所选分支内日期递减。日期只是该模拟状态的读数。 |
| 分别可达仍无法合并 | 在固定日期 `1750`，第一个尺度读取布尔值，第二个尺度读取同一个布尔值的 `0/1` 编码。`false` 和 `1` 各自有合法见证，同时请求时无共同见证。 |
| 有合法完成仍可能分歧 | 两个含隐藏记忆的状态都给出 `1750` 年、可见位 `false` 的粗快照。执行同一个交换动作后，可见位分别是 `false` 和 `true`。同时记录记忆位的细快照能确定完整后续。 |

独立验收直接使用通用定理。比较精细基准 `(true,2)` 的日期和投影，日期为 `true`、投影为 `3` 的快照可达。分别改错日期或投影时，同一个基准仍可达，整份快照无法实现。四状态反例中，一步交换就在 `4−2=2` 的检查范围内否定粗快照的后续唯一性，实际细快照通过该判据。另用自然数指令验证长度界仍成立，长度限制内的词集却是无限的。[日期分叉实例](../Examples/DatedSnapshotFork.lean) · [联合快照与隐藏记忆反例](../Examples/DatedSnapshotBoundary.lean)

日期实例还通过了独立的因果钟检查。要求相邻创建事件的编号恰加一时，编号函数沿边严格递增。分支内日期在这条边上从 `3100` 变成 `1750`，所以不能用它作为严格的创建事件钟。[因果钟定义](../GCT/Time/CausalClock.lean) · [两个创建事件](../Examples/DatedSnapshotFork.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过，源码检查覆盖 272 个 Lean 文件和 271 个模块。专项审计覆盖 45 项声明，全库审计覆盖 4,223 项声明，均符合基础依赖白名单。五个相关 Lean 文件的核验前后摘要一致。通用快照构造供内核化简。首次专项审计发现其依赖类型引入编译器辅助项，将构造标为 `noncomputable` 后通过原审计。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-dated-snapshot-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.SnapshotInitialization Examples.DatedSnapshotFork Examples.DatedSnapshotBoundary
  lake --no-cache build
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```

### 独立验收输入

目标模块构建后，各源码块均可用 `lake env lean --stdin -DwarningAsError=true` 独立复验。

#### 基准尺度与相容性

```lean
import GCT.Branching.SnapshotInitialization

namespace T110Independent

open GCT.Branching

abbrev State := (Bool × Nat) × Bool

def View : Bool → Type
  | false => Bool × Nat
  | true => Nat

def date (state : State) : Bool := state.1.1

def observe (level : Bool) (state : State) : View level :=
  match level with
  | false => state.1
  | true => state.1.2 + 1

def dateFromAnchor (anchor : Bool × Nat) : Bool := anchor.1

def viewFromAnchor (level : Bool) (anchor : Bool × Nat) : View level :=
  match level with
  | false => anchor
  | true => anchor.2 + 1

def request (day : Bool) (low : Nat) : Bool × ((level : Bool) → View level) :=
  (day, fun level => match level with
    | false => (true, 2)
    | true => low)

private theorem criterion (day : Bool) (low : Nat) :
    (∃ state, datedSnapshot date observe state = request day low) ↔
      (∃ state, observe false state = (request day low).2 false) ∧
      dateFromAnchor ((request day low).2 false) = (request day low).1 ∧
      ∀ level, viewFromAnchor level ((request day low).2 false) = (request day low).2 level :=
  dated_snapshot_attainable_iff_of_anchor date observe false dateFromAnchor viewFromAnchor
    (fun _ => rfl) (by intro level state; cases level <;> rfl) (request day low)

theorem correct_dated_tuple_is_attained :
    ∃ state, datedSnapshot date observe state = request true 3 := by
  apply (criterion true 3).2
  refine ⟨⟨((true, 2), false), rfl⟩, rfl, ?_⟩
  intro level
  cases level <;> rfl

theorem wrong_date_is_rejected_with_attained_anchor :
    (∃ state, observe false state = (request false 3).2 false) ∧
      ¬ ∃ state, datedSnapshot date observe state = request false 3 := by
  refine ⟨⟨((true, 2), false), rfl⟩, ?_⟩
  intro attained
  exact (by decide : true ≠ false) ((criterion false 3).1 attained).2.1

theorem wrong_projection_is_rejected_with_attained_anchor :
    (∃ state, observe false state = (request true 4).2 false) ∧
      ¬ ∃ state, datedSnapshot date observe state = request true 4 := by
  refine ⟨⟨((true, 2), true), rfl⟩, ?_⟩
  intro attained
  exact (by decide : (3 : Nat) ≠ 4) (((criterion true 4).1 attained).2.2 true)

end T110Independent
```

#### 有限长度响应判据

```lean
import GCT.Branching.SnapshotInitialization
import Examples.DatedSnapshotBoundary

namespace WP09SnapshotAcceptance

open GCT GCT.Branching
open GCT.Examples.DatedSnapshotBoundary

private theorem boundary_card : Nat.card model.State = 4 := by
  let asPair : model.State ≃ Bool × Bool :=
    { toFun := Subtype.val
      invFun := fun pair => ⟨pair, True.intro⟩
      left_inv := fun state => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr asPair, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

example : ¬ ∃! response : List Unit → Bool,
    ∃ state : model.State, datedSnapshot date twoScaleReadout state = (1750, incompatibleRecord) ∧
      model.response state = response := by
  intro unique
  exact separately_attainable_dated_readings_need_not_combine.2
    ((unique_response_iff_attainable_and_agreement_through_bound model (datedSnapshot date twoScaleReadout)
      (1750, incompatibleRecord)).mp unique).1

example : ¬ ∃! response : List Unit → Bool,
    ∃ state : model.State, datedSnapshot date coarseReadout state = (1750, fun _ => false) ∧
      model.response state = response := by
  intro unique
  have through := ((unique_response_iff_attainable_and_agreement_through_bound model
    (datedSnapshot date coarseReadout) (1750, fun _ => false)).mp unique).2
  obtain ⟨left, right, leftMatch, rightMatch, differs⟩ := coarse_dated_snapshot_has_distinct_same_action_responses
  have short : ([()] : List Unit).length ≤ Nat.card model.State - 2 := by rw [boundary_card]; decide
  exact differs (through left right leftMatch rightMatch [()] short)

example (state : model.State) : ∃! response : List Unit → Bool,
    ∃ completion : model.State, datedSnapshot date fineReadout completion = datedSnapshot date fineReadout state ∧
      model.response completion = response := by
  apply (unique_response_iff_attainable_and_agreement_through_bound model (datedSnapshot date fineReadout)
    (datedSnapshot date fineReadout state)).mpr
  refine ⟨⟨state, rfl⟩, ?_⟩
  intro left right leftMatch rightMatch actions _
  exact congrFun (fine_dated_snapshot_determines_response left right (leftMatch.trans rightMatch.symm)) actions

private noncomputable def natActionModel : SourceModel (Bool × Bool) Nat Bool where
  admissible := model.admissible
  act _ := model.act ()
  observe := model.observe

example (state : natActionModel.State) : ∃! response : List Nat → Bool,
    ∃ completion : natActionModel.State, completion = state ∧ natActionModel.response completion = response := by
  apply (unique_response_iff_attainable_and_agreement_through_bound natActionModel id state).mpr
  refine ⟨⟨state, rfl⟩, ?_⟩
  intro first second firstMatch secondMatch actions _
  exact congrArg (fun completion => natActionModel.response completion actions) (firstMatch.trans secondMatch.symm)

example : Infinite {actions : List Nat // actions.length ≤ Nat.card natActionModel.State - 2} := by
  have short (command : Nat) : [command].length ≤ Nat.card natActionModel.State - 2 := by
    change 1 ≤ Nat.card model.State - 2
    rw [boundary_card]
    decide
  apply Infinite.of_injective (fun command : Nat => ⟨[command], short command⟩)
  intro first second same
  exact (List.cons.inj (congrArg Subtype.val same)).1

end WP09SnapshotAcceptance
```
