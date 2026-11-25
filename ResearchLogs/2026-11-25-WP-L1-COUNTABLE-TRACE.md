# WP-L1 可数状态的原线有限轨迹（GCT-T119）

从数学首版发布提交 `348be9048553e906bb555171cc84d7031d5c3944` 接续。T111 的原线轨迹定理通过有限合法状态上的求和表示一条完整记录的概率。本包改用归一的离散概率质量函数，保留固定有限指令词和逐步读取原线的协议，从而允许单步后继有可数无限多个。[T111 原线判据](2026-11-25-WP-S3-PROBABILISTIC-FORK.md) · [续研路线](../ROADMAP.md#有限到无限的理论续研)

## 定义与判据

在合法状态类型 `S` 上，给定完整指令 `a` 的一步转移 `K(a,s)` 是一个 `PMF S`。`read` 从联合状态读取原线，`projectAction` 只保留完整指令的原线部分。`trace` 按给定指令词执行转移，每步记录更新后状态的原线读数。空指令词的记录为空列表，质量为 `1`。初始原线读数是比较起点的条件。[轨迹定义和证明](../GCT/Branching/CountableTrace.lean)

1. 对所有原线读数相同的合法初态，给任意两组逐步原线指令一致的固定有限指令词，两份完整读数列表同分布。这恰当对所有同读数的合法状态和任意一对原线部分相同的完整指令，下一步读数同分布。充分性按词长归纳，在每个实际可达的读数纤维上比较后续。必要性取单指令词，并从长度一的列表中读出首项。
2. 若另给一个只依赖原线指令和当前原线读数的候选转移核，原线所有有限轨迹可由它精确复现，当且仅当每条完整转移的投影律等于对应的候选转移。充分性直接用 `PMF.map` 和 `PMF.bind` 的复合性质。

状态类型和读数类型可任意指定，每条 `PMF` 的正质量支撑至多可数。证明对指令类型也无有限性条件。状态或指令为空时，相应全称条件可退化。结论只比较固定字词和离散转移，依照隐藏态临时选指令、连续分布和完整无限路径测度各有不同接口。

## 正例与失败边界

- 取合法联合状态 `(n,b) ∈ ℕ × Bool`，原线读取 `n`，完整动作设置隐藏位 `b`。每步向计数加一个参数为 `1/2` 的几何随机增量。给定任意起点及完整指令，每个非负增量都有正质量，因而单步后继无限。两组相同长度的分支动作不论怎样写隐藏位，给定同一初始计数时，原线完整读数同分布。
- 延迟反馈对照沿用计数和隐藏位。每次指令写入隐藏位，同时用旧隐藏位决定是否给原线计数加一。从 `(0,false)` 出发，只把首个分支指令由假改成真，首步原线分布仍集中在 `[0]`。以相同的第二条完整指令续接，原线记录分别集中在 `[0,0]`、`[0,1]`。这否定了用单一初态的首步相同代替全局逐行相容的做法。[正反例代码](../Examples/CountableTrace.lean)

## 构建与复验

固定 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。从固定 Mathlib 源码构建新引入的 `PMF` 和几何分布模块。核心和例子分别通过定向构建，两份仓库根导入入口也通过。按现有准入策略从两个新模块枚举并审计 42 项声明，传递依赖均在白名单内。复验时在配置好固定工具链及依赖的仓库根运行下列命令。全库依赖审计也会覆盖这两个模块。[固定工具链与审计流程](../LEAN_POLICY.md)

```bash
set -euo pipefail
log=ResearchLogs/2026-11-25-WP-L1-COUNTABLE-TRACE.md
lake --no-cache build GCT.Branching.CountableTrace Examples.CountableTrace
sed -n '/^```lean$/,/^```$/p' "$log" | sed '1d;$d' | lake env lean --stdin -DwarningAsError=true
```

## 独立 Lean 验收输入

另建自然数隐藏计数与可见计数的模型。两组公开指令均为 `[2,0,2]`，不同隐藏指令使首步的完整状态支持互不相交，三步公开读出律仍相同。另核对给定粗核的轨迹、从不使用的粗指令以及首步可见随机支持。六条断言以警告即错误的方式通过，逐条依赖仅含 `propext`、`Classical.choice`、`Quot.sound`。

输入 SHA-256 为 `13b53d05cddad04085002dc52183bc1b5412488c01e6978d28217267d94cb153`。

```lean
import GCT.Branching.CountableTrace

namespace CountableCounterAcceptance

open GCT.Branching.CountableTrace
open scoped ENNReal

abbrev State := Nat × Nat
abbrev Action := Bool × Nat

def read (state : State) : Nat := state.1

def publicCommand (action : Action) : Nat := if action.1 then 2 else 0

noncomputable def coin : PMF Bool := PMF.bernoulli (1 / 2) ENNReal.half_le_self

def offset (advance sampled : Bool) : Nat :=
  if advance then (if sampled then 2 else 1) else 0

def successor (action : Action) (state : State) (sampled : Bool) : State :=
  (state.1 + offset action.1 sampled, state.2 + action.2)

noncomputable def transition (action : Action) (state : State) : PMF State :=
  coin.map (successor action state)

noncomputable def coarse (code position : Nat) : PMF Nat :=
  if code = 1 then PMF.pure (position + 100)
  else coin.map fun sampled => position + offset (code == 2) sampled

theorem rowAgrees (action : Action) (state : State) :
    (transition action state).map read = coarse (publicCommand action) (read state) := by
  rcases action with ⟨advance, privateCommand⟩
  cases advance <;>
    simp [transition, PMF.map_comp, coarse, publicCommand, successor, read, Function.comp_def]

theorem equalConcreteTraces :
    trace transition read (7, 2) [(true, 1), (false, 5), (true, 0)] =
      trace transition read (7, 9) [(true, 4), (false, 0), (true, 9)] := by
  apply (same_next_reading_iff_projected_traces transition read publicCommand).mp
  · intro firstAction secondAction commandAgrees first second readAgrees
    rw [rowAgrees, rowAgrees, commandAgrees, readAgrees]
  · rfl
  · rfl

theorem agreesWithExplicitCoarse :
    trace transition read (7, 2) [(true, 1), (false, 5), (true, 0)] =
      trace coarse id 7 [2, 0, 2] :=
  (projected_trace_eq_iff_of_map transition read publicCommand coarse).mp rowAgrees _ _

theorem disjointHiddenSuccessors :
    Disjoint (transition (true, 1) (7, 2)).support (transition (true, 4) (7, 9)).support := by
  rw [Set.disjoint_left]
  intro state first second
  obtain ⟨_, _, firstStep⟩ := (PMF.mem_support_map_iff _ _ _).mp first
  obtain ⟨_, _, secondStep⟩ := (PMF.mem_support_map_iff _ _ _).mp second
  have hiddenDiff : (3 : Nat) = 13 :=
    (congrArg Prod.snd firstStep).trans (congrArg Prod.snd secondStep).symm
  exact (by decide : (3 : Nat) ≠ 13) hiddenDiff

theorem unusedCommand :
    (∀ action, publicCommand action ≠ 1) ∧ coarse 1 7 = PMF.pure 107 := by
  constructor
  · intro action
    rcases action with ⟨command, privateCommand⟩
    cases command <;> simp [publicCommand]
  · simp [coarse]

theorem randomVisibleSupport :
    8 ∈ ((transition (true, 1) (7, 2)).map read).support ∧
    9 ∈ ((transition (true, 1) (7, 2)).map read).support ∧
    10 ∉ ((transition (true, 1) (7, 2)).map read).support := by
  have positive : 0 < (1 : ℝ≥0∞) / 2 := ENNReal.half_pos one_ne_zero
  have belowOne : (1 : ℝ≥0∞) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have coinSupport (sampled : Bool) : sampled ∈ coin.support := by
    rw [coin, PMF.mem_support_bernoulli_iff]
    cases sampled <;> simp [ne_of_gt positive, ne_of_lt belowOne]
  rw [transition, PMF.map_comp]
  refine ⟨(PMF.mem_support_map_iff _ _ _).mpr ⟨false, coinSupport false, rfl⟩,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨true, coinSupport true, rfl⟩, ?_⟩
  intro impossible
  obtain ⟨sampled, _, hits⟩ := (PMF.mem_support_map_iff _ _ _).mp impossible
  cases sampled <;> cases hits

end CountableCounterAcceptance
```
