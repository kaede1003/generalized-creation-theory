# WP-S4 从同一快照检验高低层反馈

用户举了两个待解释的事件顺序。一例把仪式、假设的上层泉水与投币、低层中奖连在一起。另一例把损毁神像、假设的上层损失与回应、低层车祸连在一起。即使各自的低层事件确实发生，事件记录本身也只给出先后顺序。检验跨层解释需要事前定义、可独立核验的中介和能区分候选机制的对照。[快照与分叉的证据条件](../docs/SNAPSHOT_BRANCHING.md)

## 要验证的命题

设低层当前状态为 `L`，低层指令为 `C`，候选高层中介为 `H`，下一低层读数为 `L′`。先检验低层输入是否能改变实际 `H`。再从相同的合法快照恢复，固定 `L`、`C` 和低层读出规则，检验改变实际 `H` 是否改变 `L′` 的分布。下一轮把 `L′` 作为当前 `L`，由此检验结果反过来参与后续输入时会怎样。上行和下行各需证据。[已有单轮干预判据](../ResearchLogs/2026-11-25-WP-A7.md)

模拟器中，`L` 和 `H` 是明确的布尔变量。可通过时间戳记录指令、实际写入、下一低层读数。一份快照须能共同初始化所用状态，仿真每次恢复后还须按规定获取新试次的随机性。若要将层级解释为现实中的能量，必须先定义各层的可测量量、仪器、单位、校准和误差，以及跨层转换的定量规律。泉水流量、硬币计数、彩票金额分别是不同量纲或不同类型的观测。一个层级标签或一次事后对应无法定义共同的物理能量标尺。[多尺度快照判据](../ResearchLogs/2026-11-25-WP-S2-DATED-SNAPSHOT.md) · [能量与通量](../docs/GENERALIZED_ENERGY.md)

## 同一快照上的竞争预测

两种模型的自然写入都令 `H′ = C xor L`。中介模型按实际 `H′` 生成 `L′`，直通模型按 `C xor L` 生成 `L′`。对假、真两个输入，返回真的概率分别为 `1/4`、`3/4`。两种模型都把 `(L′, H′)` 保存为下一状态。普通运行中两个模型在每个联合状态和指令下的整个转移律都相同。低层输入的效果、长时间运行和自然测得的高低层相关，均可由两种机制给出。

取同一合法快照 `L=false, H=false`，两轮低层指令均为假。干预只在第一轮独立设置 `H′=true`，第二轮释放。预先规定比较事件 `E` 为两次低层读数都为真。

| 设置 | 中介模型 `P(E)` | 直通模型 `P(E)` |
| --- | --- | --- |
| 两轮自然写入 | `3/16` | `3/16` |
| 第一轮仅高层设为真 | `9/16` | `3/16` |
| 随机分配设值与自然写入所得概率差 | `3/8` | `0` |

固定低层指令为假时，当前低位从假变真会让自然写入由假变真，因此模型也有上行通道。第一轮记录会改变第二轮的自然写入。该实例每轮覆盖旧的高层位，跨轮反馈由保存的低层读数承接。假如强制请求还被返回端直接读取，读取请求的旁路模型能复现所有自然与干预的联合转移律。软件模型可检查依赖和通道，现实装置还要独立核验实际设值与旁路。若把受到这种反馈的 `L` 当作原线读数，跨干预比较违反 T111 的原线轨迹保持条件。若反馈及其状态全在新分支中，原线能否保持取决于原线的转移律是否仍满足 T111 的判据。[随机请求旁路反例](../Examples/HierarchicalFeedback.lean) · [随机轨迹独立性](../GCT/Branching/ProbabilisticProjection.lean)

`controlled_feedback_traces_agree_iff_return_ignores_high` 验证了一般判据。在所有高层值均可独立指定、返回端只接收实际高层值的有限模型中，任意两次运行只要低层初态和逐步指令匹配，所有匹配低层轨迹就同分布，恰当每个实际高层设值的返回律都等于自然写入时的返回律。必要性来自分别使用自然写入和指定高层值的单步对照。充分性把相同的单步返回律代入 T111。[有限反馈定理](../GCT/Causality/HierarchicalFeedback.lean)

## 独立复验方案

仅用无奖电子随机输出复验模型。两组都从同一状态恢复并使用两轮相同低层指令。先锁定协议、事件 `E`、每组 `400` 个完整独立试次、固定样本数、排除条件和随机化方法。每轮在调用低层生成器前记录实际高层值。两组留出分离的随机流，另记恢复失败、设值未到达和协议偏离。原始记录保留全部试次及两轮位输出。操作者与分析者可以按随机编号执行和复核，直到固定事件计数生成后才揭盲。另一落地实现采用独立随机流和相同协议，报告样本量与误差区间。

在模型规定的两个精确备选下，将两个组的 `E` 频率之差与 `3/16` 比较。两组各自的频率误差都小于 `3/32` 时，阈值判别方向正确。对每组 `400` 个独立二值试次，Hoeffding 联合上界为 `4 exp(−2×400×(3/32)^2)`，约 `0.00354`。重复读取一个试次不能用此上界。检验还应分别报告各组概率是否符合预测。若对照或设值校验失败，修正装置后再复验。若校验通过且区间排除所指定的 `3/8` 模型效应，放弃这个定量版本。仅有较宽的区间要报告为证据不足。[有限样本前提与复制反例](2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md)

这套仿真只检验给定方程的竞争预测。现实资料若只记录仪式、购票与结局，最多可检验事先明确的低层关联或总效果。单次中奖、事后挑选的成功案例，或一宗事故都缺少未中奖和未出事故的比较基数。一旦找不到独立高层读数或可信的中介专属干预，高层路径的现实因果归因在目前接口下停止。事故案例只作为因果识别的动机。复验使用无金钱输赢的信号和无害模拟。

用有理数枚举了两种机制各自的四种两轮读数，核对所有配对概率之和为 `1`。Python 伪随机抽样每组 `400` 次，以种子 `1913`、`4721` 运行两组，得到中介模型事件计数 `80`、`233`，直通模型为 `80`、`83`。替换为 `8101`、`9931` 时，中介为 `72`、`219`，直通为 `72`、`75`。同一码字下，按每轮的真实概率，将 `Random(seed).randrange(4)` 与 `1` 或 `3` 作小于比较，再把第一轮结果送入第二轮。上述计数是仿真输出。[低层路径的精确 Lean 结算](../Examples/HierarchicalFeedback.lean)

## 公开证据复核

Transparent Psi Project 的多实验室实验记录参与者是否能预先猜中电脑随机生成的图片位置。按作者固定版本的清理脚本，依序读取 11 个公开 CSV，排除测试和缺实验室标识的记录，按预定刺激类型与有效试次筛选，截取到第 `37,836` 个合格试次。使用 Python 直接读取并聚合，复算命中 `18,876` 次，比例为 `49.88899461%`。独立核算的三项二项模型贝叶斯因子 `BF01` 约为 `182.09`、`212.34`、`72.41`，在各自指定的比较模型和先验下均倾向机会基线。此处复算了汇总与二项检验。混合模型部分见作者代码，试次来自多人且同一人贡献多次。这次核对没有保存参与者级数据。[固定原始数据](https://github.com/kekecsz/transparent-psi-results/tree/04870cdc348660a53bff4e8e7b1da572160bcb99/live_data) · [筛选与停止复现脚本](https://github.com/kekecsz/Transparent_Psi_Project_scripts/blob/ff799b24b4162c0701f68418512a4efc12ef60aa/TPP_Statistical_analysis_script_short_reproduction.R#L4-L24) · [作者完整分析](https://github.com/kekecsz/Transparent_psi_RR_materials/blob/b7439f424eb57583eda885b21d3152b2eddca73b/TPP_Statistical_analysis_script_FINAL.R#L229-L361)

文献检索也定位到 STEP 的指定代祷与心脏搭桥术后并发症试验，以及 Norton 和 Gino 关于损失后仪式与哀伤的实验。本轮网络对 PubMed 和 DOI 站点返回 `403`，这些条目作为书目线索。已实际复算的 Transparent Psi 终点是随机位置的预测命中率。已查看的资料没有提供这两则报告所需的独立高层测量、操控与事故或中奖基线，因而当前停止现实中的跨层路径归因。[STEP 书目](https://pubmed.ncbi.nlm.nih.gov/16569567/) · [仪式与损失书目](https://doi.org/10.1037/a0031772)

## 隔离复验

从 T111 的 `d06dea457955668a9d36334c21e04fa37582f460` 接续，固定 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立验收构造了三值高层状态。自然写入及其它允许设值都保持原低层律，赋予第三个值才令单步为真的概率由 `3/4` 变为 `1/2`，据此核对全部设值可执行的前提。另用初态低位为真的实例验证强制干预也能降低返回概率。

以源码树 `15d7ac70471837472079c4133dbbdd3f26d49ddd` 生成临时检出。核对九个锁定依赖的版本和受跟踪源码，276 个 Lean 文件通过规范检查，275 个项目模块从空构建目录重编译。两个新增模块的 34 项声明通过专项依赖白名单审计。上一交付的 4,261 项声明已有全库审计。旧模块的定义和锁文件保持一致，聚合入口只补充导入。复验前后项目源摘要一致，四阶段的六组独立输入全部通过警告即错误的编译。[前三阶段全库审计](2026-11-25-WP-S3-PROBABILISTIC-FORK.md)

### 重放命令

在云工作区已有固定依赖时，从首次加入本日志的提交生成临时检出。最后一步检查项目源摘要相同。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  unset LEAN_PATH LEAN_SRC_PATH
  repo=$(git rev-parse --show-toplevel)
  log=ResearchLogs/2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md
  revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
  scratch=$(mktemp -d /tmp/gct-hierarchical-replay.XXXXXXXX)
  checkout="$scratch/source"
  mkdir "$checkout"
  git archive "$revision" | tar -xf - -C "$checkout"
  test ! -e "$checkout/.lake"
  mkdir "$checkout/.lake"
  cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
  cd "$checkout"
  test ! -e .lake/build
  lean --version
  test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
  python3 - "$scratch" "$log" <<'PY'
from pathlib import Path
import json
import re
import subprocess
import sys
from scripts.check_lean_policy import AUDIT

scratch = Path(sys.argv[1])
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
assert len(packages) == 9
for package in packages:
    git = ['git', '-C', str(Path('.lake/packages') / package['name'])]
    assert subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip() == package['rev'], package['name']
    assert not subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no'], text=True), package['name']
sources = sorted([Path('GCT.lean'), Path('Examples.lean'),
                  *Path('GCT').rglob('*.lean'), *Path('Examples').rglob('*.lean')])
assert len(sources) == 275, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('GCT.Causality.HierarchicalFeedback', 'Examples.HierarchicalFeedback')
imports = ['import Lean.Util.CollectAxioms', *[f'import {module}' for module in modules]]
focus = AUDIT.replace('(`GCT).isPrefixOf mod || (`Examples).isPrefixOf mod',
                       ' || '.join(f'mod == `{module}' for module in modules))
assert focus != AUDIT
(scratch / 'Audit.lean').write_text('\n'.join(imports) + '\n' + focus)
source = Path(sys.argv[2]).read_bytes()
acceptance, = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
(scratch / 'Acceptance.lean').write_bytes(acceptance)
PY
  xargs -r sha256sum < "$scratch/project-sources.txt" > "$scratch/project-before.sha256"
  python3 scripts/check_lean_policy.py
  lake --no-cache build
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log"
  rg 'Checked foundations' "$scratch/audit.log"
  lake env lean --stdin -DwarningAsError=true < "$scratch/Acceptance.lean"
  sha256sum --check --quiet "$scratch/project-before.sha256"
)
```

### 独立验收输入

```lean
import Examples.HierarchicalFeedback

namespace WP11Acceptance.T112

open GCT.Branching GCT.Causality GCT.Entropy

private abbrev State := Bool × Fin 3
private abbrev Action := Bool × Option (Fin 3)

private noncomputable def ternaryWrite (low command : Bool) : Fin 3 := if low ^^ command then 1 else 0

private noncomputable def direct (low command : Bool) (_ : Fin 3) : BinaryLaw :=
  binaryDistribution (if low ^^ command then 3 / 4 else 1 / 4)
    (by cases low <;> cases command <;> norm_num) (by cases low <;> cases command <;> norm_num)

private noncomputable def thirdSensitive (low command : Bool) (high : Fin 3) : BinaryLaw :=
  if high = 2 then binaryDistribution (1 / 2) (by norm_num) (by norm_num) else direct low command high

theorem ternary_direct_trace_ignores_changed_clamps :
    traceProbability (controlledFeedbackTransition ternaryWrite direct) Prod.fst (true, 0)
        [((false, some 2), true), ((true, none), false)] =
      traceProbability (controlledFeedbackTransition ternaryWrite direct) Prod.fst (true, 2)
        [((false, none), true), ((true, some 1), false)] :=
  (controlled_feedback_traces_agree_iff_return_ignores_high ternaryWrite direct).mpr
    (fun _ _ _ => rfl) (true, 0) (true, 2) rfl
    [((false, some 2), true), ((true, none), false)] [((false, none), true), ((true, some 1), false)] rfl

private theorem restricted_row (action : Action) (start : State) (allowed : action.2 ≠ some 2) :
    controlledFeedbackTransition ternaryWrite thirdSensitive action start =
      controlledFeedbackTransition ternaryWrite direct action start := by
  have effective : action.2.getD (ternaryWrite start.1 action.1) ≠ 2 := by
    rcases action with ⟨command, clamp⟩
    cases clamp with
    | none => cases start.1 <;> cases command <;> decide
    | some high => exact fun same => allowed (congrArg some same)
  simp only [controlledFeedbackTransition, thirdSensitive, if_neg effective]

theorem restricted_clamps_match_direct_model (start : State) (trace : List (Action × Bool))
    (allowed : ∀ entry ∈ trace, entry.1.2 ≠ some 2) :
    traceProbability (controlledFeedbackTransition ternaryWrite thirdSensitive) Prod.fst start trace =
      traceProbability (controlledFeedbackTransition ternaryWrite direct) Prod.fst start trace := by
  induction trace generalizing start with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨action, reading⟩ := entry
    rw [traceProbability, traceProbability, restricted_row action start (allowed _ (List.mem_cons_self ..))]
    apply Finset.sum_congr rfl
    intro finish _
    rw [ih finish (fun entry listed => allowed entry (List.mem_cons_of_mem _ listed))]

theorem third_clamp_changes_singleton_probability :
    traceProbability (controlledFeedbackTransition ternaryWrite thirdSensitive) Prod.fst
      ((true, 0) : State) [((false, none), true)] = 3 / 4 ∧
    traceProbability (controlledFeedbackTransition ternaryWrite thirdSensitive) Prod.fst
      ((true, 1) : State) [((false, some 2), true)] = 1 / 2 := by
  simp only [trace_probability_singleton, reading_probability_controlled_feedback_transition]
  norm_num [ternaryWrite, thirdSensitive, direct, binaryDistribution, Fin.ext_iff]

theorem ternary_full_clamps_do_not_agree :
    ¬ (∀ first second : State, first.1 = second.1 →
      ∀ firstTrace secondTrace : List (Action × Bool),
        firstTrace.map (fun entry => (entry.1.1, entry.2)) =
          secondTrace.map (fun entry => (entry.1.1, entry.2)) →
        traceProbability (controlledFeedbackTransition ternaryWrite thirdSensitive) Prod.fst first firstTrace =
          traceProbability (controlledFeedbackTransition ternaryWrite thirdSensitive) Prod.fst second secondTrace) := by
  intro agrees
  have equal := (controlled_feedback_traces_agree_iff_return_ignores_high ternaryWrite thirdSensitive).mp
    agrees true false (2 : Fin 3)
  have sameMass := congrArg (fun law : BinaryLaw => law.mass true) equal
  norm_num [ternaryWrite, thirdSensitive, direct, binaryDistribution, Fin.ext_iff] at sameMass

open GCT.Examples.HierarchicalFeedback (write mediatedReturn mediated_clamped_true_probabilities)

theorem tracked_clamp_can_lower_the_true_probability :
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      (true, false) [((false, none), true)] = 3 / 4 ∧
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      (true, true) [((false, some false), true)] = 1 / 4 := by
  exact ⟨(mediated_clamped_true_probabilities (true, false) false).2,
    (mediated_clamped_true_probabilities (true, true) false).1⟩

end WP11Acceptance.T112
```
