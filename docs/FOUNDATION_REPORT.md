# 广义源态与生成规律的形式化基础

核验基准为 `main` 上的 `be38b56785c7ec7008a84af5924f24562387ec95`，对应 34 项本地验收主命题（GCT-T011 至 GCT-T044）。通用接口允许任意状态类型、多种输出形态和有限动作词，无需预设层数、空间维数或频谱表示。[定理台账](../THEOREM_REGISTER.md) · [综合验收](../ResearchLogs/2026-11-25-WP-11.md)

## 何时能够统一描述

给定候选模型，先指定合法源态域、允许的动作及作用之后的合法状态。把同一状态上的不同读数组成联合读出。**多项读数能由同一个合法源态实现，当且仅当其元组位于联合读出的像中。某层的实际读数能独立承载同一确定生成规律，当且仅当每个动作都保持该读出的等价类。** 联合实现、动态相容及源态可恢复各有独立的判据。

| 要求 | 判据和正例 | 失败见证 |
| --- | --- | --- |
| 合法源态及生成 | `run_append` 给出有限动作词的复合。显式布尔模型的合法域非空，且动作可改变读数。 [有限生成](../GCT/Generator/Basic.lean) · [源态实例](../Examples/SourceState.lean) | 空合法域没有源态。复合动作也可能无法由单个标签表示。 [源态反例](../Examples/SourceState.lean) · [动作反例](../Examples/Generator.lean) |
| 多类关系的确定实现 | `exact_graph_iff` 要求每个类别、每个源态的允许输出恰有一个值。 [精确图](../GCT/Realization/Relation.lean) · [正例](../Examples/Realization.lean) | 空纤维没有实现。若允许输出有两个值，任何确定选择都会遗漏一个。 [反例](../Examples/Realization.lean) |
| 观察恢复 | `factor_response_iff` 要求目标在每个完整响应类中恒定。交换两位的响应能恢复两位。恢复整个源态要求完整响应区分所有不同源态。 [响应商](../GCT/SourceState/Response.lean) · [交换见证](../Examples/Response.lean) | 恒等动作下，仅登记第一位，第二位不可恢复。 [反例](../Examples/Response.lean) |
| 读出承载确定规律 | `step_descends_iff` 要求同读数状态经同一动作后仍同读数。唯一相容更新定义在实际读数上。共享模型的联合读出满足条件。 [动作下降](../GCT/Hierarchy/Dynamics.lean) · [联合模型](../Examples/Integrated.lean) | 只读第一位时，交换两位可使同读数变成不同读数。 [反例](../Examples/ProjectedDynamics.lean) |
| 层级路径一致 | `agree_on_reached` 说明两条路径若各自与同一源域上的起讫观察相容，则在实际出现的上层读数上一致。 [路径定理](../GCT/Hierarchy/Projection.lean) · [菱形见证](../Examples/Hierarchy.lean) | 在无源态见证的读数上，两条相容路径可以给出不同结果。 [反例](../Examples/Hierarchy.lean) |
| 多个请求联合实现 | `joint_reachable_iff` 刻画共享模型中联合读数的可达像，四种读数均有路径见证。 [共享有限模型](../Examples/Integrated.lean) | 第一位可以为真，计数也可以为零，同时要求二者时无可行源态。 [反例](../Examples/Realization.lean) |
| 关系路径精确提升 | `projected_step_exact_iff` 要求同读数状态有相同的后继读数集合。在此前提下，有限投影路径可从给定上层代表提升。 [关系投影](../GCT/Hierarchy/Relational.lean) · [多后继正例](../Examples/RelationalProjection.lean) | 直接复合投影边可拼接彼此不相容的上层路径。这里的判据处理存在可行路径的有限可达性。 [反例](../Examples/RelationalProjection.lean) |

完整响应记录每个允许的有限动作词（含空词）的结果。前接相同动作词保持完整响应等价，因此能在响应级别定义更新。选定的瞬时读出是否足够，取决于每个动作能否保持其纤维。联合读出满足条件时，各坐标仍需分别检查。[完整响应与动作下降](../GCT/Hierarchy/Dynamics.lean)

完整响应是保留原读出并能承载所有总确定动作的最小细化。任一与动作相容的读出只要能确定原读出，就能确定完整响应。有限倒计时模型的最短充分截断长度等于计数上限，因而跨模型选定同一个固定长度可能漏掉差异。完整响应仍可让不同源态保持等价。[最小动态细化](../GCT/Hierarchy/ResponseRefinement.lean) · [倒计时实例](../Examples/ResponseRefinement.lean)

若合法状态数为 `n`，初始读数有 `c` 个类，则长度至 `n-c` 的响应已足以判断完整响应等价。若两个状态确实能区分，则能在 `n-2` 步内区分。单动作链可达到这一上界。动作族无限时，给定长度内仍可能有无限多种动作词。[区分长度定理](../GCT/Hierarchy/FiniteHorizon.lean) · [达到上界的实例](../Examples/FiniteHorizon.lean)

若有覆盖所有动作的有限列表、覆盖所有合法状态的列表及可判等的读数，则可直接用状态列表长度减二执行搜索。返回的动作词确实区分两份响应。空结果在这些条件下等价于完整响应相等。漏掉某项动作或搜索过短也可能返回空，因此两项输入条件分别参与完备性证明。[有限区分器](../GCT/Hierarchy/FiniteDistinguisher.lean) · [运行对照](../ResearchLogs/2026-11-25-WP-06-FINITE-DISTINGUISHER.md)

基准之后补上了静态信息序。对于同一源域，如果每个细读数纤维都包含在单一粗读数纤维中，则实际细读数到实际粗读数存在唯一降级。任意索引族的联合读出是各路读出的最小共同细化。允许用不同类型表示每一路，联合元组仍需由同一个源态见证。[信息序](../GCT/Hierarchy/ObservationOrder.lean) · [异类型实例与反例](../Examples/ObservationOrder.lean)

最大共同粗化保留每一路观察都能独立确定的全部信息。两源态若能经有限步单路同读数的边连接，公共读数恰好相同。两个坐标联合时可以恢复源态，公共读出却可能恒定。若两路都含同一标签，有限模型的公共读出可以恰好保留该标签。[公共信息判据](../GCT/Hierarchy/CommonObservation.lean) · [坐标与标签对照](../Examples/CommonObservation.lean)

若确定性动作保持各路读出纤维，它也保持联合与公共读出的纤维。对多后继动作，各路的后继读数稳定性保证公共读数稳定。联合读数则可能受各项后继取值之间的约束影响。三位状态反例中，每一位分别都有相同的可达值，相同位与相反位却形成不相交的两组联合后继。若逐项匹配能由一个共同后继实现，则可保证联合读出相容。[动态相容定理](../GCT/Hierarchy/ObservationDynamics.lean) · [三位模型](../Examples/ObservationDynamics.lean)

对关系动作，把保留原读出且后继读数相容的所有观察作公共粗化，得到最小相容细化。任何相容的细化都能确定有限终点响应，后者也可能丢掉逐步匹配所需的信息。七状态反例的两个起点在所有有限动作词下共享终点读数集合，却无法在保持该读出的同时匹配后继。[关系式细化](../GCT/Hierarchy/RelationalRefinement.lean) · [分支反例](../Examples/RelationalRefinement.lean)

有限关系模型还可从原读出逐轮比较上一轮的后继等价类。相邻两轮相同就得到最小相容细化。`n` 个源态和 `c` 个初始读数类时，第 `n-c` 轮一定已经达到它。常值读出的倒计时链可恰好需要 `n-1` 轮，此处死锁提供额外的区分信息。[稳定轮数](../GCT/Hierarchy/RelationalRounds.lean) · [倒计时链](../Examples/RelationalRounds.lean)

若源态和动作标签各有完整列表，转移由布尔函数给出且读数可判等，`checkBranchingEquivalence` 返回两个状态是否属于同一最小相容类。长度为 `m` 的状态表允许重复，检查 `m-1` 轮仍足够。遗漏状态、遗漏动作或提前停止均可能把应区分的状态合并。完整检查仍可能合并不同的隐藏状态。[判定器与正确性](../GCT/Hierarchy/RelationalDecision.lean) · [执行对照](../Examples/RelationalDecision.lean)

对于带拓扑的源态和读数，将实际读数赋予子空间拓扑。若源态到实际细读数是商映射，静态细化与粗读出连续是存在唯一连续降级的充要条件。即使两种读出都连续，且细读出能辨认所有源态，缺少商映射条件仍可能使相容降级不连续。[连续判据](../GCT/Realization/ContinuousFactorization.lean) · [正反例](../Examples/ContinuousFactorization.lean)

## 从控制到分支

- **可观察控制。** 固定旧状态，若更新保留不同命令的差异，观察再保留相关后继的差异，则一步输出差异等价于有效命令差异。给定控制提升映射，任意等长控制历史从所有初始同读数状态保持同读数，当且仅当每个控制都保持读数纤维，且任意两个控制在同一旧状态上的一步读数相同。固定同一起点时，一步静默仍可能在第二步显现。[一步反馈](../GCT/Causality/Feedback.lean) · [有限时域](../GCT/Causality/Coupling.lean) · [延迟反例](../Examples/Coupling.lean)
- **返回的路径。** 当命令和高层状态可独立设置、返回法则固定时，完整干预表能识别返回法则。常规读数可由低层直通复现。若强制请求也能直接进入返回端，完整干预表仍可能相同。[受控判据](../GCT/Causality/Coupling.lean) · [路径反例](../Examples/CouplingIntervention.lean)
- **规律继承和合流。** 合法初态满足的谓词若被每一步保持，就沿每条有限分支继承。完整状态合流保证所有共同后缀的终点相同。仅有投影合流时，若各动作都保持投影纤维，共同后缀的读数以及经读数可恢复的目标会继续一致。缺少纤维稳定性时，同读数可再分开。[完整分支](../GCT/Branching/History.lean) · [投影分支](../GCT/Branching/Projected.lean) · [反例](../Examples/ProjectedBranches.lean)
- **分支预测。** 两个有限分支模型对单次观测的所有有限读数事件给出相同概率，恰当两个模型对每个读数分配的总权重相同。相同分支支持仍可产生不同概率。额外可测标签也可解除粗读数的等价。联合试验还需要联合抽样规律。[观测概率](../GCT/Branching/ObservationLaw.lean) · [三分支见证](../Examples/BranchObservations.lean)

### 同一个模型中的对照

八个布尔状态采用 `(x,m,t)`，分别表示可见位、记忆位和标签。输入 `u` 更新为 `(m,u,t)`。低层读取 `x`，联合读取 `(x,w(x)+w(m))`，其中 `w(false)=0`、`w(true)=1`。联合读数恰有四个可达值 `(false,0)`、`(false,1)`、`(true,1)`、`(true,2)`，均可从指定原点在两步达到。联合读数承载原有更新，第一坐标单独读出时缺少下一步所需的信息。[共享有限模型](../Examples/Integrated.lean)

从 `(false,false,false)` 出发，比较首次输入 `false` 和 `true`，随后各输入两次 `false`。

| 步数 | 首次输入 false | 首次输入 true | 低层结果 |
| --- | --- | --- | --- |
| 1 | `(false,false,false)` | `(false,true,false)` | 同读数 |
| 2 | `(false,false,false)` | `(true,false,false)` | 读数分歧 |
| 3 | `(false,false,false)` | `(false,false,false)` | 完整状态合流 |

两个起点若只在 `t` 上不同，则每个共同后缀后联合读数都相同，且 `t` 各自守恒。这个模型在同一合法源域上检验了生成相容性、控制回传、规律继承和观察恢复。向其他现象推广时需要给出相应的状态、动作和读数，并重验其约束。[集成研究记录](../ResearchLogs/2026-11-25-WP-10-INTEGRATION.md)

## 相关模块与适用范围

| 模块 | 已核验条目及边界 |
| --- | --- |
| 作用域 | 偏动作的整串定义域要求上一段实际后继可输入下一段。关系作用以存在可行路径给出复合。可行终点唯一时仍可能有失败路径。 [偏作用](../GCT/Generator/Partial.lean) · [关系动作](../GCT/Generator/Relational.lean) · [实例](../Examples/RelationalActions.lean) |
| 内部时间 | 目标在钟读数纤维上恒定才能唯一解码。周期读数会丢失圈数。分支钟须在共有状态上一致才能拼合。步数不同的两条路径可在合流处冲突。 [钟读数](../GCT/Time/Clock.lean) · [分支钟](../GCT/Time/BranchClock.lean) · [反例](../Examples/BranchClocks.lean) |
| 条件不确定性 | 确定性细读出使原像包含于对应的粗原像。对非空固定样本上的二值目标，按二值观测分组后最优 0–1 判错风险不会上升。两组对目标值出现严格的相反多数时才严格降低风险。有限分组的条件 Shannon 熵在细化后非增，等号要求各正权重组的目标分布一致。 [纤维计数](../GCT/Entropy/Fibers.lean) · [预测风险](../GCT/Entropy/Prediction.lean) · [二值熵](../GCT/Entropy/Shannon.lean) · [多类熵](../GCT/Entropy/Categorical.lean) |
| 不变量、通量与成本 | 每步守恒等价于全部有限动作词守恒。边界通量及成本都在实际前状态计算。单步势降低的成本界沿有限路径成立。等总量的目标仍可能受方向或预算限制。 [守恒](../GCT/Energy/Invariant.lean) · [账本](../GCT/Energy/Ledger.lean) · [预算反例](../Examples/TransferBudget.lean) |
| 实现与区域稳定 | 最大分量代价下联合增益界等价于各分量的共同界，相同中间代价允许复合界相乘。自然数平方函数可精确实现，绝对差代价下无全域有限增益界。区域闭合、等级零必在区域内、且区域外每步的自然数等级严格下降时，初始等级给出进入区域的步数上界。进入后仍可变化。 [增益定理](../GCT/Realization/Stability.lean) · [平方反例](../Examples/Stability.lean) · [进入上界](../GCT/Causality/Stability.lean) · [区域见证](../Examples/RegionStability.lean) |
| 采样与历史 | 已知、无噪声采样表上任意布尔信号的完整恢复等价于覆盖全部时刻。未知对齐时，覆盖仍可能不足以确定信号。历史目标经现态和档案恢复的条件是目标在联合读数的原像上恒定。仅由现态生成补录无法弥补合流造成的损失。 [采样](../GCT/Time/Sampling.lean) · [对齐反例](../Examples/SignalSampling.lean) · [历史恢复](../GCT/Branching/Retrospective.lean) · [历史反例](../Examples/HistoryRecovery.lean) |

## 应用对照

这些案例把模型预测与增补前提写成可校验的对照。现实应用需要独立规定测量、竞争解释和失败条件，并以实际观测或实验检验。

| 案例 | 对照 |
| --- | --- |
| 内部状态稳定 | 完整粗响应可一致，记忆探针区分状态固定与交替。 [WP-A1](../ResearchLogs/2026-11-25-WP-A1.md) |
| 隐藏主体状态 | 被动关联可由共同因素或直接通道生成。共同因素固定时，成对强制输入产生不同预测。 [WP-A2](../ResearchLogs/2026-11-25-WP-A2.md) |
| 遮蔽条件下的读出 | 两路和稳定标定合用可恢复目标位。偏置未知时两种目标可给出同样读数。 [WP-A3](../ResearchLogs/2026-11-25-WP-A3.md) |
| 离散信号 | 已知对齐的覆盖可恢复。两种未知对齐各自满覆盖时，仍有脉冲读数冲突。 [WP-A4](../ResearchLogs/2026-11-25-WP-A4.md) |
| 历史重构 | 两段历史可合流，事前档案仍可区分它们，终态补录无法区分。 [WP-A5](../ResearchLogs/2026-11-25-WP-A5.md) |
| 预算约束下的状态控制 | 二容器目标在守恒、方向和足够预算下可达。提高预算无法打开反向动作。 [WP-A6](../ResearchLogs/2026-11-25-WP-A6.md) |
| 双向层级耦合 | 独立强制能区分指定高层返回与低层直通，强制请求旁路会破坏归因。 [WP-A7](../ResearchLogs/2026-11-25-WP-A7.md) |
| 势场与动量交换 | 三格周期 Poisson 目标源要求零和。闭合交换中，势值限幅会缩小同总动量下的一步可达范围。 [WP-A8](../ResearchLogs/2026-11-25-WP-A8.md) |
| 分支宇宙 | 同粗观测概率的有限分支模型在额外标签上可有可区分的预测。 [WP-A9](../ResearchLogs/2026-11-25-WP-A9.md) |

## 隔离复现与证据

固定 Lean `4.19.0`，发行版提交 `6caaee842e94`。Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，其余依赖见锁文件。可从仓库根复建归档中的项目源码。以下命令复用已配置的工具链与锁定依赖缓存，在临时目录重新生成全部项目模块。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  repo=$(git rev-parse --show-toplevel)
  revision=be38b56785c7ec7008a84af5924f24562387ec95
  scratch=$(mktemp -d /tmp/gct-wp11.XXXXXXXX)
  trap 'rm -rf "$scratch"' EXIT
  checkout="$scratch/source"
  mkdir "$checkout"
  git archive "$revision" | tar -xf - -C "$checkout"
  test ! -e "$checkout/.lake"
  python3 - "$checkout/lake-manifest.json" "$repo/.lake/packages" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

manifest = json.loads(Path(sys.argv[1]).read_text())
package_root = Path(sys.argv[2])
for package in manifest['packages']:
    checkout = package_root / package['name']
    git = ['git', '-C', str(checkout)]
    revision = subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
    if revision != package['rev']:
        raise SystemExit(f"Revision mismatch for {package['name']}")
    if subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no'], text=True):
        raise SystemExit(f"Tracked package sources modified for {package['name']}")
print(f"Verified {len(manifest['packages'])} dependency revisions and tracked source trees")
PY
  mkdir "$checkout/.lake"
  ln -s "$repo/.lake/packages" "$checkout/.lake/packages"
  test ! -e "$checkout/.lake/build"
  cd "$checkout"
  lean --version
  python3 scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
  lake --no-cache build
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean"
  for file in lean-toolchain lake-manifest.json lakefile.lean scripts/check_lean_policy.py .github/workflows/lean-ci.yml; do
    git -C "$repo" show "$revision:$file" | cmp - "$file"
  done
  find .lake/build/lib/lean -type f -name '*.olean' | wc -l
)
```

隔离复现核对了九个依赖的锁定提交及已跟踪源码，检查 64 个 Lean 文件，重新生成 63 个项目模块。778 项项目声明通过依赖审计，白名单为 `propext`、`Classical.choice` 和 `Quot.sound`。固定配置文件与归档源一致。GitHub Actions 查询受网络代理限制，远端 CI 尚未核实。这是现有仓库的隔离重建，工具链与依赖缓存由云环境提供。[完整核验记录](../ResearchLogs/2026-11-25-WP-11.md)

## 仍缺的证据

- **原始历史证明。** LEG-01 至 LEG-03 原始 ZIP 当前缺失。清单保存此前记录的来源和摘要。重新核验和重放需从匹配登记摘要的 LEG-01 开始，再复核内嵌的版本链。当前仓库的构建结果无法为历史证明提供新的复现证据。[原始材料清单](LEGACY_IMPORT.md) · [WP-00 断点](../ResearchLogs/2026-11-24-WP-00.md)
- **数学扩展。** 通用接口处理给定作用、观察和有限历程。对无限时域、一般概率空间、运行时可计算的解码器及连续稳定性，需要另行建立相应判据。
- **经验对应。** 本轮的预测与反例限于指定数学模型。物质、意识、思想、传统神通、引力与推进及实际平行宇宙的物理或心理对应仍缺独立证据。[应用范围](APPLICATION_CATALOG.md)
