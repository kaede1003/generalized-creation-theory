# 广义源态与生成规律的形式化基础

核验基准为 main 上的 `3bb4b8fd59afb0dda2415d488159eb92dfc6118f`。本报告汇总了定理台账中 18 项本地验收的研究主命题。它们使用精确指定的合法状态、作用和观察。既有通用接口允许任意类型和多种输出形态，各动作词为有限列表。

## 何时能够统一描述

设 S 是一个合法源态域，A 是允许的动作标签，`act(a,s)` 是动作产生的合法后继。每种观察或实现都声明自己的值域。对某组观察，把同一状态上的全部读数合成 `q(s)`。这是关于同一模型的陈述。其可达像及作用兼容性需要从模型本身建立。

| 要求 | 判据 | 失败见证 |
| --- | --- | --- |
| 多类关系由确定函数精确实现 | 每个类别和每个源态的允许输出纤维恰有一个值 | 空纤维缺少实现，双值纤维只能选其中一项。 [精确图](../GCT/Realization/Relation.lean) · [反例](../Examples/Realization.lean) |
| 指定目标可由观察恢复 | 同一响应类中的所有合法状态具有相同目标值。若目标是源态本身，完整响应必须分离任意不同状态 | 恒等作用下，只读第一位无法辨认第二位。 [响应商](../GCT/SourceState/Response.lean) · [反例](../Examples/Response.lean) |
| 指定读出能承载同一生成规律 | 对每个动作，所有当前同读数的状态在行动后仍同读数。唯一相容更新定义在实际可达的读数上 | 只读第一位时，交换两位可使同读数变成不同读数。 [动作下降](../GCT/Hierarchy/Dynamics.lean) · [反例](../Examples/ProjectedDynamics.lean) |
| 层级路径彼此相容 | 两条路径都与同一源域上的起讫观察交换，因此在实际出现的上层读数上一致 | 在无源态见证的读数上，两条相容路径可以给出不同结果。 [路径判据](../GCT/Hierarchy/Projection.lean) · [反例](../Examples/Hierarchy.lean) |
| 多个请求由同一个源态实现 | 请求组合必须位于联合读出 `q` 的可达像中 | 第一位可为真，计数也可为零，二者同时要求则冲突。 [共享有限模型](../Examples/Integrated.lean) |

完整响应记录对每个允许的有限动作词（含空词）的读数。对任意共同前段动作，完整响应等价总能保持。因此它可承载确定的读出更新。选定的瞬时读出可能较粗，也可能仍足够：条件是动作保持该读出的纤维。联合读出即使满足该条件，各坐标读出也需要分别检查。 [完整响应与动作下降](../GCT/Hierarchy/Dynamics.lean)

## 从控制到分支的可核验界限

- **可观察控制。** 固定旧状态，若更新保留相关命令差异，观察再保留相关后继差异，则一步输出差异等价于有效命令差异。若要求任意等长控制历史在所有初始同读数状态上保持同读数，则条件恰为每个控制保持读数纤维，同时任意两个控制在同一旧状态上的一步读数相同。控制的提升映射必须事先指定。基准后补上 [自然数等级下降的稳定区域判据](../GCT/Causality/Stability.lean)。 [一步反馈](../GCT/Causality/Feedback.lean) · [有限时域](../GCT/Causality/Coupling.lean)
- **规律继承和合流。** 合法初态满足的谓词，若每一步保持它，就沿每条有限分支继承。完整状态合流保证所有共同后缀的终点相同。仅投影合流时，若各动作都保持投影纤维，则共同后缀的读数也会继续一致。在这些纤维上恒定的目标也会在共同后缀结束时取相同值。 [完整分支](../GCT/Branching/History.lean) · [投影分支](../GCT/Branching/Projected.lean)

### 同一个模型中的对照

八个布尔状态采用 `(x, m, t)`，分别表示可见位、记忆位和标签。输入 `u` 的更新是 `(x,m,t) → (m,u,t)`。低层读取 `x`，联合读取 `(x,w(x)+w(m))`，其中 `w(false)=0`、`w(true)=1`。联合读数恰有四个可达值 `(false,0)`、`(false,1)`、`(true,1)`、`(true,2)`，全部可从指定原点在两步达到。联合读数可以承载原有更新，而它的第一坐标无法独立承载同一更新。 [共享有限模型](../Examples/Integrated.lean)

从 `(false,false,false)` 出发，对照第一步输入 `false` 与 `true`，随后都输入两次 `false`：

| 步数 | 首次输入 false | 首次输入 true | 低层结果 |
| --- | --- | --- | --- |
| 1 | `(false,false,false)` | `(false,true,false)` | 同读数 |
| 2 | `(false,false,false)` | `(true,false,false)` | 读数分歧 |
| 3 | `(false,false,false)` | `(false,false,false)` | 完整状态合流 |

两个起点若只在 `t` 上不同，则每个共同后缀后联合读数都相同，且 `t` 各自守恒。因此应分别检验读出上的更新相容性、源态可识别性和候选量的守恒。 [集成断点](../ResearchLogs/2026-11-25-WP-10-INTEGRATION.md)

## 相关模块与边界

| 模块 | 已核验命题与关键边界 |
| --- | --- |
| 源态、作用 | 合法域使用显式约束。布尔正例给出非空合法域及可区分的读数，另有空域与常值读出的对照。有限动作序列有恒等与顺序复合，其复合可以超出单个标签的表示。 [合法域](../GCT/SourceState/Basic.lean) · [有限生成](../GCT/Generator/Basic.lean) |
| 内部时间 | 目标在钟纤维上恒定才能唯一解码。周期相位会丢失圈数。分支钟须在共有状态上一致才能拼合，步数不同的两条路径可在合流处冲突。 [钟读数](../GCT/Time/Clock.lean) · [分支钟](../GCT/Time/BranchClock.lean) |
| 条件不确定性 | 对同一固定样本，精细纤维包含于其对应的确定性粗读出纤维。对非空样本，增加二值观测时，最优 0–1 判错风险不会上升。分隔两组的严格相反多数才严格降低风险。基准提交之后已补上任意有限组细分的 [二值 Shannon 熵](../GCT/Entropy/Shannon.lean) 与 [多类 Shannon 熵](../GCT/Entropy/Categorical.lean) 判据。 [纤维计数](../GCT/Entropy/Fibers.lean) · [预测风险](../GCT/Entropy/Prediction.lean) |
| 不变量、通量 | 每步守恒等价于全部有限动作词守恒。带边界通量时，总量变化等于沿实际前状态逐步计算的净通量。有符号账本独立于非负库存约束。 [守恒](../GCT/Energy/Invariant.lean) · [账本](../GCT/Energy/Ledger.lean) |
| 实现稳定性 | 最大分量代价下，联合增益界等价于各分量的共同界。相同中间代价允许复合增益界相乘。平方函数的唯一精确图不提供全域有限增益。 [增益定理](../GCT/Realization/Stability.lean) · [平方反例](../Examples/Stability.lean) |

## 复现与证据

固定 Lean `4.19.0`，发行版提交 `6caaee842e94`。Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，其余依赖见锁文件。在配置好的云环境的仓库根运行：

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lean --version
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/GCTAudit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/GCTAudit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
)
```

在核验基准上，从 `git archive` 取出的源码重建了全部项目模块，复用了原环境中已安装的固定工具链和依赖目录。检查覆盖 40 个 Lean 文件、39 个模块，依赖审计覆盖 384 个项目声明，构建前后 `lake-manifest.json` 一致。审计白名单是 `propext`、`Classical.choice` 和 `Quot.sound`。远端 GitHub Actions 查询返回 `Forbidden`，因此远端 CI 结果尚未核实。具体定理的依赖、见证和独立评审见 [定理台账](../THEOREM_REGISTER.md) 及链接的研究日志。

## 仍缺的证据

- **原始历史证明。** 独立重查了仓库、可达 Git 历史和任务材料目录。当前缺 LEG-01 至 LEG-03 原始 ZIP，无法执行当前轮次的文件哈希复验或重放。取得正式原包后，从 LEG-01 开始，按登记摘要校验，并隔离复建。历史待复验条目单独保留。 [原始材料清单](LEGACY_IMPORT.md) · [WP-00 断点](../ResearchLogs/2026-11-24-WP-00.md)
- **形式化范围。** 基准以给定确定性全作用及有限动作词为范围。之后已补上 [偏作用的复合域](../GCT/Generator/Partial.lean)。也已验证 [关系式多后继的有限复合](../GCT/Generator/Relational.lean) 及 [关系投影的精确路径提升](../GCT/Hierarchy/Relational.lean)。无限时域、运行时可计算解码和一般概率空间仍需扩展定义。
- **经验对应。** 当前见证刻画抽象状态、读数和约束。物质、意识、思想、传统神通、引力与推进及多宇宙的经验对应仍待建立。WP-A1 已给出 [指标稳定的有限数学对照](../ResearchLogs/2026-11-25-WP-A1.md)，以匹配的粗响应和辅助读数区分内部行为。WP-A2 给出 [共同因素与直接通道的有限干预对照](../ResearchLogs/2026-11-25-WP-A2.md)。WP-A3 给出 [遮蔽条件下联合读出与标定的有限对照](../ResearchLogs/2026-11-25-WP-A3.md)。WP-A4 给出 [离散布尔采样的覆盖判据和对齐反例](../ResearchLogs/2026-11-25-WP-A4.md)。WP-A5 给出 [历史恢复的联合判据与保留记录对照](../ResearchLogs/2026-11-25-WP-A5.md)。WP-A6 给出 [势函数成本界与二容器可达性对照](../ResearchLogs/2026-11-25-WP-A6.md)。WP-A7 给出 [高层返回与低层直通的受控对照](../ResearchLogs/2026-11-25-WP-A7.md)。WP-A8 给出 [周期 Poisson 与动量交换的有限对照](../ResearchLogs/2026-11-25-WP-A8.md)。WP-A9 给出 [有限分支观测规律的等价判据和细化反例](../ResearchLogs/2026-11-25-WP-A9.md)。若推进现实主张，须给出测量规则、可区分竞争解释的预测、独立观察或实验和明确失败条件。 [应用范围](APPLICATION_CATALOG.md)
