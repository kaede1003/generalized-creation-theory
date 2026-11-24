# WP-06 有限后继与任意深度匹配（GCT-T055）

## 规格与验收

从本地和远端 `main` 的 `557ab645ef3e21eb8d0e4aa59501e3cd99def8ce` 接续。固定状态类型、动作标签类型、关系转移及原读出。第零轮比较原读数，每一后续轮要求原读数相同，并按上一轮的等价类双向匹配同一动作的后继。

- 对任意两状态，最小相容细化的等值总能推出每个有限深度的匹配。
- 若每个状态在每个指定动作下的后继集合有限，则每个有限深度均匹配也能推出最小相容细化的等值。只给定有限后继的局部条件，状态域和动作类型均可无限。在固定动作及待匹配后继之后，每个深度都有候选，且候选集合随深度缩小。初始候选集合有限，因而至少一个候选在每个深度均可用。
- 正例采用具有布尔附加位的自然数倒计时。每个正计数状态恰有两个后继，零计数没有后继。相同计数而附加位不同的源态可以匹配，零计数和正计数则因死锁差异可被区分。
- 反例使用连到所有有限倒计时链的两个根。其中一个根还可跳到自循环。有限深度允许用足够长的链替代自循环，但没有任何一条有限链可在所有深度与自循环匹配。

## 定理与对照

[`all_relational_rounds_iff_branching_of_finite_successors`](../GCT/Hierarchy/RelationalLimit.lean) 取各轮等价关系的交。若没有共同候选，每个候选都在某轮被排除。由于候选有限，取这些排除轮数的最大值，此轮便没有任何匹配，矛盾。对两个方向分别匹配，得到相容商。第零轮保证该商保留原读出，继而用最小细化的泛性质完成证明。

[有限分支模型](../Examples/FiniteBranching.lean) 证明源态类型无限、后继集合有限，并给出同一动作的两个不同后继。仅附加位不同的两个状态有同一整体读出。对任何自然数 `d`，计数 `d` 与 `d+1` 的两个状态在第 `d` 轮匹配，第 `d+1` 轮分离。这在同一个模型中排除了统一的有限充分深度。

[无限分支模型](../Examples/InfiniteBranching.lean) 的状态可嵌入自然数，两个根的后继集合均为无限。第 `d+1` 轮比较两根时，用长度 `d` 的有限链可匹配自循环。整体相容若成立，则须有同一条有限链与自循环匹配到所有深度，而长度 `k` 的链在第 `k+1` 轮即分离。这个反例允许原读出恒定，且只有一个动作标签。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先确认主定理的验收声明因该声明缺失而无法编译，再定向构建新定理、正反例和原有限关系判定器。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RELATIONAL-LIMIT.md` 定位。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-limit-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.RelationalLimit Examples.FiniteBranching \
    Examples.InfiniteBranching Examples.RelationalDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 88 个 Lean 文件和 87 个模块，1,289 项项目声明通过依赖审计。主定理只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。工具链、锁定依赖、构建及 CI 配置核对通过。GitHub Actions 查询仍受代理限制，远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立审查核对了有限候选交集、各轮单调性、相容商的两个匹配方向、无统一深度与无限分支反例。另用 Lean 检查了动作和状态均为自然数且每个动作有唯一后继的情形，以及空动作类型。历史原包仍缺。[原始材料](../docs/LEGACY_IMPORT.md)

## 接续

若历史原包可取得，恢复 WP-00。否则接续 WP-A9，研究二值成对观察是否可由两项边际概率和读数相等事件的概率完整确定。比较对同一公平位的重复读出和独立公平位的成对读出。
