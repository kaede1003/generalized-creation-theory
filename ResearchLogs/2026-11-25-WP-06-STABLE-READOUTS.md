# WP-06 联合读出与公共读出的动态相容性（GCT-T048）

## 规格与验收

本轮本地和远端 `main` 起点为 `a3881674701f89bda725e68fa52a56b07fe049ef`。固定源域和任意索引的读出族。每个确定动作是源态上的全函数。关系动作可有零个、一个或多个后继。关系动作的相容性仍使用此前的定义，同读数起点具有相同的后继读数集合。

- 对确定动作，若每一路都保持自己的同读数关系，最小共同细化与最大共同粗化都保持各自的同读数关系。联合情形逐项比较，共同情形逐段保持等读数链。
- 对关系动作，若每一路都有相同后继读数的性质，公共读出也满足这个性质。沿等读数链逐次从当前起点的一条后继匹配到下一起点的一条后继。等读数链可反向，因而有两方向匹配。由已有投影定理可再提升任意有限公共读出路径。
- 关系动作逐路匹配不足以同时匹配一个联合读数。三位状态例子中，前两位是观察量。第三位选定后继的前两位相同或相反，所有后继的第三位为假。从每个起点出发，每一位的后继读数都可真可假，但两组后继联合读数互不相交。
- 一项补充充分条件是逐项可实现的、来自某个实际状态的目标元组也能由同一个后继实现。在此条件下逐路匹配可推出联合匹配。条件只要求处理实际读出元组。
- 正例包括逐位翻转的确定动作，以及共享标签翻转、其余后继位自由变化的关系动作。后一模型的最大公共读出仍保留共享标签，也满足同时匹配条件。

判据约束固定动作标签下的可达读数。它不涉及分支概率、全分支必达或连续时间。空索引族产生恒定的联合读出，关系动作还须在起点间匹配有无后继。共同读出则保留源态相等关系。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译联合动态声明时因缺少纤维保持定义而失败。实现后定向与全库构建通过。词面检查覆盖 72 个文件、71 个模块，882 项声明通过依赖审计。[确定联合](../GCT/Hierarchy/ObservationDynamics.lean)仅依赖 `Quot.sound`。两个公共读出定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。关系动作的同时匹配充分条件与[联合反例](../Examples/ObservationDynamics.lean)均无基础依赖。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.ObservationDynamics Examples.ObservationDynamics
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

独立数学与 Lean 审查核对了逐项保持和按链传递的方向、两类动作的边界、隐藏位控制的联合反例，以及非恒定共享标签的同时匹配正例。补充证明核对了固定相关结构时联合相容可成立而同时匹配条件失败、空索引族可能因某些起点无后继而失去联合相容，以及固定起点的任意有限共享标签路径可提升。两位审查代理只读。锁文件、CI 配置及空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-STABLE-READOUTS.md` 定位。

若历史原包仍缺，接续 WP-06 的最小动态细化，检验完整有限动作响应是否给出承载生成规律所需的最少观察信息。
