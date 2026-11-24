# WP-06 关系式动作的投影与路径提升（GCT-T034）

## 规格与验收

本地和远端 main 起点为 `e3c75ac169b8bd16cac78818f91c6fa343079737`。LEG-01 仍缺，基线构建和 503 项声明的依赖审计通过。

设高层状态 S，低层读出 p:S→L，带标签的关系 R(a,s,t)。定义低层投影边：读数 l 到 l' 有标签 a 的边，当且仅当存在一个真实的高层边，其起点读 l，终点读 l'。任何高层可达路径都可投影，但逐边投影可能把来自不同高层代表的边错误接续。

主判据：每条投影边均可从其指定读数的任意高层代表实际执行，当且仅当任意两个同读数状态对每个动作标签有相同的后继读数集合。正向用任一具体边生成投影边，再由任一代表提升；逆向用后继读数集合相等，从已知见证转到所指定的代表。于是任意有限投影路径均可从同读数的指定高层初态逐步提升，尾段从该边真实后继继续。每步只要求存在可选后继，保留的是可能到达的读数。

反例用四个高层状态，标签 false 只有边 0→1，标签 true 只有边 2→3。投影把 1 和 2 合并为同读数。拼接的两个低层边都存在，但在高层无法共用中间态。正例用布尔对，唯一动作翻转可见位，下一状态的隐藏位可自由取值。每个代表的后继读数都恰为原读数的翻转，故投影路径可精确提升。

先写正反例检查缺少模块失败，再实现单步与有限路径判据。通过完整构建、审计和独立复核后登记，直接提交并推送 main。

## 边界与执行证据

精确提升固定具体初态。空词在任何低层读数上都有恒等路径，但未实现读数没有高层初态。提升保证存在某条具体路径和终点读数，不决定高层代表、选择概率或每条具体路径都成功。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。目标构建先因缺少模块失败，实现后通过。首次依赖审计拒绝了有限投影例中编译器为 `mergeMiddle` 生成的 `lcProof` 依赖。该实例读出改为 `noncomputable` 以供内核化简。审计及信任范围保持原样。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.RelationalProjection
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
  git diff --check
)
```

规范检查覆盖 50 个文件与 49 个模块。完整构建和 519 项声明审计通过。单步精确与有限提升定理只依赖 `propext`，正向投影无基础依赖。锁文件、CI 配置和空白检查通过，远端 CI 待核。

独立数学和 Lean 审稿核对逐代表提升、实际中间态、空词约束和自由隐藏位的正例。两位代理只读，Codex 完成实现、验证和集成。本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RELATIONAL.md` 定位，直接提交并推送 main。

若原包仍缺，下一轮可接续 WP-08 的长期稳定性，研究严格下降量和稳定区域的进入条件。
