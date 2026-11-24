# WP-06 有限分支细化的稳定轮数（GCT-T053）

## 规格与验收

本轮本地和远端 `main` 起点为 `75322e9551cfefeaaf215362a37461f07fcb8824`。从原读出的等价关系开始，每一轮要求原读数继续相同，且同一动作下的后继能够按上一轮等价类彼此匹配。每个后继都要匹配，匹配需要双向成立。匹配结论与两起点的可达后继类集合相同等价。

- 各轮等价关系逐轮细化，并且包含已验证的最小相容细化的等价关系。
- 若相邻两轮相同，则该轮已和生成关系相容，恰好得到最小相容细化。此后继续迭代保持同一关系。
- `n` 个源态、`c` 个初始读数类时，至多第 `n-c` 轮得到最小相容细化。复用前一工作包的有限分区计数论证，任一严格细化至少新增一个类。此处动作标签与后继集合均未另设可枚举性条件。
- 常值读出的两状态反例中，一个有后继、一个没有。第零轮将它们合并，第 1 轮据死锁差异将其分开。此时 `n-c=1`，说明确定总作用的 `n-2` 界无法直接用于关系动作。
- 任意规模的单动作链从正计数移到前一计数，零没有后继，原读出恒定。第 `k` 轮恰好按 `min(计数,k)` 分类。对任意 `n≥2`，最后两个计数恰在第 `n-1` 轮分开，达到 `n-c`。

结论是关系模型中的数学迭代上界。给定有限状态仍需额外提供可执行的动作枚举与边判定，才能直接按该构造实现搜索。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译长度验收声明时因缺少关系迭代定义而失败。提取确定模型已有的[有限分区计数](../GCT/Hierarchy/FinitePartition.lean)供两种模型共用，原确定长度定理的陈述不变。实现后定向及全库构建通过。词面检查覆盖 83 个文件、82 个模块，1112 项声明通过依赖审计。[关系模型主判据](../GCT/Hierarchy/RelationalRounds.lean)仅依赖 `propext`、`Classical.choice` 与 `Quot.sound`。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.RelationalRounds Examples.RelationalRounds \
    Examples.FiniteHorizon Examples.FiniteDistinguisher
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

通用计数、关系迭代和[倒计时实例](../Examples/RelationalRounds.lean)分工完成。独立审查核对了逐轮细化、相邻相等后的固定点、初始类数与总状态数之差，以及链在上界前一轮仍可能合并不同状态。补充证明核对了空状态、空动作类型及五状态的第四轮区分。锁文件、CI 配置及空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RELATIONAL-ROUNDS.md` 定位。

若历史原包仍缺，接续 WP-06 的有限关系判定器，检验在状态、动作可枚举且关系可判定时如何计算此分区。
