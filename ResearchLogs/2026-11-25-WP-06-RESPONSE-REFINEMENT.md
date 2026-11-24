# WP-06 完整有限响应与最小动态细化（GCT-T049）

## 规格与验收

本轮本地和远端 `main` 起点为 `a2d4336f8565c386c5ef273245aec425c49682f5`。沿用合法源态、总确定动作及指定观察。完整响应记录从某一源态出发、执行每一个有限动作词后的观察。动作词包含空词。

- 空词恢复原读出。前接同一个动作保持完整响应的等价关系，因此完整响应可承载每个动作。
- 若另一读出本身已与每个动作相容，那么它细化完整响应，当且仅当它细化原读出。因此完整响应是所有能承载这些动作、同时保留原读出的观察中的最小细化。
- 原读出已与所有动作相容，当且仅当它能确定完整响应。此时原读出和完整响应包含相同的状态区分信息。
- 有限倒计时模型把当前计数限制在 `0` 至上限，记录一位载荷。唯一动作把计数减一并在零处饱和，计数到零才显示载荷。两份初态的计数等于上限但载荷不同。所有更短的动作词都读到假，达到上限长度时才分辨两份载荷。任意预先选定的截断长度都能取更大的有限模型构造反例。
- 对每个固定上限，验证所有长度不超过上限的响应已足以确定完整响应等价。原读出在上限为正时无法承载动作。完整响应也仍可能丢失源态细节，载荷为假时两个不同计数可在所有动作词下同读数。

这个反例排除跨所有此类有限模型通用的常数长度。特定模型的充分长度仍可依赖状态规模及转移结构。该判据范围为确定总作用和精确读出，动作词长度与模型内的步数一致。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译最小性声明时因缺少空词恢复判据而失败。实现后定向及全库构建通过。词面检查覆盖 74 个文件、73 个模块，906 项声明通过依赖审计。[主判据](../GCT/Hierarchy/ResponseRefinement.lean)中空词细化无基础依赖，最小性及其余动态判据只依赖 `Quot.sound`。[倒计时](../Examples/ResponseRefinement.lean)使用 `Fin (上限+1)`，合法域有限性另有证明。精确截断判据只依赖 `propext` 和 `Quot.sound`。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.ResponseRefinement Examples.ResponseRefinement
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

独立数学与 Lean 审查核对了空词、共同前缀及共同后缀的用途、最小性和倒计时正反例。补充证明核对了任意测试长度充分当且仅当它至少等于倒计时上限、移除候选读出的动作相容性时最小性比较可能失败，以及空动作字母表只需原读出。两位审查代理只读。锁文件、CI 配置及空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RESPONSE-REFINEMENT.md` 定位。

若历史原包仍缺，接续 WP-06 的有限区分长度，考察合法状态数能提供什么充分测试长度。
