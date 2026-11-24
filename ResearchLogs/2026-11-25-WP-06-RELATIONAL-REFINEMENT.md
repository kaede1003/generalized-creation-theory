# WP-06 关系动作的最小动态细化（GCT-T052）

## 规格与验收

本轮本地和远端 `main` 起点为 `d1c775935ad2c12d54da52c4e77d76ac496c0f8a`。源态上的动作可以有任意多个后继，也可以没有后继。固定原读出。允许的细化须保留原读出，并使同读数起点在固定动作标签下有相同的后继读数集合。

- 取所有相容细化的状态等价关系，按共同粗化构造公共读出。每项等价关系都包含于原读数等价关系，故公共读出保留原读出。等读数链保持相同后继读数，故公共读出仍相容。相容细化的任一候选都能确定它，所以它是最小相容细化。源态恒等读出始终提供一个候选。
- 有限终点响应记录每个动作词的可达终点读数集合。每个相容细化都能确定该响应，空词保留原读出。终点响应自身能承载关系动作，当且仅当它能确定最小相容细化。
- 七状态对照采用同一个动作标签。一条根分支先进入一个中间状态，该状态能通向读假和读真的两个终点。另一条根分支先选择两个中间状态之一，各自只能通向一个终点。两根状态在长度零、一、二的终点读数集合依次是 `{false}`、`{false}`、`{false,true}`，更长时均无可达终点。两种情况下终点均停止。
- 若相容细化合并两根状态，就必须把第一个根的中间状态与第二个根的某个中间状态匹配。任一选择都缺少一种下一步读数，因此这种合并不可能。最小相容细化区分两根状态。
- 在共享标签翻转、其余后继位任意的旧模型中，标签读出已相容。最小细化恰好保留标签，相同标签的不同完整状态仍可合并。

这些是给定动作标签下的逐步匹配与存在可达性判据。等价关系只记录给定读出和后继类的匹配。分支数目、概率权重、无限历史和实际化选择需要另外建模。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译最小性验收声明时因缺少相容细化构造而失败。实现后定向及全库构建通过。两个 `Fin` 根状态是证明用常量，采用 `noncomputable` 定义以避免审计发现的编译器生成依赖。词面检查覆盖 80 个文件、79 个模块。全库 1079 项声明通过依赖审计，[主判据](../GCT/Hierarchy/RelationalRefinement.lean)仅依赖 `propext`、`Classical.choice` 与 `Quot.sound`。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.RelationalRefinement Examples.RelationalRefinement
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

七状态实例与核心定理分工完成，独立数学和 Lean 审查核对了最小性量词、全部有限动作词的终点等价与不可逐步匹配。[共享标签与七状态对照](../Examples/RelationalRefinement.lean)通过固定工具链复验。补充证明核对了动作类型为空时最小细化保持原读出，以及原读出恒定时最小细化仍可区分有后继和无后继的两个状态。锁文件、CI 配置及空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-RELATIONAL-REFINEMENT.md` 定位。

若历史原包仍缺，接续 WP-06 的有限分支细化轮数，检验逐步匹配何时达到本轮的最小相容细化。
