# WP-06 有限源态的区分长度（GCT-T050）

## 规格与验收

本轮本地和远端 `main` 起点为 `757c87599d034b10aa5dffb2c66910ece21e76a9`。使用总确定动作和精确读出。合法源态数为 `n`，实际原读数的类数为 `c`。截断读数等价要求所有长度不超过给定上界的动作词均给出相同读数，包含空词。

- 随长度增加，截断等价关系只会细化。如果相邻两层已经相等，下一步由任何动作后的截断响应和空词读数确定，因而此层等价于完整响应。
- 一个严格细化使有限等价类数增加。类数初始为 `c`，至多为 `n`，所以检查至 `n-c` 已足以确定完整响应。动作类型本身无需有限。
- 若两个状态的完整响应不同，某个词结束时两份读数不同，故初始读数分区至少包含两个类。于是存在长度至多 `n-2` 的区分词。若状态数不到二，或者原读出恒定，就不会有此类不同响应。
- 上界可达到。对任意 `delay`，取 `delay+2` 个合法计数值，唯一动作把计数递减至零。仅在计数为一时读到真，零状态始终读到假。计数为 `delay+1` 与零的两条轨迹在长度小于 `delay` 时同读数，在长度等于 `delay` 时分开。

该长度界描述可区分词的长度。动作类型无限时，长度有限仍可能有无限多种待比较动作词。状态有限、动作确定以及观测精确均为本轮模型条件。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译有界相等声明时因缺少截断等价关系与稳定判据而失败。实现后定向及全库构建通过。词面检查覆盖 76 个文件、75 个模块，936 项声明通过依赖审计。[主判据](../GCT/Hierarchy/FiniteHorizon.lean)与[锐界实例](../Examples/FiniteHorizon.lean)仅依赖标准 `propext`、`Classical.choice` 与 `Quot.sound`。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Hierarchy.FiniteHorizon Examples.FiniteHorizon
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

独立数学与 Lean 审查核对了相邻截断相等后的稳定性、严格细化时的类数单调性、两个初始读数类别和最短区分词边界。补充证明核对了链模型恰有两个初始读数类、空源域立即稳定、常值读出具有相同完整响应，并在无限自然数动作类型上应用了定理。两位审查代理只读。锁文件、CI 配置和空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-06-FINITE-HORIZON.md` 定位。

若历史原包仍缺，接续 WP-06 的有限区分器，检验在动作可枚举、读数可判等时如何用该上界返回区分词或确认响应相等。
