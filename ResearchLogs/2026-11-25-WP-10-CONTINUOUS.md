# WP-10 实际读数上的连续因子化（GCT-T046）

## 规格与验收

本轮本地和远端 `main` 起点为 `9bbb7d569d637f2a9356dc032fd5ec000b36db8e`。固定共同源域、两个读出以及三个空间的拓扑。实际读数取读出值域中可实现的像，继承子空间拓扑。先使用静态细化判据建立唯一降级，再检查该映射的连续性。

- 若从源域到实际细读数是商映射，即该映射满射且目标集合为开集恰当其原像为开集，则连续且相容的降级存在，当且仅当静态细化成立且粗读出连续。相容降级在实际读数间唯一。
- 源态到实际读数始终满射。若源域紧致、细读出连续且其值域为 Hausdorff，该映射是商映射。
- 对一个连续的实际细读数映射，商映射条件等价于普遍的连续下降性质。在细读数所在类型宇宙内，对任意拓扑目标，若从实际细读数到目标的函数在前接读出映射后连续，该函数就连续。逆向测试可在同一读数类型上取商拓扑作为目标，检查恒等映射。
- 离散布尔对上的单坐标读出有多个源态给出同一细读数，重新编码后的粗读数仍可连续下降。另有离散布尔源域，细读出用平凡拓扑的 `Option Bool` 编码，粗读出为离散布尔值。两种读出都连续且有静态细化，但唯一的相容降级不连续。改用常值粗读出时，降级连续，此对照说明只测试一个特定粗读出无法得出商映射性质。

判据涉及给定拓扑和连续性。度量意义下的统一增益、误差界、可计算性和现实系统的拓扑选择需要额外条件。

## 执行证据

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先编译连续降级声明时因缺少实际读数的连续性引理而失败。实现后定向及全库构建通过。词面检查覆盖 68 个文件、67 个模块，844 项声明通过依赖审计。[三个主判据](../GCT/Realization/ContinuousFactorization.lean)仅依赖 `propext`、`Classical.choice` 与 `Quot.sound`。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)待核。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Realization.ContinuousFactorization Examples.ContinuousFactorization
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

独立数学与 Lean 审查核对了实际读数组合、商映射充分性和普遍必要性，以及[有限正反例](../Examples/ContinuousFactorization.lean)。补充证明分别保留商映射和粗读出连续、删去静态细化，以及保留商映射和静态细化、删去粗读出连续，核对了各自的失败边界。两位审查代理只读。锁文件、CI 配置及空白检查通过。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-10-CONTINUOUS.md` 定位。

若历史原包仍缺，接续 WP-06 的最大共同粗化，检验各路观察都能独立确定的公共信息。
