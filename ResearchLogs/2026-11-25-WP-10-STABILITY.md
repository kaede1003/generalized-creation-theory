# WP-10 实现的统一扰动增益（GCT-T028）

## 规格与验收

main 本地与远端起点为 `d16b99433e554ad079056f9a340e18d857793421`。LEG-01 仍缺，基线构建和 353 项声明审计通过。

给定源、目标上的自然数值代价函数 dS、dT。称实现 f 有增益界 K，若所有源态对 s,t 都满足 dT(f(s),f(t))≤K·dS(s,t)。该代价可以选作真正的整数度量；主命题只用非负数序关系，无需三角不等式。

两个分量共同实现时，联合代价定义为两分量代价的最大值。主命题：联合实现有增益界 K 当且仅当每个分量均有同一增益界 K。相容复合的上界是两段增益之积，要求在同一中间代价下应用两条估计。这些定理量化全部源态对，局部或有限范围可能有更小增益。

实例取自然数对，输入代价为两坐标绝对差之和。第一坐标和两坐标之和是两种输出，都有增益 1。反例取自然数域与绝对差，唯一实现 f(n)=n²。对任意候选 K，取 K+1、K，输入差为 1、输出差为 2K+1，超过增益 K。该反例仍可有离散拓扑下的连续性，否定的是全域乘法增益。

先写例子并确认缺少接口时失败，再执行实现、完整构建、依赖审计与独立审查。在 main 上提交并推送。

## 边界与执行证据

两个分量使用同一个开始状态扰动代价、同一个上界，联合输出选用最大值。若改用分量代价之和，同一单位界可能失败：取两个相同的恒等实现，联合代价是单个分量的两倍。若复合时中间代价不同，需先提供比较界。绝对差下的平方是精确的总且单值实现，且在自然数的通常离散度量下连续甚至一致连续，尽管不存在这里要求的全域有限乘法增益。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例，目标构建因接口缺失失败。实现时改用核心库的 `Nat.le_trans` 后通过。`double ∘ sum` 的匿名例检查复合增益 2。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.Stability
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lake-manifest.json
  git diff --check
)
```

规范检查覆盖 40 个文件和 39 个模块，完整构建和 384 项声明依赖审计通过。两项通用定理均只依赖 `propext`，两个具名实例定理依赖 `propext` 和 `Quot.sound`。锁文件和空白检查通过，远端 CI 待核。

独立数学与 Lean 审稿核对相同中间代价、最大值的必要性、有限增益的定义与平方反例。两位代理只读，Codex 完成实现、验证及集成。本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-10-STABILITY.md` 定位，直接提交并推送 main。

若原包仍缺，下一轮整理可复现综合报告，将主线各模块的数学判据、反例、限制及历史复验输入统一索引。
