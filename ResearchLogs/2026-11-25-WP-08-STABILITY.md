# WP-08 下降等级与稳定区域（GCT-T035）

## 规格与验收

本地和远端 main 起点为 `4d9c7cc73ac5bbc80c86f1409d8f8d878e6d60cd`。LEG-01 仍缺，基线构建和 519 项声明审计通过。

设既有模型的合法状态域为 S，目标区域 G:S→Prop，等级 r:S→Nat。要求零等级落在 G 中，任意动作保留 G 内各状态，且任意动作在 G 外严格降低等级。主命题：从任意初态 s 运行任意动作词 w，若长度至少 r(s)，则终点属于 G。空词由零等级条件保证。非空词若已经在 G，则使用既有分支继承定理。否则从首步后继出发，剩余长度仍覆盖更低的等级，对尾词归纳。每个达到该长度的前段都满足性质，因此持续运行时之后一直位于 G。

有限步上界允许状态域无限。模型取 Nat×Bool，原始动作使计数饱和减一，并允许布尔控制在每一步翻转该位。G 是计数为零的区域。下降等级为计数，控制无法阻止进入 G，布尔位仍可在区域内变化。两个对照分别移除严格下降和区域闭包：计数不变会留在 G 外；把零计数重新设为一会离开 G。若动作类型为空，下降条件本身不能排除一个零等级的区域外状态。

先写正反例，验证缺少模块时失败，再实现定理。运行完整构建、依赖审计和独立审查后提交并推送 main。

## 边界与执行证据

若动作类型非空，零等级在区域内可由严格下降推出，因为没有比零更低的自然数。显式零条件允许空动作类型并处理空词。区域闭包和严格下降是本判据对任意控制的充分条件。只考虑一个特定选取策略时，可改在其允许动作上建模。进入后只保证位于区域，计数为零的内部隐藏位可继续翻转。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例，目标构建因缺少模块失败。加入接口后通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.RegionStability
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
  git diff --check
)
```

规范检查覆盖 52 个文件与 51 个模块。完整构建及 525 项声明依赖审计通过。主命题和倒计时实例依赖 `Classical.choice`、`propext`、`Quot.sound`。锁文件、CI 配置及空白检查通过。远端 CI 待核。

独立数学和 Lean 审稿核对了空词、严格下降预算、共同区域闭包、两个删除前提的反例以及区域内持续活动。两位代理只读，Codex 完成实现、构建和集成。本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-STABILITY.md` 定位，直接提交并推送 main。

若历史原包仍缺，下一轮可用 WP-A1 的有限状态数学模型检验观测指标稳定与完整状态稳定的差别。任何认知解释或经验对应需单独测量与验证。
