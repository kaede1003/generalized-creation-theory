# WP-09 投影合流与目标可见性（GCT-T023）

## 规格与验收

起点本地和远端 work 为 `120e4f0d39f80f79eafd73192b6ae6dbaac22dfe`，main 为 `31f385cb93830fb4e8058c5d1afc00475d2aefa7`。LEG-01 仍缺。基线构建及 263 项声明审计通过。

给定模型与读出 p。假设每个动作在 p 上保持纤维，即同读数的任意两个高层状态接受同一动作后仍同读数。主命题：从固定起点出发的两条历史当前读数一致，当且仅当它们在任意共同后缀后仍同读数。前向用有限词归纳传递等读数，再用拼接公式。逆向取空后缀。对任何在 p 纤维上恒定的目标，当前同读数也保证共同后缀后的目标值相同。若目标在每个动作下守恒且起点相同，则 WP-07 单独保证目标值一致。

沿用跨层控制的布尔模型，从同一源态出发的两条历史可让隐藏状态不同且当前/后续投影相同。延迟模型给出投影当前相同、共同下一动作后读数分歧的反例。另用两个不同起点的恒等模型验证，其隐藏位各自守恒，却不能仅凭低层合流推出隐藏位相等。

先写实例验证因缺少投影分支接口失败，再实现定理，跑完整构建、审计和独立审查，登记、提交并推送。

## 边界与执行证据

当前读数一致只比较观察纤维。纤维稳定时，沿共同后缀的读数一致也不足以证明两个高层初态相等。若移除稳定性，延迟模型的两个同读数分支在共同下一动作后分歧。对固定共同起点，任何全局守恒量早已由起点决定。隐藏守恒量反例采用两个不同起点，以区分物理模型中的守恒条件和观察者的恢复条件。定理使用共同后缀，不能改为任意两个不同后缀。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。目标构建先因缺少模块失败，实现后通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.ProjectedBranches
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lake-manifest.json
  git diff --check
)
```

规范检查覆盖 31 个文件与 30 个模块，完整构建及 269 项声明的依赖审计通过。`projected_continuations_iff` 与引用它的合流例子依赖 `propext`。纤维传递、目标一致与再分歧具名定理无基础依赖。锁文件与空白检查通过，远端 CI 待核。

独立数学与 Lean 审稿核对稳定性、空后缀、共同后缀、可恢复目标和不同起点的守恒反例。两位代理只读，Codex 完成实现、验证与集成，本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-PROJECTION.md` 定位。

若历史原包仍缺，下一轮可构造一个共享合法域和更新规则的有限模型，同时核验跨层读出、可观察控制和分支合流。
